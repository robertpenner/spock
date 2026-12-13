//! Tests that 64-bit `Rational` overflow in concrete `const` definitions is caught by
//! `spock_smt::prove` and `spock_smt::check_symbolic` with exit code 150, matching
//! `spock_engine::check` and `const N: Int` overflow behavior.

use std::time::Duration;

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;
use spock_smt::{
    ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome, check_symbolic, prove,
};

fn load(src: &str, model: Option<&str>) -> Program {
    spock_types::load("<inline>", src, model)
        .unwrap_or_else(|e| panic!("{}", e.render("<inline>", src)))
}

fn solvers() -> Vec<Solver> {
    let mut out = vec![Solver::Z3];
    if std::process::Command::new("cvc5")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        out.push(Solver::Cvc5);
    }
    out
}

fn assert_const_rational_overflow(src: &str, model: Option<&str>, label: &str) {
    let prog = load(src, model);
    let vm = check(&prog, &Options::default()).outcome;
    assert!(
        matches!(&vm, Outcome::Error { message, .. } if message.contains("rational overflow")),
        "{label}: VM must fail with `rational overflow`, got {vm:?}"
    );
    for solver in solvers() {
        let pr = prove(
            &prog,
            &ProveOptions { solver, timeout: Duration::from_secs(10), ..ProveOptions::default() },
        );
        assert!(
            matches!(&pr.outcome, ProveOutcome::Error { message, .. } if message.contains("rational overflow")),
            "{label} ({solver:?}): prove must report `rational overflow`, got {pr:#?}"
        );
        assert_eq!(pr.outcome.exit_code(), 150, "{label} ({solver:?}): prove exit code");

        let sym = check_symbolic(
            &prog,
            &SymbolicOptions {
                solver,
                depth: 1,
                timeout: Duration::from_secs(10),
                ..SymbolicOptions::default()
            },
        );
        assert!(
            matches!(&sym.outcome, SymbolicOutcome::Error { message, .. } if message.contains("rational overflow")),
            "{label} ({solver:?}): symbolic must report `rational overflow`, got {sym:#?}"
        );
    }
}

fn assert_const_rational_ok(src: &str, model: Option<&str>, label: &str) {
    let prog = load(src, model);
    let vm = check(&prog, &Options::default()).outcome;
    assert!(matches!(vm, Outcome::Ok), "{label}: VM must succeed, got {vm:?}");
    for solver in solvers() {
        let pr = prove(
            &prog,
            &ProveOptions { solver, timeout: Duration::from_secs(10), ..ProveOptions::default() },
        );
        assert_eq!(
            pr.outcome,
            ProveOutcome::Proved,
            "{label} ({solver:?}): prove must succeed, got {pr:#?}"
        );

        let sym = check_symbolic(
            &prog,
            &SymbolicOptions {
                solver,
                depth: 1,
                timeout: Duration::from_secs(10),
                ..SymbolicOptions::default()
            },
        );
        assert_eq!(
            sym.outcome,
            SymbolicOutcome::Ok,
            "{label} ({solver:?}): symbolic must succeed, got {sym:#?}"
        );
    }
}

#[test]
fn concrete_rational_const_add_overflow_fails_with_exit_150() {
    // 3_037_000_500 * 3_037_000_501 = 9_223_372_040_037_250_500 > i64::MAX.
    let overflow_spec = r#"
const Q: Rational = Rational::new(1, 3037000500) + Rational::new(1, 3037000501);
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    assert_const_rational_overflow(overflow_spec, Some("m"), "add denominator overflow");

    // Adjacent valid boundaries:
    // 3_037_000_499 * 3_037_000_500 = 9_223_372_030_926_249_500 <= i64::MAX
    // 1/3_037_000_500 + 1/3_037_000_500 = 1/1_518_500_250 (reduces)
    let ok_spec = r#"
const Q1: Rational = Rational::new(1, 3037000499) + Rational::new(1, 3037000500);
const Q2: Rational = Rational::new(1, 3037000500) + Rational::new(1, 3037000500);
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 0 && Q1 > 0.0 && Q2 > 0.0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    assert_const_rational_ok(ok_spec, Some("m"), "valid near-i64::MAX rational sums");
}

#[test]
fn concrete_rational_const_all_overflowing_ops_and_intermediates() {
    let wrap = |const_decls: &str| {
        format!(
            r#"{const_decls}
struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action next(self) -> State {{ self }}
    fn ok(self) -> Bool {{ self.x == 0 }}
}}
model m {{ init = State::init; next = State::next; invariants = [State::ok]; }}
"#
        )
    };

    let overflow_cases = [
        ("new i64::MIN / -1", "const Q: Rational = Rational::new(-9223372036854775807 - 1, -1);"),
        ("new i64::MIN / -3", "const Q: Rational = Rational::new(-9223372036854775807 - 1, -3);"),
        ("new 1 / i64::MIN", "const Q: Rational = Rational::new(1, -9223372036854775807 - 1);"),
        (
            "sub den overflow",
            "const Q: Rational = Rational::new(1, 3037000500) - Rational::new(1, 3037000501);",
        ),
        (
            "mul den overflow",
            "const Q: Rational = Rational::new(1, 3037000500) * Rational::new(1, 3037000501);",
        ),
        (
            "div den overflow",
            "const Q: Rational = Rational::new(1, 3037000500) / Rational::new(3037000501, 1);",
        ),
        ("neg i64::MIN / 1", "const Q: Rational = -Rational::new(-9223372036854775807 - 1, 1);"),
        ("neg i64::MIN / 3", "const Q: Rational = -Rational::new(-9223372036854775807 - 1, 3);"),
        (
            "abs i64::MIN / 3",
            "const Q: Rational = Rational::new(-9223372036854775807 - 1, 3).abs();",
        ),
        (
            "intermediate overflow * 0.0",
            "const Q: Rational = (Rational::new(1, 3037000500) + Rational::new(1, 3037000501)) * 0.0;",
        ),
        (
            "intermediate overflow cancelled by sub",
            "const Q: Rational = (Rational::new(1, 3037000500) + Rational::new(1, 3037000501)) - Rational::new(1, 3037000501);",
        ),
        (
            "intermediate overflow * intermediate overflow",
            "const Q: Rational = (Rational::new(1, 3037000500) + Rational::new(1, 3037000501)) * (Rational::new(1, 3037000500) + Rational::new(1, 3037000501));",
        ),
        (
            "intermediate overflow as divisor",
            "const Q: Rational = 1.0 / (Rational::new(1, 3037000500) + Rational::new(1, 3037000501));",
        ),
    ];

    for (label, decls) in overflow_cases {
        assert_const_rational_overflow(&wrap(decls), Some("m"), label);
    }

    // Valid i64::MIN boundaries that reduce cleanly and must NOT report overflow.
    let valid_cases = [
        (
            "i64::MIN / 3 is valid",
            "const Q: Rational = Rational::new(-9223372036854775807 - 1, 3);",
        ),
        (
            "i64::MIN / -2 reduces to 2^62",
            "const Q: Rational = Rational::new(-9223372036854775807 - 1, -2);",
        ),
        (
            "2 / i64::MIN reduces to -1 / 2^62",
            "const Q: Rational = Rational::new(2, -9223372036854775807 - 1);",
        ),
    ];
    for (label, decls) in valid_cases {
        assert_const_rational_ok(&wrap(decls), Some("m"), label);
    }
}

#[test]
fn concrete_rational_const_chains_lets_fns_dynamic_and_guards() {
    let wrap = |top_decls: &str| {
        format!(
            r#"{top_decls}
struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action next(self) -> State {{ self }}
    fn ok(self) -> Bool {{ self.x == 0 }}
}}
model m {{ init = State::init; next = State::next; invariants = [State::ok]; }}
"#
        )
    };

    let overflow_cases = [
        (
            "chained const add",
            r#"
const A: Rational = Rational::new(1, 3037000500);
const B: Rational = Rational::new(1, 3037000501);
const Q: Rational = A + B;
"#,
        ),
        (
            "chained const overflow then mul self",
            r#"
const A: Rational = Rational::new(1, 3037000500) + Rational::new(1, 3037000501);
const B: Rational = A * A;
"#,
        ),
        (
            "let binding mul overflow",
            r#"
const Q: Rational = {
    let a = Rational::new(1, 3037000500);
    let b = Rational::new(1, 3037000501);
    a * b
};
"#,
        ),
        (
            "helper fn add overflow",
            r#"
fn add_r(a: Rational, b: Rational) -> Rational { a + b }
const Q: Rational = add_r(Rational::new(1, 3037000500), Rational::new(1, 3037000501));
"#,
        ),
        (
            "dynamic if-bound rational add overflow",
            r#"
const FLAG: Bool = true;
const A: Rational = if FLAG { Rational::new(1, 3037000500) } else { 0.0 };
const Q: Rational = A + Rational::new(1, 3037000501);
"#,
        ),
        (
            "dynamic struct field rational add overflow",
            r#"
struct Pair { a: Rational, b: Rational }
const P: Pair = Pair { a: Rational::new(1, 3037000500), b: Rational::new(1, 3037000501) };
const Q: Rational = P.a + P.b;
"#,
        ),
        (
            "dynamic seq index rational add overflow",
            r#"
const XS: Seq<Rational> = [Rational::new(1, 3037000500), Rational::new(1, 3037000501)];
const Q: Rational = XS[0] + XS[1];
"#,
        ),
        (
            "dynamic choose rational add overflow",
            r#"
const K: Int = choose k: 1..=2 { k == 1 };
const Q: Rational = Rational::new(K, 3037000500) + Rational::new(1, 3037000501);
"#,
        ),
        (
            "dynamic neg of i64::MIN / 3 overflow",
            r#"
const FLAG: Bool = true;
const A: Rational = if FLAG { Rational::new(-9223372036854775807 - 1, 3) } else { 0.0 };
const Q: Rational = -A;
"#,
        ),
        (
            "dynamic >u128 denominator overflow",
            r#"
const FLAG: Bool = true;
const A: Rational = if FLAG { Rational::new(1, 3037000500) } else { 0.0 };
const Q: Rational = (A + Rational::new(1, 3037000501)) + (Rational::new(1, 3037000503) + Rational::new(1, 3037000507));
"#,
        ),
    ];

    for (label, decls) in overflow_cases {
        assert_const_rational_overflow(&wrap(decls), Some("m"), label);
    }

    let valid_cases = [
        (
            "dynamic if-bound rational non-overflow branch",
            r#"
const FLAG: Bool = false;
const A: Rational = if FLAG { Rational::new(1, 3037000500) } else { 0.0 };
const Q: Rational = A + Rational::new(1, 3037000501);
"#,
        ),
        (
            "dynamic i64::MIN / 3 + 0.0 fits in i64",
            r#"
const FLAG: Bool = true;
const A: Rational = if FLAG { Rational::new(-9223372036854775807 - 1, 3) } else { 0.0 };
const Q: Rational = A + 0.0;
"#,
        ),
        (
            "untaken static if branch with rational overflow",
            r#"
const FLAG: Bool = false;
const Q: Rational = if FLAG {
    Rational::new(1, 3037000500) + Rational::new(1, 3037000501)
} else {
    1.0
};
"#,
        ),
        (
            "untaken dynamic if branch with rational overflow",
            r#"
const FLAG: Bool = false;
const A: Rational = if true { Rational::new(1, 3037000500) } else { 0.0 };
const Q: Rational = if FLAG { A + Rational::new(1, 3037000501) } else { 1.0 };
"#,
        ),
        (
            "short-circuit false && rational overflow",
            r#"
const B: Bool = false && (Rational::new(1, 3037000500) + Rational::new(1, 3037000501) > 0.0);
"#,
        ),
        (
            "short-circuit true || rational overflow",
            r#"
const B: Bool = true || (Rational::new(1, 3037000500) + Rational::new(1, 3037000501) > 0.0);
"#,
        ),
    ];

    for (label, decls) in valid_cases {
        assert_const_rational_ok(&wrap(decls), Some("m"), label);
    }
}

#[test]
fn concrete_rational_const_inside_quantifiers_is_sound() {
    let wrap = |const_decl: &str| {
        format!(
            r#"{const_decl}
struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action next(self) -> State {{ self }}
    fn ok(self) -> Bool {{ self.x == 0 }}
}}
model m {{ init = State::init; next = State::next; invariants = [State::ok]; }}
"#
        )
    };

    // Bounded denominator + in-range numerator: must prove cleanly.
    assert_const_rational_ok(
        &wrap("const OK: Bool = all x: 1..=5 { Rational::new(x, 2) + 0.5 > 0.0 };"),
        Some("m"),
        "quantified rational with small common denominator",
    );

    // Unreachable overflowing denominator inside quantifier: must prove cleanly.
    assert_const_rational_ok(
        &wrap(
            "const OK: Bool = all x: 1..=2 { !(x > 5) || (Rational::new(x, 3037000500) + Rational::new(1, 3037000501) > 0.0) };",
        ),
        Some("m"),
        "quantified unreachable rational overflow",
    );

    // Guaranteed magnitude overflow (> i64::MAX) inside quantifier: fails with exit 150.
    assert_const_rational_overflow(
        &wrap(
            "const BAD: Bool = all x: 1..=2 { Rational::new(9223372036854775807, 1) + Rational::from_int(x) > 0.0 };",
        ),
        Some("m"),
        "quantified rational magnitude overflow",
    );

    // Reachable denominator overflow inside quantifier: must NEVER falsely prove or succeed.
    let quant_den_ov = load(
        &wrap(
            "const BAD: Bool = all x: 1..=2 { Rational::new(x, 3037000500) + Rational::new(1, 3037000501) > 0.0 };",
        ),
        Some("m"),
    );
    assert!(
        matches!(check(&quant_den_ov, &Options::default()).outcome, Outcome::Error { .. }),
        "VM must fail on quantified rational denominator overflow"
    );
    for solver in solvers() {
        let pr = prove(
            &quant_den_ov,
            &ProveOptions { solver, timeout: Duration::from_secs(10), ..ProveOptions::default() },
        );
        assert!(
            !matches!(pr.outcome, ProveOutcome::Proved),
            "quantified den overflow ({solver:?}): prove must not return Proved, got {pr:#?}"
        );
        let sym = check_symbolic(
            &quant_den_ov,
            &SymbolicOptions {
                solver,
                depth: 1,
                timeout: Duration::from_secs(10),
                ..SymbolicOptions::default()
            },
        );
        assert!(
            !matches!(sym.outcome, SymbolicOutcome::Ok),
            "quantified den overflow ({solver:?}): symbolic must not return Ok, got {sym:#?}"
        );
    }
}
