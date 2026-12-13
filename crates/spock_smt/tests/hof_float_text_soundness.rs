//! Red-team soundness regressions for HOFs, sized floats, and `Char`/`String` in `spock_smt`.

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;
use spock_smt::{
    ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome, check_symbolic, prove,
};

fn load(source: &str) -> Program {
    spock_types::load("redteam.spock", source, Some("m"))
        .unwrap_or_else(|e| panic!("{}", e.render("redteam.spock", source)))
}

fn solvers() -> Vec<Solver> {
    let mut out = vec![Solver::Native, Solver::Z3];
    if std::process::Command::new("cvc5").arg("--version").output().is_ok() {
        out.push(Solver::Cvc5);
    }
    out
}

fn prove_with(p: &Program, solver: Solver) -> ProveOutcome {
    prove(p, &ProveOptions { solver, ..ProveOptions::default() }).outcome
}

fn symbolic_with(p: &Program, solver: Solver) -> SymbolicOutcome {
    check_symbolic(p, &SymbolicOptions { depth: 1, solver, ..SymbolicOptions::default() }).outcome
}

#[test]
fn float_rem_is_refused_in_smt_and_never_proves_false_invariant() {
    let src = r#"
struct State { x: f64 }
impl State {
    action init() -> State { State { x: 3.0 % 2.0 } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.x == -1.0 }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Error { .. }), "solver={s:?}");
        assert!(matches!(symbolic_with(&p, s), SymbolicOutcome::Error { .. }), "solver={s:?}");
    }
}

#[test]
fn string_backslash_escape_matches_engine_in_smt() {
    let false_inv = r#"
struct State { s: String }
impl State {
    action init() -> State { State { s: "\\u{41}" } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.s == "A" }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(false_inv);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Failed { .. }), "solver={s:?}");
        assert!(
            matches!(symbolic_with(&p, s), SymbolicOutcome::InvariantViolated { .. }),
            "solver={s:?}"
        );
    }

    let true_inv = r#"
struct State { s: String }
impl State {
    action init() -> State { State { s: "\\u{41}" } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.s != "A" && self.s.len() == 6 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(true_inv);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn astral_unicode_above_2ffff_never_proves_false_invariants_in_smt() {
    let astral_char = r#"
struct State { c: Char }
impl State {
    action init() -> State { State { c: '\u{10FFFF}' } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.c.to_string() == "" }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(astral_char);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert_ne!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_ne!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }

    let astral_str = r#"
struct State { s: String }
impl State {
    action init() -> State { State { s: "\u{10FFFF}" } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.s.len() == 1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(astral_str);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Error { .. }), "solver={s:?}");
    }
}

#[test]
fn string_typeok_excludes_utf16_surrogates_in_smt() {
    let src = r#"
struct State { s: String, c: Char }
impl State {
    action init() -> State { State { s: "a", c: 'a' } }
    action next(self) -> State {
        if self.s.len() > 0 { State { s: self.s, c: self.s[0] } } else { self }
    }
    fn ok(self) -> Bool { self.c.code() < 55296 || self.c.code() > 57343 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert!(!matches!(prove_with(&p, s), ProveOutcome::Failed { .. }), "solver={s:?}");
    }
}

#[test]
fn float_min_max_signed_zero_matches_engine_in_smt() {
    let src = r#"
struct State { a: f64, b: f64, c: f64, d: f64 }
impl State {
    action init() -> State {
        State {
            a: (-0.0).min(0.0),
            b: (0.0).min(-0.0),
            c: (-0.0).max(0.0),
            d: (0.0).max(-0.0),
        }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        self.a.total_eq(-0.0)
            && self.b.total_eq(-0.0)
            && self.c.total_eq(0.0)
            && self.d.total_eq(0.0)
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn float_choose_uses_exact_total_order_on_signed_zero_and_nan() {
    let rev_zero = r#"
struct State { x: f64 }
impl State {
    action init() -> State { State { x: choose v in {0.0, -0.0} { true } } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x.total_eq(-0.0) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(rev_zero);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
    }

    let rev_nan_false = r#"
struct State { x: f64 }
impl State {
    action init() -> State { State { x: choose v in {f64::nan(), 1.0} { true } } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.x.is_nan() }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(rev_nan_false);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Failed { .. }), "solver={s:?}");
        assert!(
            matches!(symbolic_with(&p, s), SymbolicOutcome::InvariantViolated { .. }),
            "solver={s:?}"
        );
    }
}

#[test]
fn float16_and_uninhabited_fn_types_prove_on_z3_and_cvc5() {
    let f16_src = r#"
struct State { a: f16, b: f32, c: f64 }
impl State {
    action init() -> State {
        let x: f16 = 1.5;
        let y: f32 = x.to_f32() + 0.25;
        let z: f64 = y.to_f64() * 2.0;
        State { a: x, b: y, c: z }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        self.a == 1.5f16 && self.b == 1.75f32 && self.c == 3.5f64 && f16::from_int(3) == 3.0f16
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(f16_src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
    }

    let uninhabited_fn = r#"
struct State { f: Option<fn(Int) -> Int>, x: Int }
impl State {
    action init() -> State { State { f: None, x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        self.f == None && match self.f { Some(g) => g(1) == 2, None => self.x == 0 }
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(uninhabited_fn);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
    }
}

#[test]
fn f32_from_int_avoids_double_rounding_and_matches_smt() {
    let src = r#"
struct State { x: f32 }
impl State {
    action init() -> State {
        // (1 << 54) + (1 << 31) + (1 << 30) - 1 = 18014401730707455:
        // exact i64 -> f32 rounds down to 18014400656965632.0f32;
        // double rounding i64 -> f64 -> f32 would round up.
        State { x: f32::from_int(18014401730707455) }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 18014400656965632.0f32 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn rational_constant_folding_neg_denom_and_int_patterns_prove_in_smt() {
    let src = r#"
const DEN: Int = -3;
struct State { x: Int, q: Rational }
impl State {
    action init() -> State { State { x: 1, q: -2.0 } }
    action next(self) -> State {
        match self.q {
            -2 => State { x: 2, q: 0.0 },
            0 => State { x: 3, q: 1.5 },
            _ => self,
        }
    }
    fn ok(self) -> Bool {
        let r = Rational::new(self.x, DEN);
        let m = r * Rational::new(2, 3);
        let d = r / Rational::new(-1, 3);
        self.x >= 1 && r < 0.0 && m < 0.0 && d == Rational::from_int(self.x)
            && self.q >= -2.0 && self.q <= 1.5
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn smt_enabled_never_drops_eval_errors_or_choose_checks() {
    let bad_cases = [
        (
            "div_by_zero",
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action fail_act(self) -> S { let q = 1 / self.x; S { x: q } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "negative_nat",
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: -1 } }
    action fail_act(self) -> S { let n: Nat = self.x; S { x: 0 } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "rational_div_zero",
            r#"
struct S { q: Rational }
impl S {
    action init() -> S { S { q: 0.0 } }
    action fail_act(self) -> S { let r = Rational::new(1, 1) / self.q; self }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "nested_seq_update_oob",
            r#"
struct S { xs: Seq<Int> }
impl S {
    action init() -> S { S { xs: [1, 2] } }
    action fail_act(self) -> S { S { ..self, xs: self.xs.update(99, 0) } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "nested_map_update_missing_key",
            r#"
struct Inner { a: Int, b: Int }
struct S { m: Map<Int, Inner> }
impl S {
    action init() -> S { S { m: { 0 -> Inner { a: 0, b: 0 } } } }
    action fail_act(self) -> S { S { ..self, m: self.m.update(99, Inner { ..self.m[99], a: 1 }) } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "empty_choose",
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action fail_act(self) -> S { let v = choose y in {1, 2} { y > 5 }; S { x: v } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
    ];
    for (name, src) in bad_cases {
        let p = load(src);
        assert!(
            matches!(check(&p, &Options::default()).outcome, Outcome::Error { .. }),
            "{name}: explicit checker should error"
        );
        for s in solvers() {
            let po = prove_with(&p, s);
            assert_ne!(
                po,
                ProveOutcome::Proved,
                "{name} ({s:?}): SMT must not falsely prove enabled() with eval error"
            );
            let so = symbolic_with(&p, s);
            assert_ne!(
                so,
                SymbolicOutcome::Ok,
                "{name} ({s:?}): symbolic check must not return Ok on eval error"
            );
        }
    }

    // Positive: when an earlier branch in `enabled()` unconditionally succeeds,
    // later branches are short-circuited and their partial ops must not cause false failures.
    let good = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action br1(self) -> S { S { x: 1 } }
    action br2(self) -> S { let q = 1 / self.x; S { x: q } }
    action safe_act(self) -> S { any { self.br1(), self.br2() } }
    action step(self) -> S { self }
    fn ok(self) -> Bool { enabled(self.safe_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let p = load(good);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn concrete_rational_const_overflow_is_rejected_by_prove_and_symbolic() {
    let src = r#"
const Q: Rational = Rational::new(1, 3037000500) + Rational::new(1, 3037000501);
struct State { q: Rational }
impl State {
    action init() -> State { State { q: Q } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.q == Q }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    let good = load(&src.replace(
        "Rational::new(1, 3037000500) + Rational::new(1, 3037000501)",
        "Rational::new(1, 3037000499) + Rational::new(1, 3037000500)",
    ));
    assert!(matches!(check(&good, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&good, s), ProveOutcome::Proved, "good prove solver={s:?}");
        assert_eq!(symbolic_with(&good, s), SymbolicOutcome::Ok, "good symbolic solver={s:?}");
    }

    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Error { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Error { .. }), "prove solver={s:?}");
        assert!(
            matches!(symbolic_with(&p, s), SymbolicOutcome::Error { .. }),
            "symbolic solver={s:?}"
        );
    }
}

#[test]
fn characterization_float_to_int_is_refused_in_smt() {
    // Follow-up fix contract: FloatOp::ToInt should be lowered via EvalCheck in
    // spock_smt::encode (using fp.to_sbv / range + finiteness checks matching
    // spock_engine::float::to_int), so:
    //   - valid finite in-range cast proves Ok;
    //   - reachable NaN / out-of-i64-range cast produces an SMT EvalCheck error / failure;
    //   - untaken-branch invalid cast does not trigger a spurious failure.
    // Today encode.rs rejects every FloatOp::ToInt with EncodeError mentioning "float-to-Int".
    let valid_cast = r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: (3.75f64).to_int() } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.n == 3 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p_valid = load(valid_cast);
    assert!(matches!(check(&p_valid, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        match prove_with(&p_valid, s) {
            ProveOutcome::Error { message, .. } => {
                assert!(message.contains("float-to-Int"), "solver={s:?} msg={message}");
            }
            other => panic!("valid cast ({s:?}): expected EncodeError today, got {other:?}"),
        }
        match symbolic_with(&p_valid, s) {
            SymbolicOutcome::Error { message, .. } => {
                assert!(message.contains("float-to-Int"), "solver={s:?} msg={message}");
            }
            other => panic!("valid cast ({s:?}): expected symbolic Error today, got {other:?}"),
        }
    }

    let reachable_invalid_cases = [
        (
            "nan_to_int",
            r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: (0.0f64 / 0.0f64).to_int() } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.n == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#,
        ),
        (
            "out_of_i64_range_to_int",
            r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: (9223372036854775808.0f64).to_int() } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.n == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#,
        ),
    ];
    for (name, src) in reachable_invalid_cases {
        let p = load(src);
        assert!(
            matches!(check(&p, &Options::default()).outcome, Outcome::Error { .. }),
            "{name}: VM should error on invalid float-to-Int cast"
        );
        for s in solvers() {
            match prove_with(&p, s) {
                ProveOutcome::Error { message, .. } => {
                    assert!(message.contains("float-to-Int"), "{name} ({s:?}): {message}");
                }
                other => panic!("{name} ({s:?}): expected EncodeError today, got {other:?}"),
            }
            match symbolic_with(&p, s) {
                SymbolicOutcome::Error { message, .. } => {
                    assert!(message.contains("float-to-Int"), "{name} ({s:?}): {message}");
                }
                other => panic!("{name} ({s:?}): expected symbolic Error today, got {other:?}"),
            }
        }
    }

    let untaken_invalid = r#"
struct State { flag: Bool, n: Int }
impl State {
    action init() -> State {
        let n = if true { (2.5f64).to_int() } else { (0.0f64 / 0.0f64).to_int() };
        State { flag: true, n }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.flag && self.n == 2 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p_untaken = load(untaken_invalid);
    assert!(matches!(check(&p_untaken, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        match prove_with(&p_untaken, s) {
            ProveOutcome::Error { message, .. } => {
                assert!(message.contains("float-to-Int"), "untaken ({s:?}): {message}");
            }
            other => panic!("untaken ({s:?}): expected EncodeError today, got {other:?}"),
        }
        match symbolic_with(&p_untaken, s) {
            SymbolicOutcome::Error { message, .. } => {
                assert!(message.contains("float-to-Int"), "untaken ({s:?}): {message}");
            }
            other => panic!("untaken ({s:?}): expected symbolic Error today, got {other:?}"),
        }
    }
}

#[test]
fn characterization_rational_i64_overflow_diverges_from_unbounded_smt_real() {
    // 3_037_000_500 and 3_037_000_501 are consecutive (hence coprime) integers whose
    // product 9_223_372_037_000_250_500 exceeds i64::MAX (9_223_372_036_854_775_807).
    // Follow-up fix contract: Rational VM arithmetic should either use arbitrary-precision
    // rationals matching SMT Real or SMT should emit i64-denominator overflow checks so
    // VM and SMT agree on overflow reachability.
    // Today spock_ir::rational returns None (VM Outcome::Error) while spock_smt encodes
    // Rational as unbounded SMT Real and proves the invariant with no overflow error.
    let src = r#"
struct State { q: Rational }
impl State {
    action init() -> State {
        let a = Rational::new(1, 3037000500);
        let b = Rational::new(1, 3037000501);
        State { q: a + b }
    }
    action next(self) -> State { self }
    fn positive(self) -> Bool { self.q > 0.0 }
}
model m { init = State::init; next = State::next; invariants = [State::positive]; }
"#;
    let p = load(src);
    assert!(
        matches!(check(&p, &Options::default()).outcome, Outcome::Error { .. }),
        "VM should fail with Rational i64 overflow"
    );
    for s in solvers() {
        assert_eq!(
            prove_with(&p, s),
            ProveOutcome::Proved,
            "solver={s:?}: unbounded SMT Real currently proves without overflow check"
        );
        assert_eq!(
            symbolic_with(&p, s),
            SymbolicOutcome::Ok,
            "solver={s:?}: unbounded SMT Real symbolic check currently succeeds"
        );
    }
}

#[test]
fn symbolic_float16_inductive_proof_and_cti_decoding() {
    // 1. Unbounded inductive proof over symbolic f16 (proves monotonically bounded step).
    let safe_src = r#"
struct State { x: f16 }
impl State {
    action init() -> State { State { x: 0.0f16 } }
    action next(self) -> State {
        require self.x < 4.0f16;
        State { x: self.x + 0.5f16 }
    }
    fn bounded(self) -> Bool { !self.x.is_nan() && self.x >= 0.0f16 && self.x <= 4.5f16 }
}
model m { init = State::init; next = State::next; invariants = [State::bounded]; deadlock = false; }
"#;
    let p_safe = load(safe_src);
    for s in solvers() {
        assert_eq!(prove_with(&p_safe, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p_safe, s), SymbolicOutcome::Ok, "solver={s:?}");
    }

    // 2. Symbolic counterexample over f16 with exact decoded float trace.
    let bug_src = r#"
struct State { x: f16 }
impl State {
    action init() -> State { State { x: 1.5f16 } }
    action next(self) -> State { State { x: self.x * 2.0f16 } }
    fn small(self) -> Bool { self.x < 4.0f16 }
}
model m { init = State::init; next = State::next; invariants = [State::small]; deadlock = false; }
"#;
    let p_bug = load(bug_src);
    for s in solvers() {
        let rep = check_symbolic(
            &p_bug,
            &SymbolicOptions { depth: 3, solver: s, ..SymbolicOptions::default() },
        );
        let SymbolicOutcome::InvariantViolated { name, trace } = rep.outcome else {
            panic!("{s:?}: expected InvariantViolated, got {rep:?}");
        };
        assert_eq!(name, "State::small");
        assert_eq!(trace.len(), 3, "{s:?}: expected 3-step trace (1.5 -> 3.0 -> 6.0)");
    }
}

#[test]
fn baseline_maxim_scroll_left_after_anchored_zoom_binary64_matches_vm_and_smt() {
    // Ports robertpenner/penner apps/phrase-editor/src/model/timelineViewKernels.ts:55
    // on (anchorViewportX=1.0, scrollLeft=1.0, fromPxPerSec=30.0, toPxPerSec=30.0, gutterPx=0.0).
    // In exact real arithmetic the round-trip equals scrollLeft (1.0); in IEEE 754 binary64,
    // ((2.0 * 1000.0) / 30.0) * 30.0 / 1000.0 - 1.0 = 1.0000000000000004 (0x3ff0000000000002).
    let exact_bits_src = r#"
fn content_x_to_time(content_x: f64, px_per_sec: f64, gutter_px: f64) -> f64 {
    if !(px_per_sec > 0.0) { 0.0 } else { ((content_x - gutter_px) * 1000.0) / px_per_sec }
}
fn time_to_content_x(time_ms: f64, px_per_sec: f64, gutter_px: f64) -> f64 {
    gutter_px + (time_ms * px_per_sec) / 1000.0
}
fn scroll_left_after_anchored_zoom(
    anchor_viewport_x: f64,
    scroll_left: f64,
    from_px_per_sec: f64,
    to_px_per_sec: f64,
    gutter_px: f64,
) -> f64 {
    let anchor_ms = content_x_to_time(scroll_left + anchor_viewport_x, from_px_per_sec, gutter_px);
    time_to_content_x(anchor_ms, to_px_per_sec, gutter_px) - anchor_viewport_x
}
struct State { scroll_left: f64, result: f64 }
impl State {
    action init() -> State {
        let s = 1.0;
        let r = scroll_left_after_anchored_zoom(1.0, s, 30.0, 30.0, 0.0);
        State { scroll_left: s, result: r }
    }
    action next(self) -> State { self }
    fn matches_binary64(self) -> Bool {
        self.result.total_eq(1.0000000000000004)
    }
}
model m { init = State::init; next = State::next; invariants = [State::matches_binary64]; }
"#;
    assert_eq!(1.0000000000000004f64.to_bits(), 0x3ff0_0000_0000_0002);
    assert_eq!(0x3ff0_0000_0000_0002u64, 4_607_182_418_800_017_410);
    let p_ok = load(exact_bits_src);
    assert!(matches!(check(&p_ok, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p_ok, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p_ok, s), SymbolicOutcome::Ok, "solver={s:?}");
    }

    // Confirm VM also verifies exact IEEE 754 bit pattern via to_bits() (0x3ff0000000000002).
    let vm_bits_src = exact_bits_src.replace(
        "self.result.total_eq(1.0000000000000004)",
        "self.result.to_bits() == 4607182418800017410u64",
    );
    let p_bits = load(&vm_bits_src);
    assert!(matches!(check(&p_bits, &Options::default()).outcome, Outcome::Ok));

    // False exact-real identity `result == scroll_left` must be refuted by both VM and SMT.
    let false_real_identity_src = exact_bits_src
        .replace("self.result.total_eq(1.0000000000000004)", "self.result == self.scroll_left");
    let p_false = load(&false_real_identity_src);
    assert!(matches!(check(&p_false, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p_false, s), ProveOutcome::Failed { .. }), "solver={s:?}");
        assert!(
            matches!(symbolic_with(&p_false, s), SymbolicOutcome::InvariantViolated { .. }),
            "solver={s:?}"
        );
    }
}

#[test]
fn baseline_maxim_clamp_zoom_overflow_recovery_matches_vm_and_smt() {
    // Ports robertpenner/penner packages/statechart-viz/src/canvas/canvasCamera.logic.ts:28,86
    // (MIN_ZOOM = 0.1, MAX_ZOOM = 2.0): multiplying MAX_FINITE * 2.0 overflows to +Infinity,
    // and finite(zoom, 1.0) recovers to 1.0 before clamping.
    let ok_src = r#"
fn finite(value: f64, fallback: f64) -> f64 {
    if value.is_finite() { value } else { fallback }
}
fn clamp_zoom(zoom: f64) -> f64 {
    let f = finite(zoom, 1.0);
    let lo = if f < 0.1 { 0.1 } else { f };
    if lo > 2.0 { 2.0 } else { lo }
}
struct State { zoom: f64 }
impl State {
    action init() -> State {
        let overflowed = 1.7976931348623157e308 * 2.0;
        State { zoom: clamp_zoom(overflowed) }
    }
    action next(self) -> State { self }
    fn recovered_to_one(self) -> Bool {
        self.zoom.is_finite() && self.zoom == 1.0
    }
}
model m { init = State::init; next = State::next; invariants = [State::recovered_to_one]; }
"#;
    let p_ok = load(ok_src);
    assert!(matches!(check(&p_ok, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p_ok, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p_ok, s), SymbolicOutcome::Ok, "solver={s:?}");
    }

    // Broken mutant that omits finite() recovery clamps +Infinity to MAX_ZOOM (2.0) instead of 1.0.
    let mutant_src = ok_src.replace(
        "let f = finite(zoom, 1.0);",
        "let f = zoom;",
    );
    let p_mutant = load(&mutant_src);
    assert!(matches!(
        check(&p_mutant, &Options::default()).outcome,
        Outcome::InvariantViolated { .. }
    ));
    for s in solvers() {
        assert!(matches!(prove_with(&p_mutant, s), ProveOutcome::Failed { .. }), "solver={s:?}");
        assert!(
            matches!(symbolic_with(&p_mutant, s), SymbolicOutcome::InvariantViolated { .. }),
            "solver={s:?}"
        );
    }
}
