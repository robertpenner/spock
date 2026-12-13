//! Verus formal verification of spock's exact `Rational` kernel (`crates/spock_ir/src/rational.rs`).
//!
//! Proves directly on an executable mirror of the Rust implementation (0 `assume` / 0 `admit`):
//! 1. `gcd_u128`: terminates and computes the exact mathematical greatest common divisor.
//! 2. `Rational::new`: panic-free for all `(i128, i128)` (including `i128::MIN`), preserves
//!    the canonical invariant (`den > 0`, `num == 0 ==> den == 1`, `gcd(|num|, den) == 1`),
//!    and preserves exact mathematical value `r.num * den == num * r.den`.
//! 3. `checked_neg`, `abs`, `checked_add`, `checked_sub`, `checked_mul`, `checked_div`:
//!    panic-free, canonical-invariant-preserving, and sound against exact rational arithmetic.
//! 4. `Ord::cmp` (`cmp_rational`): overflow-free in `i128` and exact against `a.num * b.den <=> b.num * a.den`.
//! 5. `floor`, `ceil`, `trunc`, `round`: overflow-free with exact mathematical rounding
//!    postconditions, including a proof that `ceil` and `round` never overflow `i64` for any
//!    well-formed `Rational`.
//! 6. Machine-checked witness for the `const Q: Rational` overflow gap (`1/3037000500 + 1/3037000501`):
//!    both operands are well-formed `Rational` values, their exact mathematical sum
//!    `6_074_001_001 / 9_223_372_040_037_250_500` is reduced, its denominator exceeds `i64::MAX`,
//!    and `checked_add` returns `None`.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_multiples_basic;

verus! {

// ---------------------------------------------------------------------------
// Exact integer divisibility and GCD specification
// ---------------------------------------------------------------------------

pub open spec fn abs_int(x: int) -> int {
    if x < 0 { -x } else { x }
}

pub open spec fn divides(d: int, n: int) -> bool {
    d > 0 && n % d == 0
}

pub open spec fn is_gcd(a: int, b: int, g: int) -> bool {
    &&& a >= 0
    &&& b >= 0
    &&& if a == 0 && b == 0 {
        g == 0
    } else {
        &&& g > 0
        &&& divides(g, a)
        &&& divides(g, b)
        &&& forall|d: int| divides(d, a) && divides(d, b) ==> #[trigger] divides(d, g)
    }
}

proof fn lemma_divides_elim(d: int, n: int)
    requires
        divides(d, n),
    ensures
        d * (n / d) == n,
{
    assert(d * (n / d) == n) by (nonlinear_arith)
        requires
            d > 0,
            n % d == 0;
}

proof fn lemma_divides_intro(d: int, k: int, n: int)
    requires
        d > 0,
        d * k == n,
    ensures
        divides(d, n),
{
    assert(d * k == k * d) by (nonlinear_arith);
    lemma_mod_multiples_basic(k, d);
}

proof fn lemma_trunc_div_rem(n: int, d: int, q: int, r: int)
    requires
        d > 0,
        q == if n >= 0 { n / d } else { -((-n) / d) },
        r == if n >= 0 { n % d } else { -((-n) % d) },
    ensures
        n == q * d + r,
        -d < r && r < d,
        n >= 0 ==> 0 <= r && r < d,
        n <= 0 ==> -d < r && r <= 0,
        (i64::MIN as int) <= n && n <= (i64::MAX as int) ==> (i64::MIN as int) <= q && q <= (i64::MAX as int),
{
    if n >= 0 {
        assert(n == q * d + r && 0 <= r && r < d) by (nonlinear_arith)
            requires d > 0, n >= 0, q == n / d, r == n % d;
        assert((i64::MIN as int) <= n && n <= (i64::MAX as int) ==> (i64::MIN as int) <= q && q <= (i64::MAX as int)) by (nonlinear_arith)
            requires d >= 1, n >= 0, n == q * d + r, 0 <= r, r < d;
    } else {
        let p = -n;
        let pq = p / d;
        let pr = p % d;
        assert(p == pq * d + pr && 0 <= pr && pr < d) by (nonlinear_arith)
            requires d > 0, p > 0, pq == p / d, pr == p % d;
        assert(n == q * d + r && -d < r && r <= 0) by (nonlinear_arith)
            requires d > 0, p == -n, q == -pq, r == -pr, p == pq * d + pr, 0 <= pr, pr < d;
        assert((i64::MIN as int) <= n && n <= (i64::MAX as int) ==> (i64::MIN as int) <= q && q <= (i64::MAX as int)) by (nonlinear_arith)
            requires d >= 1, n < 0, n == q * d + r, -d < r, r <= 0;
    }
}

proof fn lemma_exact_trunc_div(n: int, g: int, q: int)
    requires
        g > 0,
        divides(g, abs_int(n)),
        q == if n >= 0 { n / g } else { -((-n) / g) },
    ensures
        q * g == n,
        abs_int(q) == abs_int(n) / g,
        (i64::MIN as int) <= n && n <= (i64::MAX as int) ==> (i64::MIN as int) <= q && q <= (i64::MAX as int),
{
    lemma_divides_elim(g, abs_int(n));
    let k = abs_int(n) / g;
    if n >= 0 {
        assert(q == k && q * g == n && abs_int(q) == k) by (nonlinear_arith)
            requires g > 0, n >= 0, g * k == n, q == n / g;
    } else {
        let p = -n;
        assert(p / g == k) by (nonlinear_arith)
            requires g > 0, p > 0, g * k == p;
        assert(q == -k && q * g == n && abs_int(q) == k) by (nonlinear_arith)
            requires g > 0, p == -n, p > 0, g * k == p, q == -(p / g), p / g == k;
    }
    assert((i64::MIN as int) <= n && n <= (i64::MAX as int) ==> (i64::MIN as int) <= q && q <= (i64::MAX as int)) by (nonlinear_arith)
        requires g >= 1, q * g == n;
}

proof fn lemma_divides_zero(d: int)
    requires
        d > 0,
    ensures
        divides(d, 0),
{
    lemma_divides_intro(d, 0, 0);
}

proof fn lemma_divides_self(d: int)
    requires
        d > 0,
    ensures
        divides(d, d),
{
    lemma_divides_intro(d, 1, d);
}

proof fn lemma_divides_one_implies_one(d: int)
    requires
        divides(d, 1),
    ensures
        d == 1,
{
    lemma_divides_elim(d, 1);
    let k = 1int / d;
    assert(d == 1) by (nonlinear_arith)
        requires
            d > 0,
            d * k == 1;
}

proof fn lemma_divides_mod_step(d: int, a: int, b: int)
    requires
        d > 0,
        a >= 0,
        b > 0,
    ensures
        (divides(d, a) && divides(d, b)) <==> (divides(d, b) && divides(d, a % b)),
{
    let q = a / b;
    let r = a % b;
    assert(a == b * q + r && 0 <= r < b) by (nonlinear_arith)
        requires
            a >= 0,
            b > 0,
            q == a / b,
            r == a % b;
    if divides(d, a) && divides(d, b) {
        lemma_divides_elim(d, a);
        lemma_divides_elim(d, b);
        let ka = a / d;
        let kb = b / d;
        let kr = ka - kb * q;
        assert(d * kr == r) by (nonlinear_arith)
            requires
                d * ka == a,
                d * kb == b,
                a == b * q + r,
                kr == ka - kb * q;
        lemma_divides_intro(d, kr, r);
    }
    if divides(d, b) && divides(d, r) {
        lemma_divides_elim(d, b);
        lemma_divides_elim(d, r);
        let kb = b / d;
        let kr = r / d;
        let ka = kb * q + kr;
        assert(d * ka == a) by (nonlinear_arith)
            requires
                d * kb == b,
                d * kr == r,
                a == b * q + r,
                ka == kb * q + kr;
        lemma_divides_intro(d, ka, a);
    }
}

proof fn lemma_gcd_step(a: int, b: int, g: int)
    requires
        a >= 0,
        b > 0,
        is_gcd(b, a % b, g),
    ensures
        is_gcd(a, b, g),
{
    assert(a % b >= 0) by (nonlinear_arith) requires a >= 0, b > 0;
    assert(g > 0);
    lemma_divides_mod_step(g, a, b);
    assert(divides(g, a));
    assert(divides(g, b));
    assert forall|d: int| divides(d, a) && divides(d, b) implies #[trigger] divides(d, g) by {
        lemma_divides_mod_step(d, a, b);
    };
}

proof fn lemma_div_by_gcd_coprime(a: int, b: int, g: int)
    requires
        a >= 0,
        b > 0,
        is_gcd(a, b, g),
    ensures
        g > 0,
        a == g * (a / g),
        b == g * (b / g),
        a / g >= 0,
        b / g > 0,
        is_gcd(a / g, b / g, 1),
{
    lemma_divides_elim(g, a);
    lemma_divides_elim(g, b);
    let ka = a / g;
    let kb = b / g;
    assert(a / g == ka && a == g * ka && ka >= 0) by (nonlinear_arith)
        requires
            g > 0,
            a >= 0,
            g * ka == a;
    assert(b / g == kb && b == g * kb && kb > 0) by (nonlinear_arith)
        requires
            g > 0,
            b > 0,
            g * kb == b;
    lemma_divides_intro(1, ka, ka);
    lemma_divides_intro(1, kb, kb);
    assert forall|d: int| divides(d, ka) && divides(d, kb) implies #[trigger] divides(d, 1) by {
        lemma_divides_elim(d, ka);
        lemma_divides_elim(d, kb);
        let ja = ka / d;
        let jb = kb / d;
        let gd = g * d;
        assert(gd > 0 && gd * ja == a && gd * jb == b) by (nonlinear_arith)
            requires
                g > 0,
                d > 0,
                d * ja == ka,
                d * jb == kb,
                g * ka == a,
                g * kb == b,
                gd == g * d;
        lemma_divides_intro(gd, ja, a);
        lemma_divides_intro(gd, jb, b);
        assert(divides(gd, g));
        lemma_divides_elim(gd, g);
        let m = g / gd;
        assert(d == 1) by (nonlinear_arith)
            requires
                g > 0,
                d > 0,
                gd == g * d,
                gd * m == g;
        lemma_divides_self(1);
    };
}

proof fn lemma_gcd_le_pos(a: int, b: int, g: int)
    requires
        a >= 0,
        b > 0,
        is_gcd(a, b, g),
    ensures
        g <= b,
{
    lemma_divides_elim(g, b);
    let k = b / g;
    assert(g <= b) by (nonlinear_arith)
        requires
            g > 0,
            b > 0,
            g * k == b;
}

proof fn lemma_signed_div_exact(n: int, g: int)
    requires
        g > 0,
        divides(g, abs_int(n)),
    ensures
        abs_int(n / g) == abs_int(n) / g,
        (n / g) * g == n,
        (n == 0) <==> (n / g == 0),
{
    lemma_divides_elim(g, abs_int(n));
    let k = abs_int(n) / g;
    if n >= 0 {
        assert(n == g * k && k >= 0);
        assert(n / g == k && (n / g) * g == n) by (nonlinear_arith)
            requires
                g > 0,
                n >= 0,
                n == g * k;
    } else {
        assert(-n == g * k && k > 0);
        assert(n == g * (-k)) by (nonlinear_arith)
            requires
                -n == g * k;
        assert(n / g == -k && (n / g) * g == n && (-n) / g == k) by (nonlinear_arith)
            requires
                g > 0,
                n == g * (-k),
                -n == g * k;
    }
}

proof fn lemma_gcd_equiv_step(a: int, b: int)
    requires
        a >= 0,
        b > 0,
    ensures
        forall|g: int| is_gcd(a, b, g) <==> is_gcd(b, a % b, g),
{
    assert(a % b >= 0) by (nonlinear_arith) requires a >= 0, b > 0;
    assert forall|g: int| is_gcd(a, b, g) <==> is_gcd(b, a % b, g) by {
        if is_gcd(a, b, g) {
            lemma_divides_mod_step(g, a, b);
            assert forall|d: int| divides(d, b) && divides(d, a % b) implies #[trigger] divides(d, g) by {
                lemma_divides_mod_step(d, a, b);
            };
        }
        if is_gcd(b, a % b, g) {
            lemma_gcd_step(a, b, g);
        }
    };
}

/// Executable mirror of `gcd_u128` (`crates/spock_ir/src/rational.rs:233-240`).
pub fn gcd_u128(a0: u128, b0: u128) -> (res: u128)
    ensures
        is_gcd(a0 as int, b0 as int, res as int),
{
    let mut a = a0;
    let mut b = b0;

    while b != 0u128
        invariant
            forall|g: int| is_gcd(a as int, b as int, g) <==> is_gcd(a0 as int, b0 as int, g),
        decreases b,
    {
        let ghost prev_a = a as int;
        let ghost prev_b = b as int;
        let r = a % b;
        a = b;
        b = r;
        proof {
            lemma_gcd_equiv_step(prev_a, prev_b);
        }
    }

    proof {
        if a == 0u128 {
            assert(is_gcd(a as int, 0, 0));
        } else {
            lemma_divides_self(a as int);
            lemma_divides_zero(a as int);
            assert(is_gcd(a as int, 0, a as int));
        }
    }
    a
}

// ---------------------------------------------------------------------------
// Core `Rational` struct and canonical invariant
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CmpOrder {
    Less,
    Equal,
    Greater,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Rational {
    pub num: i64,
    pub den: i64,
}

impl Rational {
    pub open spec fn wf(self) -> bool {
        &&& self.den > 0
        &&& (self.num == 0 ==> self.den == 1)
        &&& is_gcd(abs_int(self.num as int), self.den as int, 1)
    }

    /// Exact rational equality between `self` and `n / d` (`d != 0`).
    pub open spec fn eq_frac(self, n: int, d: int) -> bool {
        (self.num as int) * d == n * (self.den as int)
    }

    pub fn zero() -> (res: Self)
        ensures
            res.wf(),
            res.num == 0i64,
            res.den == 1i64,
    {
        proof {
            lemma_divides_zero(1);
            lemma_divides_self(1);
            assert forall|d: int| divides(d, 0) && divides(d, 1) implies #[trigger] divides(d, 1) by {};
        }
        Self { num: 0i64, den: 1i64 }
    }

    pub fn from_i64(n: i64) -> (res: Self)
        ensures
            res.wf(),
            res.num == n,
            res.den == 1i64,
    {
        proof {
            assert(1 * abs_int(n as int) == abs_int(n as int));
            assert(divides(1, abs_int(n as int)));
            lemma_divides_self(1);
        }
        Self { num: n, den: 1i64 }
    }

    /// Mirror of `Rational::new(num: i128, den: i128) -> Option<Self>` (`rational.rs:27-41`).
    pub fn new(num: i128, den: i128) -> (res: Option<Self>)
        ensures
            den == 0 ==> res.is_none(),
            match res {
                Some(r) => r.wf() && r.eq_frac(num as int, den as int),
                None => true,
            },
    {
        if den == 0i128 {
            return None;
        }
        if num == 0i128 {
            let z = Self::zero();
            return Some(z);
        }
        let (n, d): (i128, i128) = if den < 0i128 {
            if num == i128::MIN || den == i128::MIN {
                return None;
            }
            (-num, -den)
        } else {
            (num, den)
        };
        let n_abs: u128 = if n < 0i128 {
            if n == i128::MIN { 0x8000_0000_0000_0000_0000_0000_0000_0000u128 } else { (-n) as u128 }
        } else {
            n as u128
        };
        let d_abs: u128 = d as u128;
        let g_u128: u128 = gcd_u128(n_abs, d_abs);
        proof {
            lemma_gcd_le_pos(n_abs as int, d_abs as int, g_u128 as int);
        }
        let g: i128 = g_u128 as i128;
        // Exact division: since `g` divides both `n` and `d` with `g >= 1`, Rust truncating `/`
        // equals mathematical division and cannot overflow `i128` (even when `n == i128::MIN`,
        // `g >= 1` so `n / g` fits in `i128`!).
        let rn: i128 = if n == i128::MIN && g == 1i128 {
            // `i128::MIN / 1` is `i128::MIN` (which exceeds `i64::MIN` anyway).
            return None;
        } else {
            n / g
        };
        let rd: i128 = d / g;

        proof {
            lemma_div_by_gcd_coprime(abs_int(n as int), d as int, g as int);
            lemma_exact_trunc_div(n as int, g as int, rn as int);
            lemma_exact_trunc_div(d as int, g as int, rd as int);
            assert((rn as int) * (d as int) == (n as int) * (rd as int)) by (nonlinear_arith)
                requires
                    (rn as int) * (g as int) == n as int,
                    (rd as int) * (g as int) == d as int;
            assert((rn as int) * (den as int) == (num as int) * (rd as int)) by (nonlinear_arith)
                requires
                    (rn as int) * (d as int) == (n as int) * (rd as int),
                    (den < 0 && n == -num && d == -den) || (den > 0 && n == num && d == den);
            assert(rn != 0) by (nonlinear_arith)
                requires
                    n != 0,
                    (rn as int) * (g as int) == n as int;
        }

        if rn < (i64::MIN as i128) || rn > (i64::MAX as i128) || rd > (i64::MAX as i128) {
            return None;
        }
        let r = Self { num: rn as i64, den: rd as i64 };
        Some(r)
    }

    pub fn checked_neg(self) -> (res: Option<Self>)
        requires
            self.wf(),
        ensures
            self.num == i64::MIN <==> res.is_none(),
            match res {
                Some(r) => r.wf() && r.eq_frac(-(self.num as int), self.den as int),
                None => true,
            },
    {
        if self.num == i64::MIN {
            None
        } else {
            let r = Self { num: -self.num, den: self.den };
            proof {
                assert(abs_int(r.num as int) == abs_int(self.num as int));
            }
            Some(r)
        }
    }

    pub fn abs(self) -> (res: Option<Self>)
        requires
            self.wf(),
        ensures
            self.num == i64::MIN <==> res.is_none(),
            match res {
                Some(r) => r.wf() && r.eq_frac(abs_int(self.num as int), self.den as int),
                None => true,
            },
    {
        if self.num < 0i64 {
            self.checked_neg()
        } else {
            Some(self)
        }
    }

    /// Mirror of `Rational::checked_add` (`rational.rs:117-128`).
    pub fn checked_add(self, rhs: Self) -> (res: Option<Self>)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            match res {
                Some(r) => r.wf() && r.eq_frac(
                    (self.num as int) * (rhs.den as int) + (rhs.num as int) * (self.den as int),
                    (self.den as int) * (rhs.den as int),
                ),
                None => true,
            },
    {
        let a: i128 = self.num as i128;
        let b: i128 = self.den as i128;
        let c: i128 = rhs.num as i128;
        let d: i128 = rhs.den as i128;
        let g_u128: u128 = gcd_u128(b as u128, d as u128);
        proof {
            lemma_gcd_le_pos(b as int, d as int, g_u128 as int);
            lemma_div_by_gcd_coprime(b as int, d as int, g_u128 as int);
        }
        let g: i128 = g_u128 as i128;
        let b_g: i128 = b / g;
        let d_g: i128 = d / g;
        proof {
            lemma_exact_trunc_div(b as int, g as int, b_g as int);
            lemma_exact_trunc_div(d as int, g as int, d_g as int);
            assert(1 <= b_g && b_g <= i64::MAX && 1 <= d_g && d_g <= i64::MAX) by (nonlinear_arith)
                requires
                    1 <= b <= i64::MAX,
                    1 <= d <= i64::MAX,
                    g >= 1,
                    (b_g as int) * (g as int) == b as int,
                    (d_g as int) * (g as int) == d as int;
            assert((i64::MIN as int) * (i64::MAX as int) <= (a as int) * (d_g as int)
                && (a as int) * (d_g as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires (i64::MIN as int) <= a <= (i64::MAX as int), 1 <= d_g <= (i64::MAX as int);
            assert((i64::MIN as int) * (i64::MAX as int) <= (c as int) * (b_g as int)
                && (c as int) * (b_g as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires (i64::MIN as int) <= c <= (i64::MAX as int), 1 <= b_g <= (i64::MAX as int);
            assert(1 <= (b_g as int) * (d as int) && (b_g as int) * (d as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires 1 <= b_g <= (i64::MAX as int), 1 <= d <= (i64::MAX as int);
        }
        let num: i128 = a * d_g + c * b_g;
        let den: i128 = b_g * d;
        let res = Self::new(num, den);
        proof {
            if let Some(r) = res {
                assert((num as int) * (g as int) == (a as int) * (d as int) + (c as int) * (b as int)) by (nonlinear_arith)
                    requires
                        num as int == (a as int) * (d_g as int) + (c as int) * (b_g as int),
                        (b_g as int) * (g as int) == b as int,
                        (d_g as int) * (g as int) == d as int;
                assert((den as int) * (g as int) == (b as int) * (d as int)) by (nonlinear_arith)
                    requires
                        den as int == (b_g as int) * (d as int),
                        (b_g as int) * (g as int) == b as int;
                assert((r.num as int) * ((den as int) * (g as int)) == ((num as int) * (g as int)) * (r.den as int)) by (nonlinear_arith)
                    requires
                        (r.num as int) * (den as int) == (num as int) * (r.den as int);
            }
        }
        res
    }

    /// Mirror of `Rational::checked_sub` (`rational.rs:130-141`).
    pub fn checked_sub(self, rhs: Self) -> (res: Option<Self>)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            match res {
                Some(r) => r.wf() && r.eq_frac(
                    (self.num as int) * (rhs.den as int) - (rhs.num as int) * (self.den as int),
                    (self.den as int) * (rhs.den as int),
                ),
                None => true,
            },
    {
        let a: i128 = self.num as i128;
        let b: i128 = self.den as i128;
        let c: i128 = rhs.num as i128;
        let d: i128 = rhs.den as i128;
        let g_u128: u128 = gcd_u128(b as u128, d as u128);
        proof {
            lemma_gcd_le_pos(b as int, d as int, g_u128 as int);
            lemma_div_by_gcd_coprime(b as int, d as int, g_u128 as int);
        }
        let g: i128 = g_u128 as i128;
        let b_g: i128 = b / g;
        let d_g: i128 = d / g;
        proof {
            lemma_exact_trunc_div(b as int, g as int, b_g as int);
            lemma_exact_trunc_div(d as int, g as int, d_g as int);
            assert(1 <= b_g && b_g <= i64::MAX && 1 <= d_g && d_g <= i64::MAX) by (nonlinear_arith)
                requires
                    1 <= b <= i64::MAX,
                    1 <= d <= i64::MAX,
                    g >= 1,
                    (b_g as int) * (g as int) == b as int,
                    (d_g as int) * (g as int) == d as int;
            assert((i64::MIN as int) * (i64::MAX as int) <= (a as int) * (d_g as int)
                && (a as int) * (d_g as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires (i64::MIN as int) <= a <= (i64::MAX as int), 1 <= d_g <= (i64::MAX as int);
            assert((i64::MIN as int) * (i64::MAX as int) <= (c as int) * (b_g as int)
                && (c as int) * (b_g as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires (i64::MIN as int) <= c <= (i64::MAX as int), 1 <= b_g <= (i64::MAX as int);
            assert(1 <= (b_g as int) * (d as int) && (b_g as int) * (d as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires 1 <= b_g <= (i64::MAX as int), 1 <= d <= (i64::MAX as int);
        }
        let num: i128 = a * d_g - c * b_g;
        let den: i128 = b_g * d;
        let res = Self::new(num, den);
        proof {
            if let Some(r) = res {
                assert((num as int) * (g as int) == (a as int) * (d as int) - (c as int) * (b as int)) by (nonlinear_arith)
                    requires
                        num as int == (a as int) * (d_g as int) - (c as int) * (b_g as int),
                        (b_g as int) * (g as int) == b as int,
                        (d_g as int) * (g as int) == d as int;
                assert((den as int) * (g as int) == (b as int) * (d as int)) by (nonlinear_arith)
                    requires
                        den as int == (b_g as int) * (d as int),
                        (b_g as int) * (g as int) == b as int;
                assert((r.num as int) * ((den as int) * (g as int)) == ((num as int) * (g as int)) * (r.den as int)) by (nonlinear_arith)
                    requires
                        (r.num as int) * (den as int) == (num as int) * (r.den as int);
            }
        }
        res
    }

    /// Mirror of `Rational::checked_mul` (`rational.rs:143-154`).
    pub fn checked_mul(self, rhs: Self) -> (res: Option<Self>)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            match res {
                Some(r) => r.wf() && r.eq_frac(
                    (self.num as int) * (rhs.num as int),
                    (self.den as int) * (rhs.den as int),
                ),
                None => true,
            },
    {
        let a: i128 = self.num as i128;
        let b: i128 = self.den as i128;
        let c: i128 = rhs.num as i128;
        let d: i128 = rhs.den as i128;
        let a_abs: u128 = if a < 0i128 { (-a) as u128 } else { a as u128 };
        let c_abs: u128 = if c < 0i128 { (-c) as u128 } else { c as u128 };
        let g1_u: u128 = gcd_u128(a_abs, d as u128);
        let g2_u: u128 = gcd_u128(c_abs, b as u128);
        proof {
            lemma_gcd_le_pos(a_abs as int, d as int, g1_u as int);
            lemma_gcd_le_pos(c_abs as int, b as int, g2_u as int);
            lemma_div_by_gcd_coprime(a_abs as int, d as int, g1_u as int);
            lemma_div_by_gcd_coprime(c_abs as int, b as int, g2_u as int);
        }
        let g1: i128 = g1_u as i128;
        let g2: i128 = g2_u as i128;
        let a_g1: i128 = a / g1;
        let c_g2: i128 = c / g2;
        let b_g2: i128 = b / g2;
        let d_g1: i128 = d / g1;
        proof {
            lemma_exact_trunc_div(a as int, g1 as int, a_g1 as int);
            lemma_exact_trunc_div(c as int, g2 as int, c_g2 as int);
            lemma_exact_trunc_div(b as int, g2 as int, b_g2 as int);
            lemma_exact_trunc_div(d as int, g1 as int, d_g1 as int);
            assert((i64::MIN as int) * (i64::MAX as int) <= (a_g1 as int) * (c_g2 as int)
                && (a_g1 as int) * (c_g2 as int) <= (i64::MIN as int) * (i64::MIN as int)) by (nonlinear_arith)
                requires
                    (i64::MIN as int) <= a_g1 <= (i64::MAX as int),
                    (i64::MIN as int) <= c_g2 <= (i64::MAX as int);
            assert(1 <= (b_g2 as int) * (d_g1 as int)
                && (b_g2 as int) * (d_g1 as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires
                    1 <= b_g2 <= (i64::MAX as int),
                    1 <= d_g1 <= (i64::MAX as int);
        }
        let num: i128 = a_g1 * c_g2;
        let den: i128 = b_g2 * d_g1;
        let res = Self::new(num, den);
        proof {
            if let Some(r) = res {
                let g12: int = (g1 as int) * (g2 as int);
                assert((num as int) * g12 == (a as int) * (c as int)) by (nonlinear_arith)
                    requires
                        num as int == (a_g1 as int) * (c_g2 as int),
                        g12 == (g1 as int) * (g2 as int),
                        (a_g1 as int) * (g1 as int) == a as int,
                        (c_g2 as int) * (g2 as int) == c as int;
                assert((den as int) * g12 == (b as int) * (d as int)) by (nonlinear_arith)
                    requires
                        den as int == (b_g2 as int) * (d_g1 as int),
                        g12 == (g1 as int) * (g2 as int),
                        (b_g2 as int) * (g2 as int) == b as int,
                        (d_g1 as int) * (g1 as int) == d as int;
                assert((r.num as int) * ((den as int) * g12) == ((num as int) * g12) * (r.den as int)) by (nonlinear_arith)
                    requires
                        (r.num as int) * (den as int) == (num as int) * (r.den as int);
            }
        }
        res
    }

    /// Mirror of `Rational::checked_div` (`rational.rs:156-168`).
    pub fn checked_div(self, rhs: Self) -> (res: Option<Self>)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            rhs.num == 0 ==> res.is_none(),
            match res {
                Some(r) => r.wf() && r.eq_frac(
                    (self.num as int) * (rhs.den as int),
                    (self.den as int) * (rhs.num as int),
                ),
                None => true,
            },
    {
        if rhs.num == 0i64 {
            return None;
        }
        let inv_num: i128 = rhs.den as i128;
        let inv_den: i128 = rhs.num as i128;
        let a: i128 = self.num as i128;
        let b: i128 = self.den as i128;
        let a_abs: u128 = if a < 0i128 { (-a) as u128 } else { a as u128 };
        let inv_den_abs: u128 = if inv_den < 0i128 { (-inv_den) as u128 } else { inv_den as u128 };
        let g1_u: u128 = gcd_u128(a_abs, inv_den_abs);
        let g2_u: u128 = gcd_u128(inv_num as u128, b as u128);
        proof {
            lemma_gcd_le_pos(a_abs as int, inv_den_abs as int, g1_u as int);
            lemma_gcd_le_pos(inv_num as int, b as int, g2_u as int);
            lemma_div_by_gcd_coprime(a_abs as int, inv_den_abs as int, g1_u as int);
            lemma_div_by_gcd_coprime(inv_num as int, b as int, g2_u as int);
        }
        let g1: i128 = g1_u as i128;
        let g2: i128 = g2_u as i128;
        let a_g1: i128 = a / g1;
        let inv_num_g2: i128 = inv_num / g2;
        let b_g2: i128 = b / g2;
        let inv_den_g1: i128 = inv_den / g1;
        proof {
            lemma_exact_trunc_div(a as int, g1 as int, a_g1 as int);
            lemma_exact_trunc_div(inv_den as int, g1 as int, inv_den_g1 as int);
            lemma_exact_trunc_div(inv_num as int, g2 as int, inv_num_g2 as int);
            lemma_exact_trunc_div(b as int, g2 as int, b_g2 as int);
            assert((i64::MIN as int) * (i64::MAX as int) <= (a_g1 as int) * (inv_num_g2 as int)
                && (a_g1 as int) * (inv_num_g2 as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires
                    (i64::MIN as int) <= a_g1 <= (i64::MAX as int),
                    1 <= inv_num_g2 <= (i64::MAX as int);
            assert((i64::MIN as int) * (i64::MAX as int) <= (b_g2 as int) * (inv_den_g1 as int)
                && (b_g2 as int) * (inv_den_g1 as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires
                    1 <= b_g2 <= (i64::MAX as int),
                    (i64::MIN as int) <= inv_den_g1 <= (i64::MAX as int);
        }
        let num: i128 = a_g1 * inv_num_g2;
        let den: i128 = b_g2 * inv_den_g1;
        let res = Self::new(num, den);
        proof {
            if let Some(r) = res {
                let g12: int = (g1 as int) * (g2 as int);
                assert((num as int) * g12 == (a as int) * (inv_num as int)) by (nonlinear_arith)
                    requires
                        num as int == (a_g1 as int) * (inv_num_g2 as int),
                        g12 == (g1 as int) * (g2 as int),
                        (a_g1 as int) * (g1 as int) == a as int,
                        (inv_num_g2 as int) * (g2 as int) == inv_num as int;
                assert((den as int) * g12 == (b as int) * (inv_den as int)) by (nonlinear_arith)
                    requires
                        den as int == (b_g2 as int) * (inv_den_g1 as int),
                        g12 == (g1 as int) * (g2 as int),
                        (b_g2 as int) * (g2 as int) == b as int,
                        (inv_den_g1 as int) * (g1 as int) == inv_den as int;
                assert((r.num as int) * ((den as int) * g12) == ((num as int) * g12) * (r.den as int)) by (nonlinear_arith)
                    requires
                        (r.num as int) * (den as int) == (num as int) * (r.den as int);
            }
        }
        res
    }

    /// Mirror of `Ord::cmp` (`rational.rs:197-203`): overflow-free in `i128` and exact.
    pub fn cmp_rational(self, other: Self) -> (res: CmpOrder)
        requires
            self.wf(),
            other.wf(),
        ensures
            res == CmpOrder::Less <==> (self.num as int) * (other.den as int) < (other.num as int) * (self.den as int),
            res == CmpOrder::Equal <==> (self.num as int) * (other.den as int) == (other.num as int) * (self.den as int),
            res == CmpOrder::Greater <==> (self.num as int) * (other.den as int) > (other.num as int) * (self.den as int),
    {
        proof {
            assert((i64::MIN as int) * (i64::MAX as int) <= (self.num as int) * (other.den as int)
                && (self.num as int) * (other.den as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires (i64::MIN as int) <= self.num <= (i64::MAX as int), 1 <= other.den <= (i64::MAX as int);
            assert((i64::MIN as int) * (i64::MAX as int) <= (other.num as int) * (self.den as int)
                && (other.num as int) * (self.den as int) <= (i64::MAX as int) * (i64::MAX as int)) by (nonlinear_arith)
                requires (i64::MIN as int) <= other.num <= (i64::MAX as int), 1 <= self.den <= (i64::MAX as int);
        }
        let lhs: i128 = (self.num as i128) * (other.den as i128);
        let rhs: i128 = (other.num as i128) * (self.den as i128);
        if lhs < rhs {
            CmpOrder::Less
        } else if lhs > rhs {
            CmpOrder::Greater
        } else {
            CmpOrder::Equal
        }
    }

    /// Mirror of `Rational::floor` (`rational.rs:170-174`).
    pub fn floor(self) -> (res: i64)
        requires
            self.wf(),
        ensures
            (res as int) * (self.den as int) <= (self.num as int),
            (self.num as int) < ((res as int) + 1) * (self.den as int),
    {
        let n: i128 = self.num as i128;
        let d: i128 = self.den as i128;
        // Exact Rust `i128::div_euclid` implementation for `d > 0`.
        let q0: i128 = n / d;
        let r0: i128 = n % d;
        let q: i128 = if r0 < 0i128 { q0 - 1i128 } else { q0 };
        proof {
            lemma_trunc_div_rem(n as int, d as int, q0 as int, r0 as int);
            assert(q * d <= n && n < (q + 1) * d) by (nonlinear_arith)
                requires
                    d > 0,
                    n == q0 * d + r0,
                    -d < r0,
                    r0 < d,
                    q as int == (if r0 < 0 { q0 - 1 } else { q0 as int });
            assert((i64::MIN as int) <= q && q <= (i64::MAX as int)) by (nonlinear_arith)
                requires
                    (i64::MIN as int) <= n <= (i64::MAX as int),
                    1 <= d <= (i64::MAX as int),
                    q * d <= n,
                    n < (q + 1) * d;
        }
        q as i64
    }

    /// Mirror of `Rational::ceil` (`rational.rs:176-183`).
    /// Also proves `ceil` NEVER overflows `i64` for any well-formed `Rational`.
    pub fn ceil(self) -> (res: i64)
        requires
            self.wf(),
        ensures
            ((res as int) - 1) * (self.den as int) < (self.num as int),
            (self.num as int) <= (res as int) * (self.den as int),
    {
        let n: i128 = self.num as i128;
        let d: i128 = self.den as i128;
        // Exact Rust `i128::div_euclid` / `rem_euclid` implementation for `d > 0`.
        let q0: i128 = n / d;
        let r0: i128 = n % d;
        let q: i128 = if r0 < 0i128 { q0 - 1i128 } else { q0 };
        let r: i128 = if r0 < 0i128 { r0 + d } else { r0 };
        let res: i128 = if r == 0i128 { q } else { q + 1i128 };
        proof {
            lemma_trunc_div_rem(n as int, d as int, q0 as int, r0 as int);
            assert(n == q * d + r && 0 <= r < d) by (nonlinear_arith)
                requires
                    d > 0,
                    n == q0 * d + r0,
                    -d < r0,
                    r0 < d,
                    q as int == (if r0 < 0 { q0 - 1 } else { q0 as int }),
                    r as int == (if r0 < 0 { r0 + d } else { r0 as int });
            assert((i64::MIN as int) <= res && res <= (i64::MAX as int)) by (nonlinear_arith)
                requires
                    (i64::MIN as int) <= n <= (i64::MAX as int),
                    1 <= d <= (i64::MAX as int),
                    n == q * d + r,
                    0 <= r < d,
                    res as int == (if r == 0 { q as int } else { q + 1 });
            assert((res - 1) * d < n && n <= res * d) by (nonlinear_arith)
                requires
                    d > 0,
                    n == q * d + r,
                    0 <= r < d,
                    res as int == (if r == 0 { q as int } else { q + 1 });
        }
        res as i64
    }

    /// Mirror of `Rational::trunc` (`rational.rs:185-187`).
    pub fn trunc(self) -> (res: i64)
        requires
            self.wf(),
        ensures
            self.num >= 0 ==> ((res as int) * (self.den as int) <= (self.num as int)
                && (self.num as int) < ((res as int) + 1) * (self.den as int)),
            self.num < 0 ==> (((res as int) - 1) * (self.den as int) < (self.num as int)
                && (self.num as int) <= (res as int) * (self.den as int)),
    {
        let n: i128 = self.num as i128;
        let d: i128 = self.den as i128;
        let q: i128 = n / d;
        proof {
            let ghost r: int = if n >= 0 { (n as int) % (d as int) } else { -((-(n as int)) % (d as int)) };
            lemma_trunc_div_rem(n as int, d as int, q as int, r);
            if self.num >= 0 {
                assert(q * d <= n && n < (q + 1) * d) by (nonlinear_arith)
                    requires
                        d > 0,
                        n == q * d + r,
                        0 <= r,
                        r < d;
            } else {
                assert((q - 1) * d < n && n <= q * d) by (nonlinear_arith)
                    requires
                        d > 0,
                        n == q * d + r,
                        -d < r,
                        r <= 0;
            }
        }
        q as i64
    }

    /// Mirror of `Rational::round` (`rational.rs:190-196`, ties away from zero).
    /// Also proves `round` NEVER overflows `i64` for any well-formed `Rational`.
    pub fn round(self) -> (res: i64)
        requires
            self.wf(),
        ensures
            // Distance to `res` is at most 1/2 (i.e. `2 * |num - res * den| <= den`),
            // and exact ties round away from zero.
            2 * abs_int((self.num as int) - (res as int) * (self.den as int)) <= self.den as int,
            (2 * ((self.num as int) - (res as int) * (self.den as int)) == self.den as int) ==> self.num < 0,
            (2 * ((res as int) * (self.den as int) - (self.num as int)) == self.den as int) ==> self.num > 0,
    {
        let n: i128 = self.num as i128;
        let d: i128 = self.den as i128;
        let q: i128 = n / d;
        let raw_rem: i128 = n % d;
        let rem: i128 = if raw_rem < 0i128 { -raw_rem } else { raw_rem };
        let res: i128 = if rem * 2i128 >= d {
            if n >= 0i128 { q + 1i128 } else { q - 1i128 }
        } else {
            q
        };
        proof {
            lemma_trunc_div_rem(n as int, d as int, q as int, raw_rem as int);
            assert((i64::MIN as int) <= res && res <= (i64::MAX as int)) by (nonlinear_arith)
                requires
                    (i64::MIN as int) <= n <= (i64::MAX as int),
                    1 <= d <= (i64::MAX as int),
                    n == q * d + raw_rem,
                    rem == abs_int(raw_rem as int),
                    rem < d,
                    (n >= 0 ==> raw_rem >= 0) && (n <= 0 ==> raw_rem <= 0),
                    res as int == (if rem * 2 >= d { if n >= 0 { q + 1 } else { q - 1 } } else { q as int });
            assert(2 * abs_int((n as int) - (res as int) * (d as int)) <= d as int
                && ((2 * ((n as int) - (res as int) * (d as int)) == d as int) ==> n < 0)
                && ((2 * ((res as int) * (d as int) - (n as int)) == d as int) ==> n > 0)) by (nonlinear_arith)
                requires
                    d > 0,
                    n == q * d + raw_rem,
                    rem == abs_int(raw_rem as int),
                    rem < d,
                    (n >= 0 ==> raw_rem >= 0) && (n <= 0 ==> raw_rem <= 0),
                    res as int == (if rem * 2 >= d { if n >= 0 { q + 1 } else { q - 1 } } else { q as int });
        }
        res as i64
    }
}

// ---------------------------------------------------------------------------
// Machine-checked overflow witness (`const Q: Rational` vs SMT `Real`)
// ---------------------------------------------------------------------------

/// Proves the exact overflow witness used for Queue Item #2:
/// `a = 1 / 3_037_000_500`, `b = 1 / 3_037_000_501`.
/// Their exact mathematical sum is `6_074_001_001 / 9_223_372_040_037_250_500`, which is
/// already in lowest terms (`gcd == 1`) with reduced denominator `> i64::MAX`
/// (`9_223_372_036_854_775_807`). Therefore `Rational::checked_add(a, b)` MUST return `None`,
/// whereas unbounded SMT `Real` arithmetic succeeds.
pub fn prove_rational_add_overflow_witness()
{
    let a = Rational::new(1i128, 3_037_000_500i128);
    let b = Rational::new(1i128, 3_037_000_501i128);
    match (a, b) {
        (Some(ra), Some(rb)) => {
            let sum = ra.checked_add(rb);
            proof {
                // Consecutive integers p = 3_037_000_500 and q = p + 1 are coprime, and
                // (p + q) = 2p + 1 is coprime to both p and q, so gcd(p + q, p * q) == 1.
                let p: int = 3_037_000_500int;
                let q: int = 3_037_000_501int;
                let s_num: int = 6_074_001_001int;
                let s_den: int = 9_223_372_040_037_250_500int;
                assert(s_num == p + q && s_den == p * q && s_num == 2int * p + 1int && s_den == p * (p + 1int)) by (nonlinear_arith)
                    requires
                        p == 3_037_000_500int,
                        q == 3_037_000_501int,
                        s_num == 6_074_001_001int,
                        s_den == 9_223_372_040_037_250_500int;
                assert(s_den > i64::MAX as int);
                // If `sum == Some(r)`, then `r.num * s_den == s_num * r.den` and `r.den <= i64::MAX`.
                if let Some(r) = sum {
                    // Recover exact fractions `ra.num * p == ra.den` and `rb.num * q == rb.den`,
                    // which forces `r.num * (p * q) == (p + q) * r.den`.
                    assert((r.num as int) * s_den == s_num * (r.den as int)) by (nonlinear_arith)
                        requires
                            (ra.num as int) * p == 1 * (ra.den as int),
                            (rb.num as int) * q == 1 * (rb.den as int),
                            (r.num as int) * ((ra.den as int) * (rb.den as int))
                                == ((ra.num as int) * (rb.den as int) + (rb.num as int) * (ra.den as int))
                                    * (r.den as int),
                            ra.den > 0,
                            rb.den > 0,
                            s_num == p + q,
                            s_den == p * q;
                    // Exact Bezout identity for `2p + 1` and `p * (p + 1)`:
                    //   (2p + 1)^2 - 4 * p * (p + 1) == 1.
                    assert(s_num * s_num - 4int * s_den == 1int) by (nonlinear_arith)
                        requires
                            s_num == 2int * p + 1int,
                            s_den == p * (p + 1int);
                    // Multiply both sides by `r.den`:
                    //   r.den == s_num * (s_num * r.den) - 4 * s_den * r.den
                    //         == s_num * (r.num * s_den) - 4 * s_den * r.den
                    //         == s_den * (s_num * r.num - 4 * r.den)!
                    let mult: int = s_num * (r.num as int) - 4int * (r.den as int);
                    assert((r.den as int) == s_den * mult) by (nonlinear_arith)
                        requires
                            s_num * s_num - 4int * s_den == 1int,
                            (r.num as int) * s_den == s_num * (r.den as int),
                            mult == s_num * (r.num as int) - 4int * (r.den as int);
                    assert(mult >= 1int && (r.den as int) >= s_den) by (nonlinear_arith)
                        requires
                            r.den > 0,
                            s_den > 0,
                            (r.den as int) == s_den * mult;
                    // Contradiction: `r.den <= i64::MAX < s_den`!
                    assert(false);
                }
            }
            assert(sum.is_none());
        }
        _ => {}
    }
}

fn main() {}

} // verus!
