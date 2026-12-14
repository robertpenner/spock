# Verus Proofs for `spock_ir` Numeric Kernels

Standalone [Verus](https://github.com/verus-lang/verus) verification modules for the pure Rust numeric kernels in `crates/spock_ir`: IEEE 754 / FP8 bit-packing (`float.rs`) and exact rational arithmetic (`rational.rs`).

## Modules

### `float_bits.rs`

Verifies the software bit-packing, single-rounding `f16`/`f8` rounding kernels, and canonical value operations from [`crates/spock_ir/src/float.rs`](../../crates/spock_ir/src/float.rs) (`f16_to_f64`, `f64_to_f16`, `f8e4m3fn_to_f64`, `f64_to_f8e4m3fn`, `round_scaled_to_f16`, `round_scaled_to_f8e4m3fn`, `FloatVal::from_bits`, `negate`, `abs`, and `total_cmp_key`).

Verified properties (259 obligations, 0 errors, 0 `assume` / `admit` / `external_body`):

1. **Shift-safety, panic-freedom, and canonical NaN across all `2^64` inputs**
   - `f64_bits_to_f16` and `f64_bits_to_f8e4m3fn` execute without shift overflow or arithmetic panic on every `u64` bit pattern, and always produce canonical NaN (`0x7E00` for `f16`, `0x7F` for `f8e4m3fn`) when the input is NaN.
2. **Exact round-trip identity across all `f16` and `f8` bit patterns**
   - `lemma_f16_round_trip`: for every `u16` pattern `h`, `f64_bits_to_f16(f16_to_f64_bits(h)) == h` for every non-NaN value (normals, subnormals, signed zeroes, infinities) and `0x7E00` for every NaN.
   - `lemma_f8_round_trip`: for every `u8` pattern `b`, `f64_bits_to_f8e4m3fn(f8e4m3fn_to_f64_bits(b)) == b` for every non-NaN value (normals, subnormals, signed zeroes) and `0x7F` for both NaN encodings (`0x7F`, `0xFF`).
3. **`FloatVal` representation invariants and total order**
   - `from_bits` enforces width masking and NaN canonicalization (`wf()`).
   - `negate` preserves `wf()`, fixes NaN, and is an involution (`negate(negate(x)) == x`) across all four widths (`f8`, `f16`, `f32`, `f64`).
   - `abs` preserves `wf()`, is idempotent (`abs(abs(x)) == abs(x)`), and satisfies `abs(negate(x)) == abs(x)`.
   - `lemma_total_cmp_key_injective`: `total_cmp_key` is injective on well-formed values of the same width, proving `Ord` agrees with `Eq`.
4. **Machine-checked double-rounding witnesses (legacy `f64`-intermediate defect)**
   - `lemma_f16_double_rounding_witness`: proves the exact rational `1.0004882812500000001` sits strictly above the `f16` midpoint `1 + 2^-11` (`1.00048828125`) and strictly below the `f64` tie threshold `(1 + 2^-11) + 2^-53`, so parsing via `f64` rounds down to `0x3FF0_0200_0000_0000` and `f64_bits_to_f16` returns `0x3C00` (`1.0`) instead of `0x3C01` (`1 + 2^-10`).
   - `lemma_f8_double_rounding_witness`: proves `1.0625000000000000001` sits strictly above the `f8` midpoint `1 + 2^-4` (`1.0625`) and strictly below `(1 + 2^-4) + 2^-53`, so parsing via `f64` produces `0x3FF1_0000_0000_0000` and `f64_bits_to_f8e4m3fn` returns `0x38` (`1.0`) instead of `0x39` (`1.125`).
5. **Exact single-rounding optimality for `round_scaled_to_f16` and `round_scaled_to_f8e4m3fn`**
   - `round_scaled_to_f16(neg, q, inexact)` and `round_scaled_to_f8e4m3fn(neg, q, inexact)` are panic-free, shift-safe across all `q: u64` (including the post-shift overflow checks at `shift <= 53` for `f16` and `shift <= 60` for `f8`), preserve canonical encoding (`spec_canonical_f16` / `spec_canonical_f8`), and satisfy the exact mathematical round-to-nearest-ties-to-even predicates `spec_is_rne_f16_mag` and `spec_is_rne_f8` across all `q: u64` and `inexact: bool` (including subnormal carries, normal carries, `f16` overflow at `>= 65520`, and `f8` overflow strictly above `464` with the tie at `464` rounding down to `448 = 0x7E`).
   - `lemma_f16_val_mono` and `lemma_f8_val_mono`: prove strict monotonicity of decoded magnitudes across all finite `f16` (`0x0000..=0x7BFF`) and `f8` (`0x00..=0x7E`) bit patterns.
   - `prove_single_rounding_witnesses`: proves that the exact scaled-decimal-to-`(q, inexact)` conversion in `parse_small_float` followed by `round_scaled_to_f16` / `round_scaled_to_f8e4m3fn` yields `0x3C01` for `1.0004882812500000001f16`, `0x6801` (`2050.0`) for `2049 + 2^-42`, and `0x39` (`1.125`) for `1.0625000000000000001f8`.

### `rational.rs`

Verifies the exact signed 64-bit rational kernel from [`crates/spock_ir/src/rational.rs`](../../crates/spock_ir/src/rational.rs) (`gcd_u128`, `Rational::new`, `checked_neg`, `abs`, `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, `cmp_rational`, `floor`, `ceil`, `trunc`, `round`).

Verified properties (104 obligations, 0 errors, 0 `assume` / `admit` / `external_body`):

1. **`gcd_u128` termination and exactness**
   - Terminates for all `(u128, u128)` pairs and returns the exact mathematical greatest common divisor (`is_gcd`).
2. **Canonical invariant preservation and zero intermediate overflow**
   - `Rational::new` is panic-free on all `(i128, i128)` inputs (including `i128::MIN`), returns `Some(r)` only when `r.den > 0`, `r.num == 0 ==> r.den == 1`, and `gcd(|r.num|, r.den) == 1`, and preserves exact fraction equality `r.num * den == num * r.den`.
   - `checked_neg`, `abs`, `checked_add`, `checked_sub`, `checked_mul`, and `checked_div` never overflow intermediate `i128` arithmetic, preserve `wf()`, and match exact mathematical rational arithmetic whenever they return `Some`.
3. **Total ordering and integer rounding**
   - `cmp_rational` (`Ord::cmp`) is overflow-free in `i128` and exact against cross-multiplication `a.num * b.den <=> b.num * a.den`.
   - `floor`, `ceil`, `trunc`, and `round` (ties away from zero) satisfy their exact mathematical inequalities and never overflow `i64` for any well-formed `Rational`.
   - In particular, `ceil` and `round` cannot overflow `i64::MAX` or `i64::MIN`: if `den == 1` then the remainder is `0`, and if `den >= 2` then `|num / den| <= 2^62`, leaving ample headroom for `+/- 1`.
4. **Machine-checked `checked_add` overflow witness (`const Q: Rational` vs SMT `Real`)**
   - `prove_rational_add_overflow_witness`: constructs `a = 1 / 3_037_000_500` and `b = 1 / 3_037_000_501`, proves via the exact Bezout identity `(2p + 1)^2 - 4p(p + 1) == 1` that their exact sum `6_074_001_001 / 9_223_372_040_037_250_500` is in lowest terms with denominator `> i64::MAX`, and concludes `ra.checked_add(rb).is_none()`.

## Proof Boundary (What Remains Outside Verus)

- These files are standalone Verus models mirroring `crates/spock_ir/src/float.rs` and `crates/spock_ir/src/rational.rs`, not compiled into the Cargo workspace. Correspondence between the production crate functions and the Verus mirrors is maintained by inspection.
- In `float_bits.rs`, `f64::from_bits` / `f64::to_bits` conversions are modeled directly on `u64` bit patterns, and the single-rounding proofs cover `round_scaled_to_f16` / `round_scaled_to_f8e4m3fn` plus the exact `u128` division witnesses; decimal string tokenization (`parse_small_float`) is verified by exhaustive Rust unit tests in `crates/spock_ir/src/float.rs` across all finite `f8` and `f16` bit patterns and midpoints.
- In `rational.rs`, `i128::div_euclid` and `i128::rem_euclid` (used in `floor` and `ceil`) are expanded to their exact Rust stdlib definitions over `/` and `%` for `d > 0` so no `assume_specification` is required.
- Downstream consumers of `Rational` and `FloatVal` (such as constant folding in `spock_ir`, SMT encoding in `spock_smt`, and trace serialization in `spock-trace`) are outside these kernel proofs.

## Running Verification

```bash
# Verify float_bits.rs (259 verified, 0 errors)
verus --triggers-mode silent --rlimit 20 formal/verus/float_bits.rs

# Verify rational.rs (104 verified, 0 errors)
verus --triggers-mode silent --rlimit 20 formal/verus/rational.rs
```
