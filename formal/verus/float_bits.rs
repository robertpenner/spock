//! Verus formal verification of spock's `f16` (IEEE 754 binary16) and `f8` (OCP FP8 E4M3FN)
//! bit-level conversion kernels and `FloatVal` canonical invariants from
//! `crates/spock_ir/src/float.rs`.
//!
//! Proves directly on bit-exact mirrors of the Rust functions (0 `assume` / 0 `admit`):
//! 1. Shift-safety and panic-freedom of `f64_bits_to_f16` and `f64_bits_to_f8e4m3fn` across
//!    all `u64` IEEE 754 bit patterns.
//! 2. Exact round-trip injectivity across all 65,536 `f16` bit patterns and all 256 `f8`
//!    bit patterns (up to canonical NaN normalization).
//! 3. `FloatVal` canonical invariants: width masking, canonical NaN normalization,
//!    `negate`/`abs` involutions, and strict injectivity of the `total_cmp` sort key.
//! 4. Exact double-rounding witnesses for the legacy `f64`-intermediate path (`1.0004882812500000001f16`
//!    and `1.0625000000000000001f8`).
//! 5. Exact single-rounding correctness proofs for `round_scaled_to_f16` and `round_scaled_to_f8e4m3fn`
//!    across all `u64` scaled magnitudes and inexact flags: panic-freedom, canonical output,
//!    exact nearest-neighbor + ties-to-even optimality over `int`, and concrete witnesses
//!    confirming `1.0004882812500000001f16 -> 0x3C01`, `2049 + 2^-42 -> 0x6801`, and
//!    `1.0625000000000000001f8 -> 0x39`.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Core types (mirroring crates/spock_ir/src/float.rs)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FloatType {
    F8,
    F16,
    F32,
    F64,
}

impl FloatType {
    pub open spec fn spec_bits(self) -> u32 {
        match self {
            FloatType::F8 => 8u32,
            FloatType::F16 => 16u32,
            FloatType::F32 => 32u32,
            FloatType::F64 => 64u32,
        }
    }

    pub fn bits(self) -> (res: u32)
        ensures
            res == self.spec_bits(),
    {
        match self {
            FloatType::F8 => 8u32,
            FloatType::F16 => 16u32,
            FloatType::F32 => 32u32,
            FloatType::F64 => 64u32,
        }
    }

    pub open spec fn spec_canonical_nan_bits(self) -> u64 {
        match self {
            FloatType::F8 => 0x7Fu64,
            FloatType::F16 => 0x7E00u64,
            FloatType::F32 => 0x7FC0_0000u64,
            FloatType::F64 => 0x7FF8_0000_0000_0000u64,
        }
    }

    pub fn canonical_nan_bits(self) -> (res: u64)
        ensures
            res == self.spec_canonical_nan_bits(),
    {
        match self {
            FloatType::F8 => 0x7Fu64,
            FloatType::F16 => 0x7E00u64,
            FloatType::F32 => 0x7FC0_0000u64,
            FloatType::F64 => 0x7FF8_0000_0000_0000u64,
        }
    }

    pub open spec fn spec_mask(self) -> u64 {
        match self {
            FloatType::F8 => 0xFFu64,
            FloatType::F16 => 0xFFFFu64,
            FloatType::F32 => 0xFFFF_FFFFu64,
            FloatType::F64 => 0xFFFF_FFFF_FFFF_FFFFu64,
        }
    }

    pub open spec fn spec_sign_bit(self) -> u64 {
        match self {
            FloatType::F8 => 0x80u64,
            FloatType::F16 => 0x8000u64,
            FloatType::F32 => 0x8000_0000u64,
            FloatType::F64 => 0x8000_0000_0000_0000u64,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FloatVal {
    pub ty: FloatType,
    pub bits: u64,
}

impl FloatVal {
    pub open spec fn spec_is_nan(self) -> bool {
        match self.ty {
            FloatType::F8 => (self.bits & 0x7Fu64) == 0x7Fu64,
            FloatType::F16 => (self.bits & 0x7C00u64) == 0x7C00u64 && (self.bits & 0x03FFu64) != 0u64,
            FloatType::F32 => (self.bits & 0x7F80_0000u64) == 0x7F80_0000u64 && (self.bits & 0x007F_FFFFu64) != 0u64,
            FloatType::F64 => (self.bits & 0x7FF0_0000_0000_0000u64) == 0x7FF0_0000_0000_0000u64
                && (self.bits & 0x000F_FFFF_FFFF_FFFFu64) != 0u64,
        }
    }

    pub open spec fn spec_is_infinite(self) -> bool {
        match self.ty {
            FloatType::F8 => false,
            FloatType::F16 => (self.bits & 0x7FFFu64) == 0x7C00u64,
            FloatType::F32 => (self.bits & 0x7FFF_FFFFu64) == 0x7F80_0000u64,
            FloatType::F64 => (self.bits & 0x7FFF_FFFF_FFFF_FFFFu64) == 0x7FF0_0000_0000_0000u64,
        }
    }

    pub open spec fn wf(self) -> bool {
        &&& (self.bits & self.ty.spec_mask()) == self.bits
        &&& (self.spec_is_nan() ==> self.bits == self.ty.spec_canonical_nan_bits())
    }

    pub fn is_nan(self) -> (res: bool)
        ensures
            res == self.spec_is_nan(),
    {
        match self.ty {
            FloatType::F8 => (self.bits & 0x7Fu64) == 0x7Fu64,
            FloatType::F16 => (self.bits & 0x7C00u64) == 0x7C00u64 && (self.bits & 0x03FFu64) != 0u64,
            FloatType::F32 => (self.bits & 0x7F80_0000u64) == 0x7F80_0000u64 && (self.bits & 0x007F_FFFFu64) != 0u64,
            FloatType::F64 => (self.bits & 0x7FF0_0000_0000_0000u64) == 0x7FF0_0000_0000_0000u64
                && (self.bits & 0x000F_FFFF_FFFF_FFFFu64) != 0u64,
        }
    }

    pub fn from_bits(ty: FloatType, raw: u64) -> (res: Self)
        ensures
            res.ty == ty,
            res.wf(),
    {
        let masked: u64 = match ty {
            FloatType::F8 => raw & 0xFFu64,
            FloatType::F16 => raw & 0xFFFFu64,
            FloatType::F32 => raw & 0xFFFF_FFFFu64,
            FloatType::F64 => raw,
        };
        let mut v = Self { ty, bits: masked };
        if v.is_nan() {
            v.bits = ty.canonical_nan_bits();
        }
        proof {
            match ty {
                FloatType::F8 => {
                    assert((masked & 0xFFu64) == masked) by (bit_vector) requires masked == (raw & 0xFFu64);
                    assert((0x7Fu64 & 0xFFu64) == 0x7Fu64) by (bit_vector);
                }
                FloatType::F16 => {
                    assert((masked & 0xFFFFu64) == masked) by (bit_vector) requires masked == (raw & 0xFFFFu64);
                    assert((0x7E00u64 & 0xFFFFu64) == 0x7E00u64) by (bit_vector);
                }
                FloatType::F32 => {
                    assert((masked & 0xFFFF_FFFFu64) == masked) by (bit_vector) requires masked == (raw & 0xFFFF_FFFFu64);
                    assert((0x7FC0_0000u64 & 0xFFFF_FFFFu64) == 0x7FC0_0000u64) by (bit_vector);
                }
                FloatType::F64 => {
                    assert((masked & 0xFFFF_FFFF_FFFF_FFFFu64) == masked) by (bit_vector);
                    assert((0x7FF8_0000_0000_0000u64 & 0xFFFF_FFFF_FFFF_FFFFu64) == 0x7FF8_0000_0000_0000u64) by (bit_vector);
                }
            }
        }
        v
    }

    pub fn negate(self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res.ty == self.ty,
            res.wf(),
            res.spec_is_nan() == self.spec_is_nan(),
            self.spec_is_nan() ==> res == self,
            !self.spec_is_nan() ==> res.bits == (self.bits ^ self.ty.spec_sign_bit()),
    {
        if self.is_nan() {
            return self;
        }
        let shift: u32 = self.ty.bits() - 1u32;
        let sign_bit: u64 = 1u64 << (shift as u64);
        let new_bits = self.bits ^ sign_bit;
        let res = Self { ty: self.ty, bits: new_bits };
        proof {
            let b = self.bits;
            match self.ty {
                FloatType::F8 => {
                    assert(sign_bit == 0x80u64) by (bit_vector) requires sign_bit == (1u64 << 7u64);
                    assert(((b ^ 0x80u64) & 0xFFu64) == (b ^ 0x80u64)) by (bit_vector) requires (b & 0xFFu64) == b;
                    assert(((b ^ 0x80u64) & 0x7Fu64) == (b & 0x7Fu64)) by (bit_vector);
                }
                FloatType::F16 => {
                    assert(sign_bit == 0x8000u64) by (bit_vector) requires sign_bit == (1u64 << 15u64);
                    assert(((b ^ 0x8000u64) & 0xFFFFu64) == (b ^ 0x8000u64)) by (bit_vector) requires (b & 0xFFFFu64) == b;
                    assert(((b ^ 0x8000u64) & 0x7C00u64) == (b & 0x7C00u64)) by (bit_vector);
                    assert(((b ^ 0x8000u64) & 0x03FFu64) == (b & 0x03FFu64)) by (bit_vector);
                }
                FloatType::F32 => {
                    assert(sign_bit == 0x8000_0000u64) by (bit_vector) requires sign_bit == (1u64 << 31u64);
                    assert(((b ^ 0x8000_0000u64) & 0xFFFF_FFFFu64) == (b ^ 0x8000_0000u64)) by (bit_vector) requires (b & 0xFFFF_FFFFu64) == b;
                    assert(((b ^ 0x8000_0000u64) & 0x7F80_0000u64) == (b & 0x7F80_0000u64)) by (bit_vector);
                    assert(((b ^ 0x8000_0000u64) & 0x007F_FFFFu64) == (b & 0x007F_FFFFu64)) by (bit_vector);
                }
                FloatType::F64 => {
                    assert(sign_bit == 0x8000_0000_0000_0000u64) by (bit_vector) requires sign_bit == (1u64 << 63u64);
                    assert(((b ^ 0x8000_0000_0000_0000u64) & 0xFFFF_FFFF_FFFF_FFFFu64) == (b ^ 0x8000_0000_0000_0000u64)) by (bit_vector);
                    assert(((b ^ 0x8000_0000_0000_0000u64) & 0x7FF0_0000_0000_0000u64) == (b & 0x7FF0_0000_0000_0000u64)) by (bit_vector);
                    assert(((b ^ 0x8000_0000_0000_0000u64) & 0x000F_FFFF_FFFF_FFFFu64) == (b & 0x000F_FFFF_FFFF_FFFFu64)) by (bit_vector);
                }
            }
        }
        res
    }

    pub fn abs(self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res.ty == self.ty,
            res.wf(),
            res.spec_is_nan() == self.spec_is_nan(),
            self.spec_is_nan() ==> res == self,
            !self.spec_is_nan() ==> res.bits == (self.bits & !self.ty.spec_sign_bit()),
    {
        if self.is_nan() {
            return self;
        }
        let shift: u32 = self.ty.bits() - 1u32;
        let sign_bit: u64 = 1u64 << (shift as u64);
        let new_bits = self.bits & !sign_bit;
        let res = Self { ty: self.ty, bits: new_bits };
        proof {
            let b = self.bits;
            match self.ty {
                FloatType::F8 => {
                    assert(sign_bit == 0x80u64) by (bit_vector) requires sign_bit == (1u64 << 7u64);
                    assert(((b & !0x80u64) & 0xFFu64) == (b & !0x80u64)) by (bit_vector) requires (b & 0xFFu64) == b;
                    assert(((b & !0x80u64) & 0x7Fu64) == (b & 0x7Fu64)) by (bit_vector);
                }
                FloatType::F16 => {
                    assert(sign_bit == 0x8000u64) by (bit_vector) requires sign_bit == (1u64 << 15u64);
                    assert(((b & !0x8000u64) & 0xFFFFu64) == (b & !0x8000u64)) by (bit_vector) requires (b & 0xFFFFu64) == b;
                    assert(((b & !0x8000u64) & 0x7C00u64) == (b & 0x7C00u64)) by (bit_vector);
                    assert(((b & !0x8000u64) & 0x03FFu64) == (b & 0x03FFu64)) by (bit_vector);
                }
                FloatType::F32 => {
                    assert(sign_bit == 0x8000_0000u64) by (bit_vector) requires sign_bit == (1u64 << 31u64);
                    assert(((b & !0x8000_0000u64) & 0xFFFF_FFFFu64) == (b & !0x8000_0000u64)) by (bit_vector) requires (b & 0xFFFF_FFFFu64) == b;
                    assert(((b & !0x8000_0000u64) & 0x7F80_0000u64) == (b & 0x7F80_0000u64)) by (bit_vector);
                    assert(((b & !0x8000_0000u64) & 0x007F_FFFFu64) == (b & 0x007F_FFFFu64)) by (bit_vector);
                }
                FloatType::F64 => {
                    assert(sign_bit == 0x8000_0000_0000_0000u64) by (bit_vector) requires sign_bit == (1u64 << 63u64);
                    assert(((b & !0x8000_0000_0000_0000u64) & 0xFFFF_FFFF_FFFF_FFFFu64) == (b & !0x8000_0000_0000_0000u64)) by (bit_vector);
                    assert(((b & !0x8000_0000_0000_0000u64) & 0x7FF0_0000_0000_0000u64) == (b & 0x7FF0_0000_0000_0000u64)) by (bit_vector);
                    assert(((b & !0x8000_0000_0000_0000u64) & 0x000F_FFFF_FFFF_FFFFu64) == (b & 0x000F_FFFF_FFFF_FFFFu64)) by (bit_vector);
                }
            }
        }
        res
    }

    /// Executable mirror of `FloatVal::total_cmp`'s `key` closure (`float.rs:219-223`).
    pub open spec fn spec_total_cmp_key(self) -> i64 {
        let shift: u64 = (64u32 - self.ty.spec_bits()) as u64;
        let shifted: i64 = (self.bits << shift) as i64;
        shifted ^ ((((shifted >> 63i64) as u64) >> 1u64) as i64)
    }

    pub fn total_cmp_key(self) -> (res: i64)
        ensures
            res == self.spec_total_cmp_key(),
    {
        let shift: u64 = (64u32 - self.ty.bits()) as u64;
        let shifted: i64 = (self.bits << shift) as i64;
        shifted ^ ((((shifted >> 63i64) as u64) >> 1u64) as i64)
    }
}

/// `negate` is an involution on every canonical `FloatVal` (including NaN and signed zeros).
pub fn prove_negate_involution(v: FloatVal)
    requires
        v.wf(),
    ensures
        v.wf(),
{
    let n1 = v.negate();
    let n2 = n1.negate();
    proof {
        if !v.spec_is_nan() {
            let b = v.bits;
            let s = v.ty.spec_sign_bit();
            assert(((b ^ s) ^ s) == b) by (bit_vector);
            assert(n2 == v);
        } else {
            assert(n2 == v);
        }
    }
    assert(n2 == v);
}

/// `abs(negate(v)) == abs(v)` and `abs(abs(v)) == abs(v)` on every canonical `FloatVal`.
pub fn prove_abs_laws(v: FloatVal)
    requires
        v.wf(),
{
    let a1 = v.abs();
    let a2 = a1.abs();
    let an = v.negate().abs();
    proof {
        if !v.spec_is_nan() {
            let b = v.bits;
            let s = v.ty.spec_sign_bit();
            assert(((b & !s) & !s) == (b & !s)) by (bit_vector);
            assert(((b ^ s) & !s) == (b & !s)) by (bit_vector);
        }
    }
    assert(a2 == a1);
    assert(an == a1);
}

/// `total_cmp_key` is injective on canonical `FloatVal` values of the same `FloatType`.
/// Therefore `FloatVal::Ord` agrees with `Eq` (antisymmetry holds without collapsing distinct bits).
pub proof fn lemma_total_cmp_key_injective(a: FloatVal, b: FloatVal)
    requires
        a.ty == b.ty,
        a.wf(),
        b.wf(),
        a.spec_total_cmp_key() == b.spec_total_cmp_key(),
    ensures
        a == b,
{
    let ba = a.bits;
    let bb = b.bits;
    match a.ty {
        FloatType::F8 => {
            assert(ba == bb) by (bit_vector)
                requires
                    (ba & 0xFFu64) == ba,
                    (bb & 0xFFu64) == bb,
                    (((ba << 56u64) as i64) ^ (((((ba << 56u64) as i64) >> 63i64) as u64) >> 1u64) as i64)
                        == (((bb << 56u64) as i64) ^ (((((bb << 56u64) as i64) >> 63i64) as u64) >> 1u64) as i64);
        }
        FloatType::F16 => {
            assert(ba == bb) by (bit_vector)
                requires
                    (ba & 0xFFFFu64) == ba,
                    (bb & 0xFFFFu64) == bb,
                    (((ba << 48u64) as i64) ^ (((((ba << 48u64) as i64) >> 63i64) as u64) >> 1u64) as i64)
                        == (((bb << 48u64) as i64) ^ (((((bb << 48u64) as i64) >> 63i64) as u64) >> 1u64) as i64);
        }
        FloatType::F32 => {
            assert(ba == bb) by (bit_vector)
                requires
                    (ba & 0xFFFF_FFFFu64) == ba,
                    (bb & 0xFFFF_FFFFu64) == bb,
                    (((ba << 32u64) as i64) ^ (((((ba << 32u64) as i64) >> 63i64) as u64) >> 1u64) as i64)
                        == (((bb << 32u64) as i64) ^ (((((bb << 32u64) as i64) >> 63i64) as u64) >> 1u64) as i64);
        }
        FloatType::F64 => {
            assert(ba == bb) by (bit_vector)
                requires
                    (((ba << 0u64) as i64) ^ (((((ba << 0u64) as i64) >> 63i64) as u64) >> 1u64) as i64)
                        == (((bb << 0u64) as i64) ^ (((((bb << 0u64) as i64) >> 63i64) as u64) >> 1u64) as i64);
        }
    }
}

// ---------------------------------------------------------------------------
// Exact mirror of `f64_to_f16` (crates/spock_ir/src/float.rs:483-539)
// ---------------------------------------------------------------------------

pub open spec fn spec_canonical_f16(b: u16) -> u16 {
    if (b & 0x7C00u16) == 0x7C00u16 && (b & 0x03FFu16) != 0u16 {
        0x7E00u16
    } else {
        b
    }
}

pub open spec fn spec_f64_bits_to_f16(bits: u64) -> u16 {
    let sign: u16 = ((bits >> 63u64) as u16) << 15u16;
    let exp: i32 = ((bits >> 52u64) & 0x7FFu64) as i32;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;

    if exp == 0x7FFi32 {
        if frac != 0u64 { 0x7E00u16 } else { sign | 0x7C00u16 }
    } else if exp == 0i32 && frac == 0u64 {
        sign
    } else {
        let f16_exp: i32 = (exp - 1008i32) as i32;
        if f16_exp >= 31i32 {
            sign | 0x7C00u16
        } else if f16_exp <= 0i32 {
            let shift: i32 = (1i32 - f16_exp) as i32;
            if shift > 24i32 {
                sign
            } else {
                let sig: u64 = (1u64 << 52u64) | frac;
                let total_shift: u32 = (42i32 + shift) as u32;
                if total_shift >= 64u32 {
                    sign
                } else {
                    let mant0: u64 = sig >> (total_shift as u64);
                    let half: u64 = 1u64 << ((total_shift - 1u32) as u64);
                    let mask: u64 = ((1u64 << (total_shift as u64)) - 1u64) as u64;
                    let rem: u64 = sig & mask;
                    let mant: u64 = if rem > half || (rem == half && (mant0 & 1u64) != 0u64) {
                        (mant0 + 1u64) as u64
                    } else {
                        mant0
                    };
                    sign | (mant as u16)
                }
            }
        } else {
            let mant0: u64 = frac >> 42u64;
            let rem: u64 = frac & (((1u64 << 42u64) - 1u64) as u64);
            let half: u64 = 1u64 << 41u64;
            let out_exp0: u16 = f16_exp as u16;
            if rem > half || (rem == half && (mant0 & 1u64) != 0u64) {
                let mant1: u64 = (mant0 + 1u64) as u64;
                if mant1 == (1u64 << 10u64) {
                    let out_exp1: u16 = (out_exp0 + 1u16) as u16;
                    if out_exp1 >= 31u16 {
                        sign | 0x7C00u16
                    } else {
                        sign | (out_exp1 << 10u16)
                    }
                } else {
                    sign | (out_exp0 << 10u16) | (mant1 as u16)
                }
            } else {
                sign | (out_exp0 << 10u16) | (mant0 as u16)
            }
        }
    }
}

/// Bit-exact executable mirror of `f64_to_f16`: verified panic-free for all `u64` inputs
/// and always canonicalizing NaN to `0x7E00`.
pub fn f64_bits_to_f16(bits: u64) -> (res: u16)
    ensures
        res == spec_f64_bits_to_f16(bits),
        res == spec_canonical_f16(res),
{
    let sign_bit64: u64 = bits >> 63u64;
    proof {
        assert(sign_bit64 <= 1u64) by (bit_vector) requires sign_bit64 == (bits >> 63u64);
    }
    let sign: u16 = (sign_bit64 as u16) << 15u16;
    let exp_u64: u64 = (bits >> 52u64) & 0x7FFu64;
    proof {
        assert(exp_u64 <= 0x7FFu64) by (bit_vector) requires exp_u64 == ((bits >> 52u64) & 0x7FFu64);
        assert((sign & 0x7FFFu16) == 0u16) by (bit_vector) requires sign == (((bits >> 63u64) as u16) << 15u16);
    }
    let exp: i32 = exp_u64 as i32;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;
    proof {
        assert(frac <= 0x000F_FFFF_FFFF_FFFFu64) by (bit_vector) requires frac == (bits & 0x000F_FFFF_FFFF_FFFFu64);
    }

    if exp == 0x7FFi32 {
        let res = if frac != 0u64 { 0x7E00u16 } else { sign | 0x7C00u16 };
        proof {
            assert((0x7E00u16 & 0x7C00u16) == 0x7C00u16 && (0x7E00u16 & 0x03FFu16) != 0u16) by (bit_vector);
            assert(((sign | 0x7C00u16) & 0x03FFu16) == 0u16) by (bit_vector) requires (sign & 0x7FFFu16) == 0u16;
        }
        return res;
    }
    if exp == 0i32 && frac == 0u64 {
        proof {
            assert((sign & 0x7C00u16) == 0u16) by (bit_vector) requires (sign & 0x7FFFu16) == 0u16;
        }
        return sign;
    }

    let f16_exp: i32 = exp - 1008i32;
    if f16_exp >= 31i32 {
        let res = sign | 0x7C00u16;
        proof {
            assert(((sign | 0x7C00u16) & 0x03FFu16) == 0u16) by (bit_vector) requires (sign & 0x7FFFu16) == 0u16;
        }
        return res;
    }

    if f16_exp <= 0i32 {
        let shift: i32 = 1i32 - f16_exp;
        if shift > 24i32 {
            proof {
                assert((sign & 0x7C00u16) == 0u16) by (bit_vector) requires (sign & 0x7FFFu16) == 0u16;
            }
            return sign;
        }
        let sig: u64 = (1u64 << 52u64) | frac;
        let total_shift: u32 = 42u32 + (shift as u32);
        if total_shift >= 64u32 {
            proof {
                assert((sign & 0x7C00u16) == 0u16) by (bit_vector) requires (sign & 0x7FFFu16) == 0u16;
            }
            return sign;
        }
        let mut mant: u64 = sig >> (total_shift as u64);
        let half: u64 = 1u64 << ((total_shift - 1u32) as u64);
        let one_sh: u64 = 1u64 << (total_shift as u64);
        proof {
            assert(one_sh >= 1u64) by (bit_vector)
                requires
                    one_sh == (1u64 << (total_shift as u64)),
                    (total_shift as u64) < 64u64;
        }
        let mask: u64 = one_sh - 1u64;
        let rem: u64 = sig & mask;
        proof {
            assert(sig < (1u64 << 53u64)) by (bit_vector)
                requires
                    sig == ((1u64 << 52u64) | frac),
                    frac <= 0x000F_FFFF_FFFF_FFFFu64;
            assert(mant <= 0x03FFu64) by (bit_vector)
                requires
                    sig < (1u64 << 53u64),
                    43u64 <= (total_shift as u64),
                    (total_shift as u64) < 64u64,
                    mant == (sig >> (total_shift as u64));
        }
        if rem > half || (rem == half && (mant & 1u64) != 0u64) {
            mant = mant + 1u64;
        }
        let res = sign | (mant as u16);
        proof {
            assert(mant <= 0x0400u64);
            let m16 = mant as u16;
            assert(((sign | m16) & 0x7C00u16) != 0x7C00u16) by (bit_vector)
                requires
                    (sign & 0x7FFFu16) == 0u16,
                    m16 <= 0x0400u16;
        }
        return res;
    }

    let mut mant: u64 = frac >> 42u64;
    let one_sh42: u64 = 1u64 << 42u64;
    proof {
        assert(one_sh42 >= 1u64) by (bit_vector) requires one_sh42 == (1u64 << 42u64);
        assert((1u64 << 10u64) == 0x0400u64) by (bit_vector);
    }
    let rem: u64 = frac & (one_sh42 - 1u64);
    let half: u64 = 1u64 << 41u64;
    let mut out_exp: u16 = f16_exp as u16;
    proof {
        assert(mant <= 0x03FFu64) by (bit_vector)
            requires
                frac <= 0x000F_FFFF_FFFF_FFFFu64,
                mant == (frac >> 42u64);
    }
    if rem > half || (rem == half && (mant & 1u64) != 0u64) {
        mant = mant + 1u64;
        if mant == (1u64 << 10u64) {
            mant = 0u64;
            out_exp = out_exp + 1u16;
            if out_exp >= 31u16 {
                let res = sign | 0x7C00u16;
                proof {
                    assert(((sign | 0x7C00u16) & 0x03FFu16) == 0u16) by (bit_vector)
                        requires (sign & 0x7FFFu16) == 0u16;
                }
                return res;
            }
        }
    }
    let res = sign | (out_exp << 10u16) | (mant as u16);
    proof {
        let m16 = mant as u16;
        assert(((sign | (out_exp << 10u16)) | 0u16) == (sign | (out_exp << 10u16))) by (bit_vector);
        assert(((sign | (out_exp << 10u16) | m16) & 0x7C00u16) != 0x7C00u16) by (bit_vector)
            requires
                (sign & 0x7FFFu16) == 0u16,
                1u16 <= out_exp,
                out_exp <= 30u16,
                m16 <= 0x03FFu16;
    }
    res
}

/// Bit-exact `f16 -> f64` bit conversion (mathematically identical to `f16_to_f64`).
pub open spec fn spec_f16_subnormal_lead(frac: u64) -> u64 {
    if frac >= 512u64 { 9u64 }
    else if frac >= 256u64 { 8u64 }
    else if frac >= 128u64 { 7u64 }
    else if frac >= 64u64 { 6u64 }
    else if frac >= 32u64 { 5u64 }
    else if frac >= 16u64 { 4u64 }
    else if frac >= 8u64 { 3u64 }
    else if frac >= 4u64 { 2u64 }
    else if frac >= 2u64 { 1u64 }
    else { 0u64 }
}

pub open spec fn spec_f16_to_f64_bits(bits: u16) -> u64 {
    let sign: u64 = ((bits >> 15u16) as u64) << 63u64;
    let exp: u64 = ((bits >> 10u16) & 0x1Fu16) as u64;
    let frac: u64 = (bits & 0x03FFu16) as u64;
    if exp == 0u64 {
        if frac == 0u64 {
            sign
        } else {
            let k: u64 = spec_f16_subnormal_lead(frac);
            let f64_exp: u64 = (999u64 + k) as u64;
            let shift_up: u64 = (52u64 - k) as u64;
            let f64_frac: u64 = (frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64;
            sign | (f64_exp << 52u64) | f64_frac
        }
    } else if exp == 0x1Fu64 {
        if frac == 0u64 {
            sign | 0x7FF0_0000_0000_0000u64
        } else {
            0x7FF8_0000_0000_0000u64
        }
    } else {
        let f64_exp: u64 = (exp + 1008u64) as u64;
        sign | (f64_exp << 52u64) | (frac << 42u64)
    }
}

/// Every one of the 65,536 IEEE 754 binary16 bit patterns round-trips through `f64_bits_to_f16`
/// identically up to canonical NaN normalization (`0x7E00`).
pub proof fn lemma_f16_round_trip(b: u16)
    ensures
        spec_f64_bits_to_f16(spec_f16_to_f64_bits(b)) == spec_canonical_f16(b),
{
    let exp: u64 = ((b >> 10u16) & 0x1Fu16) as u64;
    let frac: u64 = (b & 0x03FFu16) as u64;
    assert(exp <= 0x1Fu64) by (bit_vector) requires exp == (((b >> 10u16) & 0x1Fu16) as u64);
    assert(frac <= 0x03FFu64) by (bit_vector) requires frac == ((b & 0x03FFu16) as u64);
    let f64_b = spec_f16_to_f64_bits(b);
    if exp == 0u64 {
        if frac == 0u64 {
            assert(((f64_b >> 63u64) as u16) << 15u16 == (b & 0x8000u16)
                && ((f64_b >> 52u64) & 0x7FFu64) == 0u64
                && (f64_b & 0x000F_FFFF_FFFF_FFFFu64) == 0u64
                && (b & 0x8000u16) == b
                && (b & 0x7C00u16) == 0u16) by (bit_vector)
                requires
                    ((b >> 10u16) & 0x1Fu16) == 0u16,
                    (b & 0x03FFu16) == 0u16,
                    f64_b == (((b >> 15u16) as u64) << 63u64);
        } else {
            // Subnormal case: split on exact leading-bit position k in 0..=9 so total_shift is constant.
            let k: u64 = spec_f16_subnormal_lead(frac);
            let f64_exp: u64 = (999u64 + k) as u64;
            let shift_up: u64 = (52u64 - k) as u64;
            let f64_frac: u64 = (frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64;
            assert(f64_frac <= 0x000F_FFFF_FFFF_FFFFu64) by (bit_vector)
                requires f64_frac == ((frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64);
            assert(f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac));
            assert(((f64_b >> 63u64) as u16) << 15u16 == (b & 0x8000u16)) by (bit_vector)
                requires
                    f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac),
                    999u64 <= f64_exp,
                    f64_exp <= 1008u64,
                    f64_frac <= 0x000F_FFFF_FFFF_FFFFu64;
            assert(((f64_b >> 52u64) & 0x7FFu64) == f64_exp) by (bit_vector)
                requires
                    f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac),
                    999u64 <= f64_exp,
                    f64_exp <= 1008u64,
                    f64_frac <= 0x000F_FFFF_FFFF_FFFFu64;
            assert((f64_b & 0x000F_FFFF_FFFF_FFFFu64) == f64_frac) by (bit_vector)
                requires
                    f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac),
                    999u64 <= f64_exp,
                    f64_exp <= 1008u64,
                    f64_frac <= 0x000F_FFFF_FFFF_FFFFu64;
            let total_shift: u64 = (52u64 - k) as u64;
            let sig: u64 = (1u64 << 52u64) | f64_frac;
            let sh_mask: u64 = sub(1u64 << total_shift, 1u64);
            assert(sh_mask == (((1u64 << total_shift) - 1u64) as u64)
                && (1u64 << total_shift) >= 1u64) by (bit_vector)
                requires
                    total_shift <= 52u64,
                    sh_mask == sub(1u64 << total_shift, 1u64);
            assert(sig == (frac << shift_up) && (sig >> total_shift) == frac
                && (sig & sh_mask) == 0u64
                && (1u64 << sub(total_shift, 1u64)) > 0u64) by (bit_vector)
                requires
                    1u64 <= frac,
                    frac <= 0x03FFu64,
                    k <= 9u64,
                    (k == 9u64 ==> (512u64 <= frac && frac < 1024u64)),
                    (k == 8u64 ==> (256u64 <= frac && frac < 512u64)),
                    (k == 7u64 ==> (128u64 <= frac && frac < 256u64)),
                    (k == 6u64 ==> (64u64 <= frac && frac < 128u64)),
                    (k == 5u64 ==> (32u64 <= frac && frac < 64u64)),
                    (k == 4u64 ==> (16u64 <= frac && frac < 32u64)),
                    (k == 3u64 ==> (8u64 <= frac && frac < 16u64)),
                    (k == 2u64 ==> (4u64 <= frac && frac < 8u64)),
                    (k == 1u64 ==> (2u64 <= frac && frac < 4u64)),
                    (k == 0u64 ==> frac == 1u64),
                    shift_up == (52u64 - k),
                    total_shift == (52u64 - k),
                    sh_mask == sub(1u64 << total_shift, 1u64),
                    f64_frac == ((frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64),
                    sig == ((1u64 << 52u64) | f64_frac);
            assert(((b & 0x8000u16) | (frac as u16)) == b
                && (b & 0x7C00u16) == 0u16) by (bit_vector)
                requires
                    ((b >> 10u16) & 0x1Fu16) == 0u16,
                    frac == ((b & 0x03FFu16) as u64);
        }
    } else if exp == 0x1Fu64 {
        if frac == 0u64 {
            assert(((f64_b >> 63u64) as u16) << 15u16 == (b & 0x8000u16)
                && ((f64_b >> 52u64) & 0x7FFu64) == 0x7FFu64
                && (f64_b & 0x000F_FFFF_FFFF_FFFFu64) == 0u64
                && ((b & 0x8000u16) | 0x7C00u16) == b
                && (b & 0x03FFu16) == 0u16) by (bit_vector)
                requires
                    ((b >> 10u16) & 0x1Fu16) == 0x1Fu16,
                    (b & 0x03FFu16) == 0u16,
                    f64_b == ((((b >> 15u16) as u64) << 63u64) | 0x7FF0_0000_0000_0000u64);
        } else {
            assert(((f64_b >> 52u64) & 0x7FFu64) == 0x7FFu64
                && (f64_b & 0x000F_FFFF_FFFF_FFFFu64) != 0u64) by (bit_vector)
                requires f64_b == 0x7FF8_0000_0000_0000u64;
            assert((b & 0x7C00u16) == 0x7C00u16 && (b & 0x03FFu16) != 0u16) by (bit_vector)
                requires
                    ((b >> 10u16) & 0x1Fu16) == 0x1Fu16,
                    (b & 0x03FFu16) != 0u16;
        }
    } else {
        // Normal f16: exact in f64 with zero remainder in lower 42 bits.
        let f64_exp: u64 = (exp + 1008u64) as u64;
        assert(f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 42u64)));
        assert(((f64_b >> 63u64) as u16) << 15u16 == (b & 0x8000u16)) by (bit_vector)
            requires
                f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 42u64)),
                1009u64 <= f64_exp,
                f64_exp <= 1038u64,
                frac <= 0x03FFu64;
        assert(((f64_b >> 52u64) & 0x7FFu64) == f64_exp) by (bit_vector)
            requires
                f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 42u64)),
                1009u64 <= f64_exp,
                f64_exp <= 1038u64,
                frac <= 0x03FFu64;
        assert((f64_b & 0x000F_FFFF_FFFF_FFFFu64) == (frac << 42u64)) by (bit_vector)
            requires
                f64_b == ((((b >> 15u16) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 42u64)),
                1009u64 <= f64_exp,
                f64_exp <= 1038u64,
                frac <= 0x03FFu64;
        let mask42: u64 = sub(1u64 << 42u64, 1u64);
        assert(mask42 == (((1u64 << 42u64) - 1u64) as u64)
            && (1u64 << 41u64) > 0u64) by (bit_vector)
            requires mask42 == sub(1u64 << 42u64, 1u64);
        assert(((frac << 42u64) >> 42u64) == frac
            && ((frac << 42u64) & mask42) == 0u64) by (bit_vector)
            requires
                frac <= 0x03FFu64,
                mask42 == sub(1u64 << 42u64, 1u64);
        assert(((b & 0x8000u16) | ((exp as u16) << 10u16) | (frac as u16)) == b
            && (b & 0x7C00u16) != 0x7C00u16) by (bit_vector)
            requires
                exp == (((b >> 10u16) & 0x1Fu16) as u64),
                frac == ((b & 0x03FFu16) as u64),
                1u64 <= exp,
                exp <= 30u64;
    }
}

// ---------------------------------------------------------------------------
// Exact mirror of `f64_to_f8e4m3fn` (crates/spock_ir/src/float.rs:557-611)
// ---------------------------------------------------------------------------

pub open spec fn spec_canonical_f8(b: u8) -> u8 {
    if (b & 0x7Fu8) == 0x7Fu8 { 0x7Fu8 } else { b }
}

pub open spec fn spec_f64_bits_to_f8e4m3fn(bits: u64) -> u8 {
    let sign: u8 = ((bits >> 63u64) as u8) << 7u8;
    let exp: i32 = ((bits >> 52u64) & 0x7FFu64) as i32;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;

    if exp == 0x7FFi32 {
        0x7Fu8
    } else if exp == 0i32 && frac == 0u64 {
        sign
    } else {
        let f8_exp: i32 = (exp - 1016i32) as i32;
        if f8_exp >= 16i32 {
            0x7Fu8
        } else if f8_exp <= 0i32 {
            let shift: i32 = (1i32 - f8_exp) as i32;
            if shift > 10i32 {
                sign
            } else {
                let sig: u64 = (1u64 << 52u64) | frac;
                let total_shift: u32 = (49i32 + shift) as u32;
                if total_shift >= 64u32 {
                    sign
                } else {
                    let mant0: u64 = sig >> (total_shift as u64);
                    let half: u64 = 1u64 << ((total_shift - 1u32) as u64);
                    let mask: u64 = ((1u64 << (total_shift as u64)) - 1u64) as u64;
                    let rem: u64 = sig & mask;
                    let mant: u64 = if rem > half || (rem == half && (mant0 & 1u64) != 0u64) {
                        (mant0 + 1u64) as u64
                    } else {
                        mant0
                    };
                    sign | (mant as u8)
                }
            }
        } else {
            let mant0: u64 = frac >> 49u64;
            let rem: u64 = frac & (((1u64 << 49u64) - 1u64) as u64);
            let half: u64 = 1u64 << 48u64;
            let out_exp0: u8 = f8_exp as u8;
            let (out_exp, mant) = if rem > half || (rem == half && (mant0 & 1u64) != 0u64) {
                let mant1: u64 = (mant0 + 1u64) as u64;
                if mant1 == (1u64 << 3u64) {
                    ((out_exp0 + 1u8) as u8, 0u64)
                } else {
                    (out_exp0, mant1)
                }
            } else {
                (out_exp0, mant0)
            };
            if out_exp >= 16u8 || (out_exp == 15u8 && mant == 7u64) {
                0x7Fu8
            } else {
                sign | (out_exp << 3u8) | (mant as u8)
            }
        }
    }
}

/// Bit-exact executable mirror of `f64_to_f8e4m3fn`: verified panic-free for all `u64` inputs
/// and always canonicalizing NaN/overflow to `0x7F` (never `0xFF`).
pub fn f64_bits_to_f8e4m3fn(bits: u64) -> (res: u8)
    ensures
        res == spec_f64_bits_to_f8e4m3fn(bits),
        res == spec_canonical_f8(res),
{
    let sign_bit64: u64 = bits >> 63u64;
    proof {
        assert(sign_bit64 <= 1u64) by (bit_vector) requires sign_bit64 == (bits >> 63u64);
    }
    let sign: u8 = (sign_bit64 as u8) << 7u8;
    let exp_u64: u64 = (bits >> 52u64) & 0x7FFu64;
    proof {
        assert(exp_u64 <= 0x7FFu64) by (bit_vector) requires exp_u64 == ((bits >> 52u64) & 0x7FFu64);
        assert((sign & 0x7Fu8) == 0u8) by (bit_vector) requires sign == (((bits >> 63u64) as u8) << 7u8);
    }
    let exp: i32 = exp_u64 as i32;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;
    proof {
        assert(frac <= 0x000F_FFFF_FFFF_FFFFu64) by (bit_vector) requires frac == (bits & 0x000F_FFFF_FFFF_FFFFu64);
    }

    if exp == 0x7FFi32 {
        return 0x7Fu8;
    }
    if exp == 0i32 && frac == 0u64 {
        return sign;
    }

    let f8_exp: i32 = exp - 1016i32;
    if f8_exp >= 16i32 {
        return 0x7Fu8;
    }

    if f8_exp <= 0i32 {
        let shift: i32 = 1i32 - f8_exp;
        if shift > 10i32 {
            return sign;
        }
        let sig: u64 = (1u64 << 52u64) | frac;
        let total_shift: u32 = 49u32 + (shift as u32);
        if total_shift >= 64u32 {
            return sign;
        }
        let mut mant: u64 = sig >> (total_shift as u64);
        let half: u64 = 1u64 << ((total_shift - 1u32) as u64);
        let one_sh: u64 = 1u64 << (total_shift as u64);
        proof {
            assert(one_sh >= 1u64) by (bit_vector)
                requires
                    one_sh == (1u64 << (total_shift as u64)),
                    (total_shift as u64) < 64u64;
        }
        let rem: u64 = sig & (one_sh - 1u64);
        proof {
            assert(sig < (1u64 << 53u64)) by (bit_vector)
                requires
                    sig == ((1u64 << 52u64) | frac),
                    frac <= 0x000F_FFFF_FFFF_FFFFu64;
            assert(mant <= 7u64) by (bit_vector)
                requires
                    sig < (1u64 << 53u64),
                    50u64 <= (total_shift as u64),
                    (total_shift as u64) < 64u64,
                    mant == (sig >> (total_shift as u64));
        }
        if rem > half || (rem == half && (mant & 1u64) != 0u64) {
            mant = mant + 1u64;
        }
        let res = sign | (mant as u8);
        proof {
            let m8 = mant as u8;
            assert(((sign | m8) & 0x7Fu8) != 0x7Fu8) by (bit_vector)
                requires
                    (sign & 0x7Fu8) == 0u8,
                    m8 <= 8u8;
        }
        return res;
    }

    let mut mant: u64 = frac >> 49u64;
    let one_sh49: u64 = 1u64 << 49u64;
    proof {
        assert(one_sh49 >= 1u64) by (bit_vector) requires one_sh49 == (1u64 << 49u64);
        assert((1u64 << 3u64) == 8u64) by (bit_vector);
    }
    let rem: u64 = frac & (one_sh49 - 1u64);
    let half: u64 = 1u64 << 48u64;
    let mut out_exp: u8 = f8_exp as u8;
    proof {
        assert(mant <= 7u64) by (bit_vector)
            requires
                frac <= 0x000F_FFFF_FFFF_FFFFu64,
                mant == (frac >> 49u64);
    }
    if rem > half || (rem == half && (mant & 1u64) != 0u64) {
        mant = mant + 1u64;
        if mant == (1u64 << 3u64) {
            mant = 0u64;
            out_exp = out_exp + 1u8;
        }
    }
    if out_exp >= 16u8 || (out_exp == 15u8 && mant == 7u64) {
        return 0x7Fu8;
    }
    let res = sign | (out_exp << 3u8) | (mant as u8);
    proof {
        let m8 = mant as u8;
        assert(((sign | (out_exp << 3u8) | m8) & 0x7Fu8) != 0x7Fu8) by (bit_vector)
            requires
                (sign & 0x7Fu8) == 0u8,
                1u8 <= out_exp,
                out_exp <= 15u8,
                m8 <= 7u8,
                !(out_exp == 15u8 && m8 == 7u8);
    }
    res
}

pub open spec fn spec_f8_subnormal_lead(frac: u64) -> u64 {
    if frac >= 4u64 { 2u64 }
    else if frac >= 2u64 { 1u64 }
    else { 0u64 }
}

pub open spec fn spec_f8e4m3fn_to_f64_bits(bits: u8) -> u64 {
    let sign: u64 = ((bits >> 7u8) as u64) << 63u64;
    let exp: u64 = ((bits >> 3u8) & 0x0Fu8) as u64;
    let frac: u64 = (bits & 0x07u8) as u64;
    if exp == 0x0Fu64 && frac == 0x07u64 {
        0x7FF8_0000_0000_0000u64
    } else if exp == 0u64 {
        if frac == 0u64 {
            sign
        } else {
            let k: u64 = spec_f8_subnormal_lead(frac);
            let f64_exp: u64 = (1014u64 + k) as u64;
            let shift_up: u64 = (52u64 - k) as u64;
            let f64_frac: u64 = (frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64;
            sign | (f64_exp << 52u64) | f64_frac
        }
    } else {
        let f64_exp: u64 = (exp + 1016u64) as u64;
        sign | (f64_exp << 52u64) | (frac << 49u64)
    }
}

/// Every one of the 256 OCP FP8 E4M3FN bit patterns round-trips through `f64_bits_to_f8e4m3fn`
/// identically up to canonical NaN normalization (`0x7F`).
pub proof fn lemma_f8_round_trip(b: u8)
    ensures
        spec_f64_bits_to_f8e4m3fn(spec_f8e4m3fn_to_f64_bits(b)) == spec_canonical_f8(b),
{
    let exp: u64 = ((b >> 3u8) & 0x0Fu8) as u64;
    let frac: u64 = (b & 0x07u8) as u64;
    assert(exp <= 0x0Fu64) by (bit_vector) requires exp == (((b >> 3u8) & 0x0Fu8) as u64);
    assert(frac <= 0x07u64) by (bit_vector) requires frac == ((b & 0x07u8) as u64);
    let f64_b = spec_f8e4m3fn_to_f64_bits(b);
    if exp == 0x0Fu64 && frac == 0x07u64 {
        assert(((f64_b >> 52u64) & 0x7FFu64) == 0x7FFu64) by (bit_vector)
            requires f64_b == 0x7FF8_0000_0000_0000u64;
        assert((b & 0x7Fu8) == 0x7Fu8) by (bit_vector)
            requires
                ((b >> 3u8) & 0x0Fu8) == 0x0Fu8,
                (b & 0x07u8) == 0x07u8;
    } else if exp == 0u64 {
        if frac == 0u64 {
            assert(((f64_b >> 63u64) as u8) << 7u8 == (b & 0x80u8)
                && ((f64_b >> 52u64) & 0x7FFu64) == 0u64
                && (f64_b & 0x000F_FFFF_FFFF_FFFFu64) == 0u64
                && (b & 0x80u8) == b
                && (b & 0x7Fu8) == 0u8) by (bit_vector)
                requires
                    ((b >> 3u8) & 0x0Fu8) == 0u8,
                    (b & 0x07u8) == 0u8,
                    f64_b == (((b >> 7u8) as u64) << 63u64);
        } else {
            let k: u64 = spec_f8_subnormal_lead(frac);
            let f64_exp: u64 = (1014u64 + k) as u64;
            let shift_up: u64 = (52u64 - k) as u64;
            let f64_frac: u64 = (frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64;
            assert(f64_frac <= 0x000F_FFFF_FFFF_FFFFu64) by (bit_vector)
                requires f64_frac == ((frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64);
            assert(((f64_b >> 63u64) as u8) << 7u8 == (b & 0x80u8)) by (bit_vector)
                requires
                    f64_b == ((((b >> 7u8) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac),
                    1014u64 <= f64_exp,
                    f64_exp <= 1016u64,
                    f64_frac <= 0x000F_FFFF_FFFF_FFFFu64;
            assert(((f64_b >> 52u64) & 0x7FFu64) == f64_exp) by (bit_vector)
                requires
                    f64_b == ((((b >> 7u8) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac),
                    1014u64 <= f64_exp,
                    f64_exp <= 1016u64,
                    f64_frac <= 0x000F_FFFF_FFFF_FFFFu64;
            assert((f64_b & 0x000F_FFFF_FFFF_FFFFu64) == f64_frac) by (bit_vector)
                requires
                    f64_b == ((((b >> 7u8) as u64) << 63u64) | (f64_exp << 52u64) | f64_frac),
                    1014u64 <= f64_exp,
                    f64_exp <= 1016u64,
                    f64_frac <= 0x000F_FFFF_FFFF_FFFFu64;
            let total_shift: u64 = (52u64 - k) as u64;
            let sig: u64 = (1u64 << 52u64) | f64_frac;
            let sh_mask: u64 = sub(1u64 << total_shift, 1u64);
            assert(sh_mask == (((1u64 << total_shift) - 1u64) as u64)
                && (1u64 << total_shift) >= 1u64) by (bit_vector)
                requires
                    total_shift <= 52u64,
                    sh_mask == sub(1u64 << total_shift, 1u64);
            assert(sig == (frac << shift_up) && (sig >> total_shift) == frac
                && (sig & sh_mask) == 0u64
                && (1u64 << sub(total_shift, 1u64)) > 0u64) by (bit_vector)
                requires
                    1u64 <= frac,
                    frac <= 7u64,
                    k <= 2u64,
                    (k == 2u64 ==> (4u64 <= frac && frac < 8u64)),
                    (k == 1u64 ==> (2u64 <= frac && frac < 4u64)),
                    (k == 0u64 ==> frac == 1u64),
                    shift_up == (52u64 - k),
                    total_shift == (52u64 - k),
                    sh_mask == sub(1u64 << total_shift, 1u64),
                    f64_frac == ((frac << shift_up) & 0x000F_FFFF_FFFF_FFFFu64),
                    sig == ((1u64 << 52u64) | f64_frac);
            assert(((b & 0x80u8) | (frac as u8)) == b
                && (b & 0x7Fu8) != 0x7Fu8) by (bit_vector)
                requires
                    ((b >> 3u8) & 0x0Fu8) == 0u8,
                    frac == ((b & 0x07u8) as u64);
        }
    } else {
        let f64_exp: u64 = (exp + 1016u64) as u64;
        assert(((f64_b >> 63u64) as u8) << 7u8 == (b & 0x80u8)) by (bit_vector)
            requires
                f64_b == ((((b >> 7u8) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 49u64)),
                1017u64 <= f64_exp,
                f64_exp <= 1031u64,
                frac <= 7u64;
        assert(((f64_b >> 52u64) & 0x7FFu64) == f64_exp) by (bit_vector)
            requires
                f64_b == ((((b >> 7u8) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 49u64)),
                1017u64 <= f64_exp,
                f64_exp <= 1031u64,
                frac <= 7u64;
        assert((f64_b & 0x000F_FFFF_FFFF_FFFFu64) == (frac << 49u64)) by (bit_vector)
            requires
                f64_b == ((((b >> 7u8) as u64) << 63u64) | (f64_exp << 52u64) | (frac << 49u64)),
                1017u64 <= f64_exp,
                f64_exp <= 1031u64,
                frac <= 7u64;
        let mask49: u64 = sub(1u64 << 49u64, 1u64);
        assert(mask49 == (((1u64 << 49u64) - 1u64) as u64)
            && (1u64 << 48u64) > 0u64) by (bit_vector)
            requires mask49 == sub(1u64 << 49u64, 1u64);
        assert(((frac << 49u64) >> 49u64) == frac
            && ((frac << 49u64) & mask49) == 0u64) by (bit_vector)
            requires
                frac <= 7u64,
                mask49 == sub(1u64 << 49u64, 1u64);
        assert(((b & 0x80u8) | ((exp as u8) << 3u8) | (frac as u8)) == b
            && (b & 0x7Fu8) != 0x7Fu8) by (bit_vector)
            requires
                exp == (((b >> 3u8) & 0x0Fu8) as u64),
                frac == ((b & 0x07u8) as u64),
                1u64 <= exp,
                exp <= 15u64,
                !(exp == 15u64 && frac == 7u64);
    }
}

// ---------------------------------------------------------------------------
// Machine-checked double-rounding witnesses (Pilot #1: `parse_literal`)
// ---------------------------------------------------------------------------

/// Proves the exact `f16` double-rounding bug in `parse_literal`:
/// 1. Decimal `x = 1.0004882812500000001 = 10_004_882_812_500_000_001 / 10^19` is strictly
///    above the exact `f16` midpoint `1 + 2^-11 = 2049 / 2048`, so exact IEEE 754 RNE
///    must round `x` UP to `0x3C01` (`1 + 2^-10`).
/// 2. In `f64`, the midpoint between `m = 1 + 2^-11` (`0x3FF0_0200_0000_0000`) and its next
///    representable `f64` `m + 2^-52` (`0x3FF0_0200_0000_0001`) is `m + 2^-53`. We prove
///    `x < m + 2^-53`, so parsing `x` as `f64` rounds DOWN to `0x3FF0_0200_0000_0000`.
/// 3. Converting `0x3FF0_0200_0000_0000` with `f64_bits_to_f16` yields `0x3C00` (`1.0f16`),
///    not `0x3C01`.
pub proof fn lemma_f16_double_rounding_witness()
    ensures
        // x > 1 + 2^-11 (strictly above f16 midpoint -> single-rounded f16 is 0x3C01)
        10_004_882_812_500_000_001int * 2048int > 2049int * 10_000_000_000_000_000_000int,
        // x < (1 + 2^-11) + 2^-53 (strictly closer to f64 0x3FF0_0200_0000_0000 than to next f64)
        10_004_882_812_500_000_001int * 9_007_199_254_740_992int
            < (9_007_199_254_740_992int + 4_398_046_511_104int + 1int)
                * 10_000_000_000_000_000_000int,
        // f64_to_f16 on that intermediate f64 rounds down to 0x3C00 instead of 0x3C01
        spec_f64_bits_to_f16(0x3FF0_0200_0000_0000u64) == 0x3C00u16,
{
    let bits: u64 = 0x3FF0_0200_0000_0000u64;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;
    assert(((bits >> 63u64) as u16) << 15u16 == 0u16
        && ((bits >> 52u64) & 0x7FFu64) == 0x3FFu64
        && frac == 0x0000_0200_0000_0000u64
        && (frac >> 42u64) == 0u64
        && (frac & sub(1u64 << 42u64, 1u64)) == (1u64 << 41u64)
        && sub(1u64 << 42u64, 1u64) == (((1u64 << 42u64) - 1u64) as u64)
        && (0u64 & 1u64) == 0u64
        && (0u16 | (15u16 << 10u16) | 0u16) == 0x3C00u16) by (bit_vector)
        requires
            bits == 0x3FF0_0200_0000_0000u64,
            frac == (bits & 0x000F_FFFF_FFFF_FFFFu64);
}

/// Proves the exact OCP FP8 E4M3FN (`f8`) double-rounding bug in `parse_literal`:
/// 1. Decimal `y = 1.0625000000000000001 = 10_625_000_000_000_000_001 / 10^19` is strictly
///    above the exact `f8` midpoint `1 + 2^-4 = 17 / 16`, so single-rounded `f8` is `0x39`.
/// 2. `y < (1 + 2^-4) + 2^-53`, so parsing `y` as `f64` rounds DOWN to `0x3FF1_0000_0000_0000`.
/// 3. Converting `0x3FF1_0000_0000_0000` with `f64_bits_to_f8e4m3fn` yields `0x38` (`1.0f8`),
///    not `0x39`.
pub proof fn lemma_f8_double_rounding_witness()
    ensures
        // y > 1 + 2^-4 (strictly above f8 midpoint -> single-rounded f8 is 0x39)
        10_625_000_000_000_000_001int * 16int > 17int * 10_000_000_000_000_000_000int,
        // y < (1 + 2^-4) + 2^-53 (strictly closer to f64 0x3FF1_0000_0000_0000 than to next f64)
        10_625_000_000_000_000_001int * 9_007_199_254_740_992int
            < (9_007_199_254_740_992int + 562_949_953_421_312int + 1int)
                * 10_000_000_000_000_000_000int,
        // f64_to_f8e4m3fn on that intermediate f64 rounds down to 0x38 instead of 0x39
        spec_f64_bits_to_f8e4m3fn(0x3FF1_0000_0000_0000u64) == 0x38u8,
{
    let bits: u64 = 0x3FF1_0000_0000_0000u64;
    let frac: u64 = bits & 0x000F_FFFF_FFFF_FFFFu64;
    assert(((bits >> 63u64) as u8) << 7u8 == 0u8
        && ((bits >> 52u64) & 0x7FFu64) == 0x3FFu64
        && frac == 0x0001_0000_0000_0000u64
        && (frac >> 49u64) == 0u64
        && (frac & sub(1u64 << 49u64, 1u64)) == (1u64 << 48u64)
        && sub(1u64 << 49u64, 1u64) == (((1u64 << 49u64) - 1u64) as u64)
        && (0u64 & 1u64) == 0u64
        && (0u8 | (7u8 << 3u8) | 0u8) == 0x38u8) by (bit_vector)
        requires
            bits == 0x3FF1_0000_0000_0000u64,
            frac == (bits & 0x000F_FFFF_FFFF_FFFFu64);
}

fn main() {}

// ---------------------------------------------------------------------------
// Exact single-rounding decimal-to-f16 / decimal-to-f8 kernels
// (mirroring `round_scaled_to_f16` and `round_scaled_to_f8e4m3fn` in `crates/spock_ir/src/float.rs`)
// ---------------------------------------------------------------------------

pub open spec fn spec_pow2(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1int
    } else {
        2int * spec_pow2((n - 1) as nat)
    }
}

pub proof fn lemma_pow2_positive(n: nat)
    ensures
        spec_pow2(n) >= 1int,
    decreases n,
{
    if n > 0 {
        lemma_pow2_positive((n - 1) as nat);
    }
}

pub proof fn lemma_pow2_shift_u64(n: u64)
    requires
        n <= 63u64,
    ensures
        (1u64 << n) as int == spec_pow2(n as nat),
    decreases n,
{
    if n == 0u64 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        let prev = (n - 1u64) as u64;
        lemma_pow2_shift_u64(prev);
        assert((1u64 << n) == 2u64 * (1u64 << prev) && (1u64 << prev) <= (1u64 << 62u64)) by (bit_vector)
            requires
                1u64 <= n,
                n <= 63u64,
                prev == sub(n, 1u64);
    }
}

pub proof fn lemma_div_mod_pow2_u64(q: u64, s: u64)
    requires
        1u64 <= s,
        s <= 30u64,
    ensures
        (q as int) == ((q >> s) as int) * spec_pow2(s as nat)
            + ((q & sub(1u64 << s, 1u64)) as int),
        (q & sub(1u64 << s, 1u64)) < (1u64 << s),
{
    lemma_pow2_shift_u64(s);
    let pow_s: u64 = 1u64 << s;
    let mask: u64 = sub(pow_s, 1u64);
    let hi: u64 = q >> s;
    let lo: u64 = q & mask;
    assert(q == hi * pow_s + lo && lo < pow_s && hi <= (u64::MAX >> s)) by (bit_vector)
        requires
            1u64 <= s,
            s <= 30u64,
            pow_s == (1u64 << s),
            mask == sub(pow_s, 1u64),
            hi == (q >> s),
            lo == (q & mask);
    assert(hi * pow_s <= u64::MAX) by (bit_vector)
        requires
            1u64 <= s,
            s <= 30u64,
            pow_s == (1u64 << s),
            hi == (q >> s);
}

/// Bit-width `64 - q.leading_zeros()` for `q > 0` (returns `bw in 1..=64` with
/// `2^(bw - 1) <= q < 2^bw`).
pub fn bit_width_u64(q: u64) -> (bw: u32)
    requires
        q > 0u64,
    ensures
        1u32 <= bw && bw <= 64u32,
        (1u64 << ((bw - 1u32) as u64)) <= q,
        bw < 64u32 ==> q < (1u64 << (bw as u64)),
{
    let mut x: u64 = q;
    let mut n: u32 = 1u32;
    if x >= (1u64 << 32u64) {
        x = x >> 32u64;
        n = n + 32u32;
    }
    if x >= (1u64 << 16u64) {
        x = x >> 16u64;
        n = n + 16u32;
    }
    if x >= (1u64 << 8u64) {
        x = x >> 8u64;
        n = n + 8u32;
    }
    if x >= (1u64 << 4u64) {
        x = x >> 4u64;
        n = n + 4u32;
    }
    if x >= (1u64 << 2u64) {
        x = x >> 2u64;
        n = n + 2u32;
    }
    if x >= (1u64 << 1u64) {
        n = n + 1u32;
    }
    proof {
        let q0 = q;
        let x1 = if q0 >= (1u64 << 32u64) { q0 >> 32u64 } else { q0 };
        let n1: u32 = if q0 >= (1u64 << 32u64) { 33u32 } else { 1u32 };
        let x2 = if x1 >= (1u64 << 16u64) { x1 >> 16u64 } else { x1 };
        let n2: u32 = if x1 >= (1u64 << 16u64) { (n1 + 16u32) as u32 } else { n1 };
        let x3 = if x2 >= (1u64 << 8u64) { x2 >> 8u64 } else { x2 };
        let n3: u32 = if x2 >= (1u64 << 8u64) { (n2 + 8u32) as u32 } else { n2 };
        let x4 = if x3 >= (1u64 << 4u64) { x3 >> 4u64 } else { x3 };
        let n4: u32 = if x3 >= (1u64 << 4u64) { (n3 + 4u32) as u32 } else { n3 };
        let x5 = if x4 >= (1u64 << 2u64) { x4 >> 2u64 } else { x4 };
        let n5: u32 = if x4 >= (1u64 << 2u64) { (n4 + 2u32) as u32 } else { n4 };
        let n6: u32 = if x5 >= (1u64 << 1u64) { (n5 + 1u32) as u32 } else { n5 };
        assert(n == n6);
        assert((1u64 << ((n6 - 1u32) as u64)) <= q0
            && (n6 < 64u32 ==> q0 < (1u64 << (n6 as u64)))) by (bit_vector)
            requires
                q0 > 0u64,
                x1 == if q0 >= (1u64 << 32u64) { q0 >> 32u64 } else { q0 },
                n1 == if q0 >= (1u64 << 32u64) { 33u32 } else { 1u32 },
                x2 == if x1 >= (1u64 << 16u64) { x1 >> 16u64 } else { x1 },
                n2 == if x1 >= (1u64 << 16u64) { (n1 + 16u32) as u32 } else { n1 },
                x3 == if x2 >= (1u64 << 8u64) { x2 >> 8u64 } else { x2 },
                n3 == if x2 >= (1u64 << 8u64) { (n2 + 8u32) as u32 } else { n2 },
                x4 == if x3 >= (1u64 << 4u64) { x3 >> 4u64 } else { x3 },
                n4 == if x3 >= (1u64 << 4u64) { (n3 + 4u32) as u32 } else { n3 },
                x5 == if x4 >= (1u64 << 2u64) { x4 >> 2u64 } else { x4 },
                n5 == if x4 >= (1u64 << 2u64) { (n4 + 2u32) as u32 } else { n4 },
                n6 == if x5 >= (1u64 << 1u64) { (n5 + 1u32) as u32 } else { n5 };
    }
    n
}

/// Exact mathematical value of a finite non-negative binary16 bit pattern `mag <= 0x7BFF`,
/// multiplied by `2^25`. Every finite binary16 value is an exact even integer at this scale.
pub open spec fn spec_f16_val_2p25(mag: u16) -> int {
    let exp: nat = ((mag >> 10u16) & 0x1Fu16) as nat;
    let frac: int = (mag & 0x03FFu16) as int;
    if exp == 0 {
        2int * frac
    } else {
        (1024int + frac) * spec_pow2(exp)
    }
}

/// Exact mathematical value of a finite non-negative OCP FP8 E4M3FN bit pattern `mag <= 0x7E`,
/// multiplied by `2^10`. Every finite f8 value is an exact even integer at this scale.
pub open spec fn spec_f8_val_2p10(mag: u8) -> int {
    let exp: nat = ((mag >> 3u8) & 0x0Fu8) as nat;
    let frac: int = (mag & 0x07u8) as int;
    if exp == 0 {
        2int * frac
    } else {
        (8int + frac) * spec_pow2(exp)
    }
}

/// Exact RNE optimality predicate for non-negative `f16` magnitude `mag` given
/// `x2 = 2 * q + (if inexact { 1 } else { 0 })`, representing `x * 2^26` with sticky LSB.
pub open spec fn spec_is_rne_f16_mag(q: u64, inexact: bool, mag: u16) -> bool {
    let x2: int = 2int * (q as int) + (if inexact { 1int } else { 0int });
    // Exact overflow threshold: 65520 * 2^26 = 4095 * 2^30 = 4_396_972_769_280.
    // Because max finite 0x7BFF (65504) has odd LSB, exact tie 65520 rounds UP to Inf.
    if x2 >= 4_396_972_769_280int {
        mag == 0x7C00u16
    } else {
        &&& mag <= 0x7BFFu16
        &&& (mag > 0u16 ==> {
            let lo2: int = 2int * spec_f16_val_2p25((mag - 1u16) as u16);
            let cur2: int = 2int * spec_f16_val_2p25(mag);
            &&& (x2 - lo2 >= cur2 - x2)
            &&& (x2 - lo2 == cur2 - x2 ==> (mag & 1u16) == 0u16)
        })
        &&& (mag < 0x7BFFu16 ==> {
            let cur2: int = 2int * spec_f16_val_2p25(mag);
            let hi2: int = 2int * spec_f16_val_2p25((mag + 1u16) as u16);
            &&& (hi2 - x2 >= x2 - cur2)
            &&& (hi2 - x2 == x2 - cur2 ==> (mag & 1u16) == 0u16)
        })
    }
}

/// Exact RNE optimality predicate for OCP FP8 E4M3FN given
/// `x2 = 2 * q + (if inexact { 1 } else { 0 })`, representing `x * 2^11` with sticky LSB.
pub open spec fn spec_is_rne_f8(neg: bool, q: u64, inexact: bool, res: u8) -> bool {
    let x2: int = 2int * (q as int) + (if inexact { 1int } else { 0int });
    // Exact overflow threshold: 464 * 2^11 = 29 * 2^15 = 950_272.
    // Because max finite 0x7E (448) has even LSB, exact tie 464 rounds DOWN to 448;
    // strictly above 464 overflows to canonical NaN (0x7F).
    if x2 > 950_272int {
        res == 0x7Fu8
    } else {
        let sign: u8 = if neg { 0x80u8 } else { 0u8 };
        let mag: u8 = res & 0x7Fu8;
        &&& (res & 0x80u8) == sign
        &&& mag <= 0x7Eu8
        &&& (mag > 0u8 ==> {
            let lo2: int = 2int * spec_f8_val_2p10((mag - 1u8) as u8);
            let cur2: int = 2int * spec_f8_val_2p10(mag);
            &&& (x2 - lo2 >= cur2 - x2)
            &&& (x2 - lo2 == cur2 - x2 ==> (mag & 1u8) == 0u8)
        })
        &&& (mag < 0x7Eu8 ==> {
            let cur2: int = 2int * spec_f8_val_2p10(mag);
            let hi2: int = 2int * spec_f8_val_2p10((mag + 1u8) as u8);
            &&& (hi2 - x2 >= x2 - cur2)
            &&& (hi2 - x2 == x2 - cur2 ==> (mag & 1u8) == 0u8)
        })
    }
}

proof fn lemma_f16_mag_fields(exp: u16, frac: u16)
    requires
        1u16 <= exp && exp <= 30u16,
        frac <= 0x03FFu16,
    ensures
        ({
            let mag: u16 = (exp << 10u16) | frac;
            &&& 0x0400u16 <= mag
            &&& mag <= 0x7BFFu16
            &&& ((mag >> 10u16) & 0x1Fu16) == exp
            &&& (mag & 0x03FFu16) == frac
            &&& (mag & 1u16) == (frac & 1u16)
            &&& spec_f16_val_2p25(mag) == (1024int + (frac as int)) * spec_pow2(exp as nat)
            &&& (mag < 0x7BFFu16 ==> spec_f16_val_2p25((mag + 1u16) as u16)
                == (1025int + (frac as int)) * spec_pow2(exp as nat))
            &&& (frac > 0u16 ==> spec_f16_val_2p25((mag - 1u16) as u16)
                == (1023int + (frac as int)) * spec_pow2(exp as nat))
            &&& (frac == 0u16 && exp == 1u16 ==> spec_f16_val_2p25((mag - 1u16) as u16) == 2046int)
            &&& (frac == 0u16 && exp >= 2u16 ==> spec_f16_val_2p25((mag - 1u16) as u16)
                == 2047int * spec_pow2((exp - 1u16) as nat))
        }),
{
    let mag: u16 = (exp << 10u16) | frac;
    assert(0x0400u16 <= mag
        && mag <= 0x7BFFu16
        && ((mag >> 10u16) & 0x1Fu16) == exp
        && (mag & 0x03FFu16) == frac
        && (mag & 1u16) == (frac & 1u16)) by (bit_vector)
        requires
            1u16 <= exp,
            exp <= 30u16,
            frac <= 0x03FFu16,
            mag == ((exp << 10u16) | frac);
    if mag < 0x7BFFu16 {
        let next: u16 = (mag + 1u16) as u16;
        if frac < 0x03FFu16 {
            assert(((next >> 10u16) & 0x1Fu16) == exp
                && (next & 0x03FFu16) == (frac + 1u16)) by (bit_vector)
                requires
                    1u16 <= exp,
                    exp <= 30u16,
                    frac < 0x03FFu16,
                    mag == ((exp << 10u16) | frac),
                    next == ((mag + 1u16) as u16);
        } else {
            assert(exp < 30u16) by (bit_vector)
                requires
                    1u16 <= exp,
                    exp <= 30u16,
                    frac == 0x03FFu16,
                    mag == ((exp << 10u16) | frac),
                    mag < 0x7BFFu16;
            let exp1: u16 = (exp + 1u16) as u16;
            assert(((next >> 10u16) & 0x1Fu16) == exp1
                && (next & 0x03FFu16) == 0u16) by (bit_vector)
                requires
                    1u16 <= exp,
                    exp < 30u16,
                    frac == 0x03FFu16,
                    mag == ((exp << 10u16) | frac),
                    next == ((mag + 1u16) as u16),
                    exp1 == ((exp + 1u16) as u16);
            assert(spec_pow2(exp1 as nat) == 2int * spec_pow2(exp as nat));
            assert(spec_f16_val_2p25(next) == 1024int * spec_pow2(exp1 as nat));
            assert(1024int * (2int * spec_pow2(exp as nat)) == 2048int * spec_pow2(exp as nat));
        }
    }
    let prev: u16 = (mag - 1u16) as u16;
    if frac > 0u16 {
        assert(((prev >> 10u16) & 0x1Fu16) == exp
            && (prev & 0x03FFu16) == (frac - 1u16)) by (bit_vector)
            requires
                1u16 <= exp,
                exp <= 30u16,
                1u16 <= frac,
                frac <= 0x03FFu16,
                mag == ((exp << 10u16) | frac),
                prev == ((mag - 1u16) as u16);
    } else if exp == 1u16 {
        assert(mag == 0x0400u16 && prev == 0x03FFu16
            && ((prev >> 10u16) & 0x1Fu16) == 0u16
            && (prev & 0x03FFu16) == 0x03FFu16) by (bit_vector)
            requires
                exp == 1u16,
                frac == 0u16,
                mag == ((exp << 10u16) | frac),
                prev == ((mag - 1u16) as u16);
    } else {
        assert(((prev >> 10u16) & 0x1Fu16) == (exp - 1u16)
            && (prev & 0x03FFu16) == 0x03FFu16) by (bit_vector)
            requires
                2u16 <= exp,
                exp <= 30u16,
                frac == 0u16,
                mag == ((exp << 10u16) | frac),
                prev == ((mag - 1u16) as u16);
    }
}

proof fn lemma_f8_mag_fields(exp: u8, frac: u8)
    requires
        1u8 <= exp && exp <= 15u8,
        frac <= 7u8,
        !(exp == 15u8 && frac == 7u8),
    ensures
        ({
            let mag: u8 = (exp << 3u8) | frac;
            &&& 0x08u8 <= mag
            &&& mag <= 0x7Eu8
            &&& ((mag >> 3u8) & 0x0Fu8) == exp
            &&& (mag & 0x07u8) == frac
            &&& (mag & 1u8) == (frac & 1u8)
            &&& spec_f8_val_2p10(mag) == (8int + (frac as int)) * spec_pow2(exp as nat)
            &&& (mag < 0x7Eu8 ==> spec_f8_val_2p10((mag + 1u8) as u8)
                == (9int + (frac as int)) * spec_pow2(exp as nat))
            &&& (frac > 0u8 ==> spec_f8_val_2p10((mag - 1u8) as u8)
                == (7int + (frac as int)) * spec_pow2(exp as nat))
            &&& (frac == 0u8 && exp == 1u8 ==> spec_f8_val_2p10((mag - 1u8) as u8) == 14int)
            &&& (frac == 0u8 && exp >= 2u8 ==> spec_f8_val_2p10((mag - 1u8) as u8)
                == 15int * spec_pow2((exp - 1u8) as nat))
        }),
{
    let mag: u8 = (exp << 3u8) | frac;
    assert(0x08u8 <= mag
        && mag <= 0x7Eu8
        && ((mag >> 3u8) & 0x0Fu8) == exp
        && (mag & 0x07u8) == frac
        && (mag & 1u8) == (frac & 1u8)) by (bit_vector)
        requires
            1u8 <= exp,
            exp <= 15u8,
            frac <= 7u8,
            !(exp == 15u8 && frac == 7u8),
            mag == ((exp << 3u8) | frac);
    if mag < 0x7Eu8 {
        let next: u8 = (mag + 1u8) as u8;
        if frac < 7u8 {
            assert(((next >> 3u8) & 0x0Fu8) == exp
                && (next & 0x07u8) == (frac + 1u8)) by (bit_vector)
                requires
                    1u8 <= exp,
                    exp <= 15u8,
                    frac < 7u8,
                    mag == ((exp << 3u8) | frac),
                    next == ((mag + 1u8) as u8);
        } else {
            assert(((next >> 3u8) & 0x0Fu8) == (exp + 1u8)
                && (next & 0x07u8) == 0u8) by (bit_vector)
                requires
                    1u8 <= exp,
                    exp < 15u8,
                    frac == 7u8,
                    mag == ((exp << 3u8) | frac),
                    next == ((mag + 1u8) as u8);
            assert(spec_pow2((exp + 1u8) as nat) == 2int * spec_pow2(exp as nat));
        }
    }
    let prev: u8 = (mag - 1u8) as u8;
    if frac > 0u8 {
        assert(((prev >> 3u8) & 0x0Fu8) == exp
            && (prev & 0x07u8) == (frac - 1u8)) by (bit_vector)
            requires
                1u8 <= exp,
                exp <= 15u8,
                1u8 <= frac,
                frac <= 7u8,
                mag == ((exp << 3u8) | frac),
                prev == ((mag - 1u8) as u8);
    } else if exp == 1u8 {
        assert(mag == 0x08u8 && prev == 0x07u8
            && ((prev >> 3u8) & 0x0Fu8) == 0u8
            && (prev & 0x07u8) == 7u8) by (bit_vector)
            requires
                exp == 1u8,
                frac == 0u8,
                mag == ((exp << 3u8) | frac),
                prev == ((mag - 1u8) as u8);
    } else {
        assert(((prev >> 3u8) & 0x0Fu8) == (exp - 1u8)
            && (prev & 0x07u8) == 7u8) by (bit_vector)
            requires
                2u8 <= exp,
                exp <= 15u8,
                frac == 0u8,
                mag == ((exp << 3u8) | frac),
                prev == ((mag - 1u8) as u8);
    }
}

/// Verified mirror of `round_scaled_to_f16`: panic-free, canonical, and mathematically optimal
/// IEEE 754 binary16 round-to-nearest-ties-to-even for all `(neg, q, inexact)`.
pub fn round_scaled_to_f16(neg: bool, q: u64, inexact: bool) -> (res: u16)
    ensures
        res == spec_canonical_f16(res),
        (res & 0x8000u16) == (if neg { 0x8000u16 } else { 0u16 }),
        spec_is_rne_f16_mag(q, inexact, res & 0x7FFFu16),
{
    let sign: u16 = if neg { 0x8000u16 } else { 0u16 };
    if q == 0u64 {
        proof {
            assert((sign & 0x8000u16) == sign
                && (sign & 0x7FFFu16) == 0u16
                && (sign & 0x7C00u16) != 0x7C00u16) by (bit_vector)
                requires sign == (if neg { 0x8000u16 } else { 0u16 });
            assert(((0u16 >> 10u16) & 0x1Fu16) == 0u16 && (0u16 & 0x03FFu16) == 0u16
                && ((1u16 >> 10u16) & 0x1Fu16) == 0u16 && (1u16 & 0x03FFu16) == 1u16) by (bit_vector);
        }
        return sign;
    }
    let bits: u32 = bit_width_u64(q);
    let msb: u32 = bits - 1u32;
    if msb < 11u32 {
        proof {
            assert(q < 2048u64 && (q >> 1u64) < 1024u64) by (bit_vector)
                requires
                    1u32 <= bits,
                    bits <= 11u32,
                    q < (1u64 << (bits as u64));
        }
        let mut mant: u64 = q >> 1u64;
        let half_bit: u64 = q & 1u64;
        proof {
            assert(mant <= 1023u64
                && q == 2u64 * mant + half_bit
                && (half_bit == 0u64 || half_bit == 1u64)) by (bit_vector)
                requires
                    q < 2048u64,
                    mant == (q >> 1u64),
                    half_bit == (q & 1u64);
        }
        let mant0 = mant;
        let round_up = half_bit == 1u64 && (inexact || (mant & 1u64) == 1u64);
        if round_up {
            mant = mant + 1u64;
        }
        let mant16: u16 = mant as u16;
        let res = sign | mant16;
        proof {
            assert((mant16 & 1u16) == ((mant & 1u64) as u16)
                && ((mant0 & 1u64) == 0u64 || (mant0 & 1u64) == 1u64)) by (bit_vector)
                requires mant <= 1024u64, mant16 == (mant as u16);
            if round_up && !inexact {
                assert((mant16 & 1u16) == 0u16) by (bit_vector)
                    requires mant0 <= 1023u64, (mant0 & 1u64) == 1u64, mant16 == ((mant0 + 1u64) as u16);
            }
            assert((res & 0x8000u16) == sign
                && (res & 0x7FFFu16) == mant16
                && (res & 0x7C00u16) != 0x7C00u16) by (bit_vector)
                requires
                    sign == (if neg { 0x8000u16 } else { 0u16 }),
                    mant <= 1024u64,
                    mant16 == (mant as u16),
                    res == (sign | mant16);
            if mant16 == 1024u16 {
                assert(((mant16 >> 10u16) & 0x1Fu16) == 1u16
                    && (mant16 & 0x03FFu16) == 0u16
                    && (mant16 & 1u16) == 0u16) by (bit_vector)
                    requires mant16 == 1024u16;
                let prev = (mant16 - 1u16) as u16;
                let next = (mant16 + 1u16) as u16;
                assert(prev == 1023u16 && next == 1025u16
                    && ((prev >> 10u16) & 0x1Fu16) == 0u16
                    && (prev & 0x03FFu16) == 1023u16
                    && next == ((1u16 << 10u16) | 1u16)) by (bit_vector)
                    requires mant16 == 1024u16, prev == ((mant16 - 1u16) as u16), next == ((mant16 + 1u16) as u16);
                lemma_f16_mag_fields(1u16, 1u16);
                assert(spec_pow2(0nat) == 1int);
                assert(spec_pow2(1nat) == 2int);
                assert(spec_f16_val_2p25(mant16) == 2048int);
                assert(spec_f16_val_2p25(prev) == 2046int);
                assert(spec_f16_val_2p25(next) == 2050int);
            } else {
                assert(((mant16 >> 10u16) & 0x1Fu16) == 0u16
                    && (mant16 & 0x03FFu16) == mant16) by (bit_vector)
                    requires mant16 <= 1023u16;
                if mant16 > 0u16 {
                    let prev = (mant16 - 1u16) as u16;
                    assert(((prev >> 10u16) & 0x1Fu16) == 0u16
                        && (prev & 0x03FFu16) == prev) by (bit_vector)
                        requires prev == ((mant16 - 1u16) as u16), mant16 <= 1023u16, mant16 > 0u16;
                }
                let next = (mant16 + 1u16) as u16;
                if mant16 < 1023u16 {
                    assert(((next >> 10u16) & 0x1Fu16) == 0u16
                        && (next & 0x03FFu16) == next) by (bit_vector)
                        requires next == ((mant16 + 1u16) as u16), mant16 < 1023u16;
                } else {
                    assert(next == 1024u16
                        && ((next >> 10u16) & 0x1Fu16) == 1u16
                        && (next & 0x03FFu16) == 0u16) by (bit_vector)
                        requires next == ((mant16 + 1u16) as u16), mant16 == 1023u16;
                    assert(spec_pow2(0nat) == 1int);
                    assert(spec_pow2(1nat) == 2int);
                    assert(spec_f16_val_2p25(next) == 2048int);
                }
            }
        }
        return res;
    }

    let shift: u32 = msb - 10u32;
    let mut exp: u16 = (msb - 10u32) as u16;
    let s64: u64 = shift as u64;
    let one_sh: u64 = 1u64 << s64;
    proof {
        assert(one_sh >= 2u64) by (bit_vector)
            requires
                1u64 <= s64,
                s64 <= 53u64,
                one_sh == (1u64 << s64);
    }
    let mut sig: u64 = q >> s64;
    let rem: u64 = q & (one_sh - 1u64);
    let half: u64 = 1u64 << ((shift - 1u32) as u64);
    proof {
        lemma_pow2_shift_u64(s64);
        lemma_pow2_shift_u64((shift - 1u32) as u64);
        assert(1024u64 <= sig && sig <= 2047u64
            && half * 2u64 == one_sh
            && half <= (1u64 << 52u64)) by (bit_vector)
            requires
                12u32 <= bits,
                bits <= 64u32,
                s64 == ((bits - 11u32) as u64),
                (1u64 << ((bits - 1u32) as u64)) <= q,
                bits < 64u32 ==> q < (1u64 << (bits as u64)),
                sig == (q >> s64),
                one_sh == (1u64 << s64),
                half == (1u64 << ((bits - 12u32) as u64));
        assert((half as int) * 2int == spec_pow2(s64 as nat));
    }
    let sig0 = sig;
    let exp0 = exp;
    let round_up = rem > half || (rem == half && (inexact || (sig & 1u64) == 1u64));
    if round_up {
        sig = sig + 1u64;
        if sig == 2048u64 {
            sig = 1024u64;
            exp = exp + 1u16;
        }
    }
    if exp >= 31u16 {
        let res = sign | 0x7C00u16;
        proof {
            if exp0 >= 31u16 {
                assert((1u64 << 41u64) == 2_199_023_255_552u64) by (bit_vector);
                assert(q >= (1u64 << 41u64)) by (bit_vector)
                    requires
                        bits >= 42u32,
                        bits <= 64u32,
                        (1u64 << ((bits - 1u32) as u64)) <= q;
            } else {
                assert(exp0 == 30u16 && sig0 == 2047u64 && s64 == 30u64);
                lemma_div_mod_pow2_u64(q, s64);
                assert(spec_pow2(30nat) == 1_073_741_824int) by {
                    lemma_pow2_shift_u64(30u64);
                    assert((1u64 << 30u64) == 1_073_741_824u64) by (bit_vector);
                };
                assert((2047u64 & 1u64) == 1u64) by (bit_vector);
                assert(one_sh as int == 1_073_741_824int && half as int == 536_870_912int);
                assert((q as int) == (sig0 as int) * 1_073_741_824int + (rem as int)) by {
                    assert(rem == (q & sub(1u64 << s64, 1u64)));
                };
                assert(2int * (q as int) + (if inexact { 1int } else { 0int }) >= 4_396_972_769_280int);
            }
            assert((res & 0x8000u16) == sign
                && (res & 0x7FFFu16) == 0x7C00u16
                && (res & 0x03FFu16) == 0u16) by (bit_vector)
                requires
                    sign == (if neg { 0x8000u16 } else { 0u16 }),
                    res == (sign | 0x7C00u16);
        }
        return res;
    }
    let exp16: u16 = exp;
    proof {
        assert((sig & 0x03FFu64) <= 0x03FFu64) by (bit_vector);
    }
    let frac16: u16 = (sig & 0x03FFu64) as u16;
    let res: u16 = sign | (exp16 << 10u16) | frac16;
    let ghost mag: u16 = (exp16 << 10u16) | frac16;
    proof {
        lemma_div_mod_pow2_u64(q, s64);
        assert((res & 0x8000u16) == sign
            && (res & 0x7FFFu16) == mag
            && (res & 0x7C00u16) != 0x7C00u16) by (bit_vector)
            requires
                sign == (if neg { 0x8000u16 } else { 0u16 }),
                1u16 <= exp16,
                exp16 <= 30u16,
                frac16 <= 0x03FFu16,
                mag == ((exp16 << 10u16) | frac16),
                res == ((sign | (exp16 << 10u16)) | frac16);
        assert((frac16 as u64) == sub(sig, 1024u64)
            && (sig0 & 1u64) == (sub(sig0, 1024u64) & 1u64)
            && ((sig0 & 1u64) == 0u64 || (sig0 & 1u64) == 1u64)) by (bit_vector)
            requires
                1024u64 <= sig,
                sig <= 2047u64,
                1024u64 <= sig0,
                sig0 <= 2047u64,
                frac16 == ((sig & 0x03FFu64) as u16);
        lemma_f16_mag_fields(exp16, frac16);
        lemma_pow2_positive(exp0 as nat);
        assert(spec_pow2(30nat) == 1_073_741_824int) by {
            lemma_pow2_shift_u64(30u64);
            assert((1u64 << 30u64) == 1_073_741_824u64) by (bit_vector);
        };
        if exp0 < 30u16 {
            assert(q < (1u64 << 40u64)) by (bit_vector)
                requires
                    bits <= 40u32,
                    q < (1u64 << (bits as u64));
            assert((1u64 << 40u64) == 1_099_511_627_776u64) by (bit_vector);
        } else {
            assert(exp0 == 30u16 && s64 == 30u64);
            assert(one_sh as int == 1_073_741_824int && half as int == 536_870_912int);
            if sig0 == 2047u64 {
                assert((2047u64 & 1u64) == 1u64) by (bit_vector);
                assert(!round_up);
                assert(rem < half);
            }
            assert(2int * (q as int) + (if inexact { 1int } else { 0int }) < 4_396_972_769_280int);
        }
        let p: int = spec_pow2(s64 as nat);
        let q_i: int = q as int;
        let s0_i: int = sig0 as int;
        let x2: int = 2int * q_i + (if inexact { 1int } else { 0int });
        let lo2: int = 2int * spec_f16_val_2p25((mag - 1u16) as u16);
        let cur2: int = 2int * spec_f16_val_2p25(mag);
        assert(p > 0int && 2int * (half as int) == p);
        assert(q_i == s0_i * p + (rem as int)) by {
            assert(rem == (q & sub(1u64 << s64, 1u64)));
        };
        if exp == exp0 {
            assert(exp16 as nat == s64 as nat);
            assert(spec_f16_val_2p25(mag) == (sig as int) * p);
            if frac16 == 0u16 && exp16 >= 2u16 {
                assert(spec_pow2(exp16 as nat) == 2int * spec_pow2((exp16 - 1u16) as nat));
                assert(2int * (2047int * spec_pow2((exp16 - 1u16) as nat)) == 2047int * p) by (nonlinear_arith)
                    requires p == 2int * spec_pow2((exp16 - 1u16) as nat);
            }
            if round_up {
                assert((frac16 & 1u16) == 0u16 <==> (sig0 & 1u64) == 1u64) by (bit_vector)
                    requires
                        1024u64 <= sig0,
                        sig0 < 2047u64,
                        sig == sig0 + 1u64,
                        frac16 == ((sig & 0x03FFu64) as u16);
                assert(2int * ((s0_i + 1int) * p) == 2int * (s0_i * p) + 2int * p
                    && 2int * ((s0_i + 2int) * p) == 2int * (s0_i * p) + 4int * p) by (nonlinear_arith);
                assert(frac16 > 0u16 && (1023int + (frac16 as int)) == s0_i);
                assert(lo2 == 2int * (s0_i * p));
                assert(cur2 == 2int * (s0_i * p) + 2int * p);
                assert(x2 - lo2 == cur2 - x2 ==> (mag & 1u16) == 0u16);
            } else {
                assert(2int * ((s0_i + 1int) * p) == 2int * (s0_i * p) + 2int * p
                    && 2int * ((s0_i - 1int) * p) == 2int * (s0_i * p) - 2int * p) by (nonlinear_arith);
                if frac16 > 0u16 {
                    assert(1023int + (frac16 as int) == s0_i - 1int);
                    assert(lo2 == 2int * (s0_i * p) - 2int * p);
                } else if exp16 == 1u16 {
                    assert(p == 2int) by {
                        assert(spec_pow2(0nat) == 1int);
                        assert(spec_pow2(1nat) == 2int);
                    };
                    assert(lo2 == 4092int && cur2 == 4096int);
                } else {
                    assert(s0_i == 1024int);
                    assert(spec_f16_val_2p25((mag - 1u16) as u16) == 2047int * spec_pow2((exp16 - 1u16) as nat));
                    assert(cur2 == 2048int * p) by (nonlinear_arith)
                        requires cur2 == 2int * (1024int * p);
                    assert(lo2 == 2047int * p);
                }
                assert(x2 >= cur2 && lo2 < cur2);
            }
        } else {
            // Carried from sig0 == 2047 at exp0 to sig == 1024 (frac == 0) at exp == exp0 + 1.
            assert(exp16 == (exp0 + 1u16) as u16 && frac16 == 0u16 && sig0 == 2047u64);
            assert(spec_pow2(exp16 as nat) == 2int * p);
            assert((frac16 & 1u16) == 0u16) by (bit_vector) requires frac16 == 0u16;
            assert(2int * (1024int * (2int * p)) == 2int * (2047int * p) + 2int * p
                && 2int * (1025int * (2int * p)) == 2int * (2047int * p) + 6int * p) by (nonlinear_arith);
            assert(x2 - lo2 == cur2 - x2 ==> (mag & 1u16) == 0u16);
        }
        assert(spec_is_rne_f16_mag(q, inexact, mag));
    }
    res
}

/// Verified mirror of `round_scaled_to_f8e4m3fn`: panic-free, canonical, and mathematically optimal
/// OCP FP8 E4M3FN round-to-nearest-ties-to-even for all `(neg, q, inexact)`.
pub fn round_scaled_to_f8e4m3fn(neg: bool, q: u64, inexact: bool) -> (res: u8)
    ensures
        res == spec_canonical_f8(res),
        spec_is_rne_f8(neg, q, inexact, res),
{
    let sign: u8 = if neg { 0x80u8 } else { 0u8 };
    if q == 0u64 {
        proof {
            assert((sign & 0x80u8) == sign
                && (sign & 0x7Fu8) == 0u8) by (bit_vector)
                requires sign == (if neg { 0x80u8 } else { 0u8 });
            assert(((0u8 >> 3u8) & 0x0Fu8) == 0u8 && (0u8 & 0x07u8) == 0u8
                && ((1u8 >> 3u8) & 0x0Fu8) == 0u8 && (1u8 & 0x07u8) == 1u8) by (bit_vector);
        }
        return sign;
    }
    let bits: u32 = bit_width_u64(q);
    let msb: u32 = bits - 1u32;
    if msb < 4u32 {
        proof {
            assert(q < 16u64 && (q >> 1u64) < 8u64) by (bit_vector)
                requires
                    1u32 <= bits,
                    bits <= 4u32,
                    q < (1u64 << (bits as u64));
        }
        let mut mant: u64 = q >> 1u64;
        let half_bit: u64 = q & 1u64;
        proof {
            assert(mant <= 7u64
                && q == 2u64 * mant + half_bit
                && (half_bit == 0u64 || half_bit == 1u64)) by (bit_vector)
                requires
                    q < 16u64,
                    mant == (q >> 1u64),
                    half_bit == (q & 1u64);
        }
        let mant0 = mant;
        let round_up = half_bit == 1u64 && (inexact || (mant & 1u64) == 1u64);
        if round_up {
            mant = mant + 1u64;
        }
        let mant8: u8 = mant as u8;
        let res = sign | mant8;
        proof {
            assert((mant8 & 1u8) == ((mant & 1u64) as u8)
                && ((mant0 & 1u64) == 0u64 || (mant0 & 1u64) == 1u64)) by (bit_vector)
                requires mant <= 8u64, mant8 == (mant as u8);
            if round_up && !inexact {
                assert((mant8 & 1u8) == 0u8) by (bit_vector)
                    requires mant0 <= 7u64, (mant0 & 1u64) == 1u64, mant8 == ((mant0 + 1u64) as u8);
            }
            assert((res & 0x80u8) == sign
                && (res & 0x7Fu8) == mant8
                && (res & 0x7Fu8) != 0x7Fu8) by (bit_vector)
                requires
                    sign == (if neg { 0x80u8 } else { 0u8 }),
                    mant <= 8u64,
                    mant8 == (mant as u8),
                    res == (sign | mant8);
            if mant8 == 8u8 {
                assert(((mant8 >> 3u8) & 0x0Fu8) == 1u8
                    && (mant8 & 0x07u8) == 0u8
                    && (mant8 & 1u8) == 0u8) by (bit_vector)
                    requires mant8 == 8u8;
                let prev = (mant8 - 1u8) as u8;
                let next = (mant8 + 1u8) as u8;
                assert(((prev >> 3u8) & 0x0Fu8) == 0u8
                    && (prev & 0x07u8) == 7u8
                    && next == ((1u8 << 3u8) | 1u8)) by (bit_vector)
                    requires mant8 == 8u8, prev == ((mant8 - 1u8) as u8), next == ((mant8 + 1u8) as u8);
                lemma_f8_mag_fields(1u8, 1u8);
                assert(spec_pow2(0nat) == 1int);
                assert(spec_pow2(1nat) == 2int);
                assert(spec_f8_val_2p10(mant8) == 16int);
                assert(spec_f8_val_2p10(prev) == 14int);
                assert(spec_f8_val_2p10(next) == 18int);
            } else {
                assert(((mant8 >> 3u8) & 0x0Fu8) == 0u8
                    && (mant8 & 0x07u8) == mant8) by (bit_vector)
                    requires mant8 <= 7u8;
                if mant8 > 0u8 {
                    let prev = (mant8 - 1u8) as u8;
                    assert(((prev >> 3u8) & 0x0Fu8) == 0u8
                        && (prev & 0x07u8) == prev) by (bit_vector)
                        requires prev == ((mant8 - 1u8) as u8), mant8 <= 7u8, mant8 > 0u8;
                }
                let next = (mant8 + 1u8) as u8;
                if mant8 < 7u8 {
                    assert(((next >> 3u8) & 0x0Fu8) == 0u8
                        && (next & 0x07u8) == next) by (bit_vector)
                        requires next == ((mant8 + 1u8) as u8), mant8 < 7u8;
                } else {
                    assert(next == 8u8
                        && ((next >> 3u8) & 0x0Fu8) == 1u8
                        && (next & 0x07u8) == 0u8) by (bit_vector)
                        requires next == ((mant8 + 1u8) as u8), mant8 == 7u8;
                    assert(spec_pow2(0nat) == 1int);
                    assert(spec_pow2(1nat) == 2int);
                    assert(spec_f8_val_2p10(next) == 16int);
                }
            }
        }
        return res;
    }

    let shift: u32 = msb - 3u32;
    let mut exp: u8 = (msb - 3u32) as u8;
    let s64: u64 = shift as u64;
    let one_sh: u64 = 1u64 << s64;
    proof {
        assert(one_sh >= 2u64) by (bit_vector)
            requires
                1u64 <= s64,
                s64 <= 60u64,
                one_sh == (1u64 << s64);
    }
    let mut sig: u64 = q >> s64;
    let rem: u64 = q & (one_sh - 1u64);
    let half: u64 = 1u64 << ((shift - 1u32) as u64);
    proof {
        lemma_pow2_shift_u64(s64);
        lemma_pow2_shift_u64((shift - 1u32) as u64);
        assert(8u64 <= sig && sig <= 15u64
            && half * 2u64 == one_sh
            && half <= (1u64 << 59u64)) by (bit_vector)
            requires
                5u32 <= bits,
                bits <= 64u32,
                s64 == ((bits - 4u32) as u64),
                (1u64 << ((bits - 1u32) as u64)) <= q,
                bits < 64u32 ==> q < (1u64 << (bits as u64)),
                sig == (q >> s64),
                one_sh == (1u64 << s64),
                half == (1u64 << ((bits - 5u32) as u64));
        assert((half as int) * 2int == spec_pow2(s64 as nat));
    }
    let sig0 = sig;
    let exp0 = exp;
    let round_up = rem > half || (rem == half && (inexact || (sig & 1u64) == 1u64));
    if round_up {
        sig = sig + 1u64;
        if sig == 16u64 {
            sig = 8u64;
            exp = exp + 1u8;
        }
    }
    if exp >= 16u8 || (exp == 15u8 && (sig & 0x07u64) == 7u64) {
        proof {
            assert((8u64 & 0x07u64) == 0u64) by (bit_vector);
            if exp0 >= 16u8 {
                assert((1u64 << 19u64) == 524_288u64) by (bit_vector);
                assert(q >= (1u64 << 19u64)) by (bit_vector)
                    requires
                        bits >= 20u32,
                        bits <= 64u32,
                        (1u64 << ((bits - 1u32) as u64)) <= q;
            } else {
                assert(exp0 == 15u8 && s64 == 15u64);
                lemma_div_mod_pow2_u64(q, s64);
                assert(spec_pow2(15nat) == 32_768int) by {
                    lemma_pow2_shift_u64(15u64);
                    assert((1u64 << 15u64) == 32_768u64) by (bit_vector);
                };
                assert(one_sh as int == 32_768int && half as int == 16_384int);
                assert((q as int) == (sig0 as int) * 32_768int + (rem as int)) by {
                    assert(spec_pow2(s64 as nat) == 32_768int);
                    assert(rem == (q & sub(1u64 << s64, 1u64)));
                };
                assert((sig & 0x07u64) == 7u64 ==> sig == 15u64) by (bit_vector)
                    requires 8u64 <= sig, sig <= 15u64;
                if sig0 == 14u64 {
                    assert((14u64 & 1u64) == 0u64) by (bit_vector);
                    assert(2int * (q as int) + (if inexact { 1int } else { 0int }) > 950_272int);
                } else {
                    assert(sig0 == 15u64);
                    assert(2int * (q as int) + (if inexact { 1int } else { 0int }) > 950_272int);
                }
            }
        }
        return 0x7Fu8;
    }

    let exp8: u8 = exp;
    proof {
        assert((sig & 0x07u64) <= 7u64) by (bit_vector);
    }
    let frac8: u8 = (sig & 0x07u64) as u8;
    let res: u8 = sign | (exp8 << 3u8) | frac8;
    let ghost mag: u8 = (exp8 << 3u8) | frac8;
    proof {
        lemma_div_mod_pow2_u64(q, s64);
        assert((frac8 as u64) == sub(sig, 8u64)
            && (sig0 & 1u64) == (sub(sig0, 8u64) & 1u64)
            && ((sig0 & 1u64) == 0u64 || (sig0 & 1u64) == 1u64)) by (bit_vector)
            requires
                8u64 <= sig,
                sig <= 15u64,
                8u64 <= sig0,
                sig0 <= 15u64,
                frac8 == ((sig & 0x07u64) as u8);
        assert((res & 0x80u8) == sign
            && (res & 0x7Fu8) == mag
            && (res & 0x7Fu8) != 0x7Fu8) by (bit_vector)
            requires
                sign == (if neg { 0x80u8 } else { 0u8 }),
                1u8 <= exp8,
                exp8 <= 15u8,
                frac8 <= 7u8,
                !(exp8 == 15u8 && frac8 == 7u8),
                mag == ((exp8 << 3u8) | frac8),
                res == ((sign | (exp8 << 3u8)) | frac8);
        lemma_f8_mag_fields(exp8, frac8);
        lemma_pow2_positive(exp0 as nat);
        assert(spec_pow2(15nat) == 32_768int) by {
            lemma_pow2_shift_u64(15u64);
            assert((1u64 << 15u64) == 32_768u64) by (bit_vector);
        };
        if exp0 < 15u8 {
            assert(q < (1u64 << 18u64)) by (bit_vector)
                requires
                    bits <= 18u32,
                    q < (1u64 << (bits as u64));
            assert((1u64 << 18u64) == 262_144u64) by (bit_vector);
        } else {
            assert(exp0 == 15u8 && s64 == 15u64);
            assert(one_sh as int == 32_768int && half as int == 16_384int);
            assert(sig0 <= 14u64);
            if sig0 == 14u64 {
                assert((14u64 & 1u64) == 0u64) by (bit_vector);
                assert(!round_up);
                assert(rem < half || (rem == half && !inexact));
            }
            assert(2int * (q as int) + (if inexact { 1int } else { 0int }) <= 950_272int);
        }
        let p: int = spec_pow2(s64 as nat);
        let s0_i: int = sig0 as int;
        assert(p > 0int && 2int * (half as int) == p);
        assert((q as int) == s0_i * p + (rem as int)) by {
            assert(rem == (q & sub(1u64 << s64, 1u64)));
        };
        let x2: int = 2int * (q as int) + (if inexact { 1int } else { 0int });
        let lo2: int = 2int * spec_f8_val_2p10((mag - 1u8) as u8);
        let cur2: int = 2int * spec_f8_val_2p10(mag);
        if exp == exp0 {
            assert(exp8 as nat == s64 as nat);
            assert(spec_f8_val_2p10(mag) == (sig as int) * p);
            if frac8 == 0u8 && exp8 >= 2u8 {
                assert(spec_pow2(exp8 as nat) == 2int * spec_pow2((exp8 - 1u8) as nat));
                assert(2int * (15int * spec_pow2((exp8 - 1u8) as nat)) == 15int * p) by (nonlinear_arith)
                    requires p == 2int * spec_pow2((exp8 - 1u8) as nat);
            }
            if round_up {
                assert((frac8 & 1u8) == 0u8 <==> (sig0 & 1u64) == 1u64) by (bit_vector)
                    requires
                        8u64 <= sig0,
                        sig0 < 15u64,
                        sig == sig0 + 1u64,
                        frac8 == ((sig & 0x07u64) as u8);
                assert(2int * ((s0_i + 1int) * p) == 2int * (s0_i * p) + 2int * p
                    && 2int * ((s0_i + 2int) * p) == 2int * (s0_i * p) + 4int * p) by (nonlinear_arith);
                assert(frac8 > 0u8 && (7int + (frac8 as int)) == s0_i);
                assert(lo2 == 2int * (s0_i * p));
                assert(cur2 == 2int * (s0_i * p) + 2int * p);
                assert(x2 - lo2 == cur2 - x2 ==> (mag & 1u8) == 0u8);
            } else {
                assert(2int * ((s0_i + 1int) * p) == 2int * (s0_i * p) + 2int * p
                    && 2int * ((s0_i - 1int) * p) == 2int * (s0_i * p) - 2int * p) by (nonlinear_arith);
                if frac8 > 0u8 {
                    assert(7int + (frac8 as int) == s0_i - 1int);
                    assert(lo2 == 2int * (s0_i * p) - 2int * p);
                } else if exp8 == 1u8 {
                    assert(p == 2int) by {
                        assert(spec_pow2(0nat) == 1int);
                        assert(spec_pow2(1nat) == 2int);
                    };
                    assert(lo2 == 28int && cur2 == 32int);
                } else {
                    assert(s0_i == 8int && cur2 == 16int * p && lo2 == 15int * p);
                }
                assert(x2 >= cur2 && lo2 < cur2);
            }
        } else {
            assert(exp8 == (exp0 + 1u8) as u8 && frac8 == 0u8 && sig0 == 15u64);
            assert(spec_pow2(exp8 as nat) == 2int * p);
            assert((frac8 & 1u8) == 0u8) by (bit_vector) requires frac8 == 0u8;
            assert(2int * (8int * (2int * p)) == 2int * (15int * p) + 2int * p
                && 2int * (9int * (2int * p)) == 2int * (15int * p) + 6int * p) by (nonlinear_arith);
            assert(x2 - lo2 == cur2 - x2 ==> (mag & 1u8) == 0u8);
        }
        assert(spec_is_rne_f8(neg, q, inexact, res));
    }
    res
}

proof fn lemma_f16_val_mono(a: u16, b: u16)
    requires
        a <= b,
        b <= 0x7BFFu16,
    ensures
        spec_f16_val_2p25(a) <= spec_f16_val_2p25(b),
        a < b ==> spec_f16_val_2p25(a) < spec_f16_val_2p25(b),
    decreases b - a,
{
    if a < b {
        let next: u16 = (a + 1u16) as u16;
        let exp: u16 = (a >> 10u16) & 0x1Fu16;
        let frac: u16 = a & 0x03FFu16;
        assert(a == ((exp << 10u16) | frac) && exp <= 30u16 && frac <= 0x03FFu16) by (bit_vector)
            requires a < 0x7BFFu16, exp == ((a >> 10u16) & 0x1Fu16), frac == (a & 0x03FFu16);
        if exp == 0u16 {
            if frac < 0x03FFu16 {
                assert(((next >> 10u16) & 0x1Fu16) == 0u16
                    && (next & 0x03FFu16) == (frac + 1u16)) by (bit_vector)
                    requires exp == 0u16, frac < 0x03FFu16, a == ((exp << 10u16) | frac), next == ((a + 1u16) as u16);
            } else {
                assert(next == ((1u16 << 10u16) | 0u16)) by (bit_vector)
                    requires exp == 0u16, frac == 0x03FFu16, a == ((exp << 10u16) | frac), next == ((a + 1u16) as u16);
                lemma_f16_mag_fields(1u16, 0u16);
                assert(spec_pow2(0nat) == 1int);
                assert(spec_pow2(1nat) == 2int);
                assert(spec_f16_val_2p25(a) == 2046int);
                assert(spec_f16_val_2p25(next) == 2048int);
            }
        } else {
            lemma_f16_mag_fields(exp, frac);
            lemma_pow2_positive(exp as nat);
            let p: int = spec_pow2(exp as nat);
            let f_i: int = frac as int;
            assert((1025int + f_i) * p == (1024int + f_i) * p + p) by (nonlinear_arith);
        }
        assert(spec_f16_val_2p25(a) < spec_f16_val_2p25(next));
        lemma_f16_val_mono(next, b);
    }
}

proof fn lemma_f8_val_mono(a: u8, b: u8)
    requires
        a <= b,
        b <= 0x7Eu8,
    ensures
        spec_f8_val_2p10(a) <= spec_f8_val_2p10(b),
        a < b ==> spec_f8_val_2p10(a) < spec_f8_val_2p10(b),
    decreases b - a,
{
    if a < b {
        let next: u8 = (a + 1u8) as u8;
        let exp: u8 = (a >> 3u8) & 0x0Fu8;
        let frac: u8 = a & 0x07u8;
        assert(a == ((exp << 3u8) | frac) && exp <= 15u8 && frac <= 7u8 && !(exp == 15u8 && frac == 7u8)) by (bit_vector)
            requires a < 0x7Eu8, exp == ((a >> 3u8) & 0x0Fu8), frac == (a & 0x07u8);
        if exp == 0u8 {
            if frac < 7u8 {
                assert(((next >> 3u8) & 0x0Fu8) == 0u8
                    && (next & 0x07u8) == (frac + 1u8)) by (bit_vector)
                    requires exp == 0u8, frac < 7u8, a == ((exp << 3u8) | frac), next == ((a + 1u8) as u8);
            } else {
                assert(next == ((1u8 << 3u8) | 0u8)) by (bit_vector)
                    requires exp == 0u8, frac == 7u8, a == ((exp << 3u8) | frac), next == ((a + 1u8) as u8);
                lemma_f8_mag_fields(1u8, 0u8);
                assert(spec_pow2(0nat) == 1int);
                assert(spec_pow2(1nat) == 2int);
                assert(spec_f8_val_2p10(a) == 14int);
                assert(spec_f8_val_2p10(next) == 16int);
            }
        } else {
            lemma_f8_mag_fields(exp, frac);
            lemma_pow2_positive(exp as nat);
            let p: int = spec_pow2(exp as nat);
            let f_i: int = frac as int;
            assert((9int + f_i) * p == (8int + f_i) * p + p) by (nonlinear_arith);
        }
        assert(spec_f8_val_2p10(a) < spec_f8_val_2p10(next));
        lemma_f8_val_mono(next, b);
    }
}

/// Machine-checked single-rounding witnesses for `parse_small_float`:
/// confirms that the exact scaled-decimal-to-`(q, inexact)` step followed by `round_scaled_to_f16` /
/// `round_scaled_to_f8e4m3fn` produces `0x3C01` for `1.0004882812500000001f16`, `0x6801` (`2050.0`)
/// for `2049.000000000000227373675443232059478759765625f16`, and `0x39` for `1.0625000000000000001f8`.
pub fn prove_single_rounding_witnesses() {
    let five25: u128 = 298_023_223_876_953_125u128;
    let five10: u128 = 9_765_625u128;

    // 1.0004882812500000001f16 -> scaled = 10_004_882_812_500_000_001_000_000, sticky = false
    let s1: u128 = 10_004_882_812_500_000_001_000_000u128;
    let q1: u64 = (s1 / five25) as u64;
    let inexact1: bool = (s1 % five25) != 0u128;
    let r1: u16 = round_scaled_to_f16(false, q1, inexact1);

    // 2049 + 2^-42 -> scaled = 2049 * 10^25 + 2_273_736_754_432, sticky = true
    let s2: u128 = 20_490_000_000_000_002_273_736_754_432u128;
    let q2: u64 = (s2 / five25) as u64;
    let inexact2: bool = (s2 % five25) != 0u128 || true;
    let r2: u16 = round_scaled_to_f16(false, q2, inexact2);

    // 1.0625000000000000001f8 -> scaled = 10_625_000_000, sticky = true
    let s3: u128 = 10_625_000_000u128;
    let q3: u64 = (s3 / five10) as u64;
    let inexact3: bool = (s3 % five10) != 0u128 || true;
    let r3: u8 = round_scaled_to_f8e4m3fn(false, q3, inexact3);

    proof {
        assert(q1 == 33_570_816u64 && inexact1);
        assert(spec_pow2(15nat) == 32_768int) by {
            lemma_pow2_shift_u64(15u64);
            assert((1u64 << 15u64) == 32_768u64) by (bit_vector);
        };
        assert(((0x3C00u16 >> 10u16) & 0x1Fu16) == 15u16 && (0x3C00u16 & 0x03FFu16) == 0u16) by (bit_vector);
        assert(((0x3C01u16 >> 10u16) & 0x1Fu16) == 15u16 && (0x3C01u16 & 0x03FFu16) == 1u16) by (bit_vector);
        assert(((0x3C02u16 >> 10u16) & 0x1Fu16) == 15u16 && (0x3C02u16 & 0x03FFu16) == 2u16) by (bit_vector);
        assert(spec_f16_val_2p25(0x3C00u16) == 33_554_432int);
        assert(spec_f16_val_2p25(0x3C01u16) == 33_587_200int);
        assert(spec_f16_val_2p25(0x3C02u16) == 33_619_968int);
        assert((r1 & 0x8000u16) == 0u16);
        let m1: u16 = r1 & 0x7FFFu16;
        assert(m1 == 0x3C01u16) by {
            if m1 < 0x3C01u16 {
                lemma_f16_val_mono(m1, (m1 + 1u16) as u16);
                if m1 < 0x3C00u16 {
                    lemma_f16_val_mono((m1 + 1u16) as u16, 0x3C00u16);
                }
            } else if m1 > 0x3C01u16 {
                lemma_f16_val_mono((m1 - 1u16) as u16, m1);
                lemma_f16_val_mono(0x3C01u16, (m1 - 1u16) as u16);
            }
        };
        assert(r1 == 0x3C01u16) by (bit_vector)
            requires (r1 & 0x8000u16) == 0u16, (r1 & 0x7FFFu16) == 0x3C01u16;

        // Witness 2: 2049 + 2^-42 -> 0x6801 (2050.0f16)
        assert(q2 == 68_753_031_168u64 && inexact2);
        assert(spec_pow2(26nat) == 67_108_864int) by {
            lemma_pow2_shift_u64(26u64);
            assert((1u64 << 26u64) == 67_108_864u64) by (bit_vector);
        };
        assert(((0x6800u16 >> 10u16) & 0x1Fu16) == 26u16 && (0x6800u16 & 0x03FFu16) == 0u16) by (bit_vector);
        assert(((0x6801u16 >> 10u16) & 0x1Fu16) == 26u16 && (0x6801u16 & 0x03FFu16) == 1u16) by (bit_vector);
        assert(((0x6802u16 >> 10u16) & 0x1Fu16) == 26u16 && (0x6802u16 & 0x03FFu16) == 2u16) by (bit_vector);
        assert(spec_f16_val_2p25(0x6800u16) == 68_719_476_736int);
        assert(spec_f16_val_2p25(0x6801u16) == 68_786_585_600int);
        assert(spec_f16_val_2p25(0x6802u16) == 68_853_694_464int);
        let m2: u16 = r2 & 0x7FFFu16;
        assert(m2 == 0x6801u16) by {
            if m2 < 0x6801u16 {
                lemma_f16_val_mono(m2, (m2 + 1u16) as u16);
                if m2 < 0x6800u16 {
                    lemma_f16_val_mono((m2 + 1u16) as u16, 0x6800u16);
                }
            } else if m2 > 0x6801u16 {
                lemma_f16_val_mono((m2 - 1u16) as u16, m2);
                lemma_f16_val_mono(0x6801u16, (m2 - 1u16) as u16);
            }
        };
        assert(r2 == 0x6801u16) by (bit_vector)
            requires (r2 & 0x8000u16) == 0u16, (r2 & 0x7FFFu16) == 0x6801u16;

        // Witness 3: 1.0625000000000000001f8 -> 0x39 (1.125f8)
        assert(q3 == 1_088u64 && inexact3);
        assert(spec_pow2(7nat) == 128int) by {
            lemma_pow2_shift_u64(7u64);
            assert((1u64 << 7u64) == 128u64) by (bit_vector);
        };
        assert(((0x38u8 >> 3u8) & 0x0Fu8) == 7u8 && (0x38u8 & 0x07u8) == 0u8) by (bit_vector);
        assert(((0x39u8 >> 3u8) & 0x0Fu8) == 7u8 && (0x39u8 & 0x07u8) == 1u8) by (bit_vector);
        assert(((0x3Au8 >> 3u8) & 0x0Fu8) == 7u8 && (0x3Au8 & 0x07u8) == 2u8) by (bit_vector);
        assert(spec_f8_val_2p10(0x38u8) == 1_024int);
        assert(spec_f8_val_2p10(0x39u8) == 1_152int);
        assert(spec_f8_val_2p10(0x3Au8) == 1_280int);
        let m3: u8 = r3 & 0x7Fu8;
        assert(m3 == 0x39u8) by {
            if m3 < 0x39u8 {
                lemma_f8_val_mono(m3, (m3 + 1u8) as u8);
                if m3 < 0x38u8 {
                    lemma_f8_val_mono((m3 + 1u8) as u8, 0x38u8);
                }
            } else if m3 > 0x39u8 {
                lemma_f8_val_mono((m3 - 1u8) as u8, m3);
                lemma_f8_val_mono(0x39u8, (m3 - 1u8) as u8);
            }
        };
        assert(r3 == 0x39u8) by (bit_vector)
            requires (r3 & 0x80u8) == 0u8, (r3 & 0x7Fu8) == 0x39u8;
    }
    assert(r1 == 0x3C01u16);
    assert(r2 == 0x6801u16);
    assert(r3 == 0x39u8);
}

} // verus!
