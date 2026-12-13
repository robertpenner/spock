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
//! 4. Exact double-rounding witnesses for `parse_literal`: `1.0004882812500000001f16` and
//!    `1.0625000000000000001f8` are strictly above their narrow-format midpoints yet round
//!    to the exact midpoint in `f64`, causing `f64_bits_to_f16` / `f64_bits_to_f8e4m3fn` to
//!    tie-to-even downward to `0x3C00` (`1.0f16`) and `0x38` (`1.0f8`).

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

} // verus!
