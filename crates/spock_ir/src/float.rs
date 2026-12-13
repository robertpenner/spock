//! Sized IEEE 754 (`f16`, `f32`, `f64`) and OCP FP8 E4M3FN (`f8`) floating-point semantics shared
//! by the front end, bytecode VM, Cranelift JIT, traces, and SMT encoder.

use std::cmp::Ordering;
use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Serialize};

use crate::bitvec::{BitVecType, IntWidth, Signedness};

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatType {
    /// OCP FP8 E4M3FN (1 sign, 4 exponent, 3 mantissa, bias 7, finite max ±448, no Inf, NaN = 0x7F).
    F8,
    /// IEEE 754 binary16 (1 sign, 5 exponent, 10 mantissa, bias 15, finite max ±65504).
    F16,
    /// IEEE 754 binary32 (`f32`).
    F32,
    /// IEEE 754 binary64 (`f64`).
    F64,
}

impl FloatType {
    pub const fn bits(self) -> u32 {
        match self {
            Self::F8 => 8,
            Self::F16 => 16,
            Self::F32 => 32,
            Self::F64 => 64,
        }
    }

    pub const fn code(self) -> u64 {
        match self {
            Self::F8 => 0,
            Self::F16 => 1,
            Self::F32 => 2,
            Self::F64 => 3,
        }
    }

    pub const fn from_code(code: u64) -> Option<Self> {
        match code {
            0 => Some(Self::F8),
            1 => Some(Self::F16),
            2 => Some(Self::F32),
            3 => Some(Self::F64),
            _ => None,
        }
    }

    pub const fn canonical_nan_bits(self) -> u64 {
        match self {
            Self::F8 => 0x7F,
            Self::F16 => 0x7E00,
            Self::F32 => 0x7FC0_0000,
            Self::F64 => 0x7FF8_0000_0000_0000,
        }
    }

    pub const fn bitvec_type(self) -> BitVecType {
        let width = match self {
            Self::F8 => IntWidth::W8,
            Self::F16 => IntWidth::W16,
            Self::F32 => IntWidth::W32,
            Self::F64 => IntWidth::W64,
        };
        BitVecType { signedness: Signedness::Unsigned, width }
    }
}

impl fmt::Display for FloatType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::F8 => "f8",
            Self::F16 => "f16",
            Self::F32 => "f32",
            Self::F64 => "f64",
        })
    }
}

impl FromStr for FloatType {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, ()> {
        match s {
            "f8" => Ok(Self::F8),
            "f16" => Ok(Self::F16),
            "f32" => Ok(Self::F32),
            "f64" => Ok(Self::F64),
            _ => Err(()),
        }
    }
}

/// A typed floating-point scalar storing its canonical IEEE/OCP bit pattern in `bits`
/// (zero-extended to `u64`, with all NaNs normalized to `ty.canonical_nan_bits()`).
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FloatVal {
    pub ty: FloatType,
    pub bits: u64,
}

impl FloatVal {
    /// Constructs a `FloatVal` from raw bits, masking to the type's width and canonicalizing NaNs.
    pub fn from_bits(ty: FloatType, raw: u64) -> Self {
        let masked = match ty {
            FloatType::F8 => raw & 0xFF,
            FloatType::F16 => raw & 0xFFFF,
            FloatType::F32 => raw & 0xFFFF_FFFF,
            FloatType::F64 => raw,
        };
        let mut v = Self { ty, bits: masked };
        if v.is_nan() {
            v.bits = ty.canonical_nan_bits();
        }
        v
    }

    /// Converts an `i64` to the target `FloatType` with a single IEEE 754 RNE rounding step,
    /// avoiding `i64 -> f64 -> f32` double rounding.
    pub fn from_i64(ty: FloatType, n: i64) -> Self {
        match ty {
            FloatType::F32 => Self::from_bits(FloatType::F32, (n as f32).to_bits() as u64),
            FloatType::F64 => Self::from_bits(FloatType::F64, (n as f64).to_bits()),
            FloatType::F8 | FloatType::F16 => Self::from_f64(ty, n as f64),
        }
    }

    pub fn from_f64(ty: FloatType, x: f64) -> Self {
        let bits = match ty {
            FloatType::F8 => f64_to_f8e4m3fn(x) as u64,
            FloatType::F16 => f64_to_f16(x) as u64,
            FloatType::F32 => (x as f32).to_bits() as u64,
            FloatType::F64 => x.to_bits(),
        };
        Self::from_bits(ty, bits)
    }

    pub fn to_f64(self) -> f64 {
        match self.ty {
            FloatType::F8 => f8e4m3fn_to_f64(self.bits as u8),
            FloatType::F16 => f16_to_f64(self.bits as u16),
            FloatType::F32 => f32::from_bits(self.bits as u32) as f64,
            FloatType::F64 => f64::from_bits(self.bits),
        }
    }

    pub fn nan(ty: FloatType) -> Self {
        Self { ty, bits: ty.canonical_nan_bits() }
    }

    pub fn inf(ty: FloatType) -> Self {
        match ty {
            // OCP FP8 E4M3FN has no infinity representation: inf maps to NaN.
            FloatType::F8 => Self::nan(FloatType::F8),
            FloatType::F16 => Self { ty, bits: 0x7C00 },
            FloatType::F32 => Self { ty, bits: f32::INFINITY.to_bits() as u64 },
            FloatType::F64 => Self { ty, bits: f64::INFINITY.to_bits() },
        }
    }

    pub fn neg_inf(ty: FloatType) -> Self {
        match ty {
            FloatType::F8 => Self::nan(FloatType::F8),
            FloatType::F16 => Self { ty, bits: 0xFC00 },
            FloatType::F32 => Self { ty, bits: f32::NEG_INFINITY.to_bits() as u64 },
            FloatType::F64 => Self { ty, bits: f64::NEG_INFINITY.to_bits() },
        }
    }

    pub fn is_nan(self) -> bool {
        match self.ty {
            FloatType::F8 => (self.bits & 0x7F) == 0x7F,
            FloatType::F16 => (self.bits & 0x7C00) == 0x7C00 && (self.bits & 0x03FF) != 0,
            FloatType::F32 => f32::from_bits(self.bits as u32).is_nan(),
            FloatType::F64 => f64::from_bits(self.bits).is_nan(),
        }
    }

    pub fn is_infinite(self) -> bool {
        match self.ty {
            FloatType::F8 => false,
            FloatType::F16 => (self.bits & 0x7FFF) == 0x7C00,
            FloatType::F32 => f32::from_bits(self.bits as u32).is_infinite(),
            FloatType::F64 => f64::from_bits(self.bits).is_infinite(),
        }
    }

    pub fn is_finite(self) -> bool {
        !self.is_nan() && !self.is_infinite()
    }

    pub fn negate(self) -> Self {
        if self.is_nan() {
            return self;
        }
        let sign_bit = 1u64 << (self.ty.bits() - 1);
        Self { ty: self.ty, bits: self.bits ^ sign_bit }
    }

    pub fn abs(self) -> Self {
        if self.is_nan() {
            return self;
        }
        let sign_bit = 1u64 << (self.ty.bits() - 1);
        Self { ty: self.ty, bits: self.bits & !sign_bit }
    }

    /// IEEE 754 `totalOrder` comparison (used for canonical `Set`/`Map`/`Store` ordering).
    pub fn total_cmp(self, other: Self) -> Ordering {
        self.ty.cmp(&other.ty).then_with(|| {
            let key = |v: Self| -> i64 {
                let shift = 64 - v.ty.bits();
                let shifted = (v.bits << shift) as i64;
                shifted ^ (((shifted >> 63) as u64) >> 1) as i64
            };
            key(self).cmp(&key(other))
        })
    }

    /// IEEE 754 equality (`-0.0 == +0.0`, `NaN != NaN`).
    pub fn ieee_eq(self, other: Self) -> bool {
        debug_assert_eq!(self.ty, other.ty);
        self.to_f64() == other.to_f64()
    }

    pub fn ieee_lt(self, other: Self) -> bool {
        debug_assert_eq!(self.ty, other.ty);
        self.to_f64() < other.to_f64()
    }

    pub fn ieee_le(self, other: Self) -> bool {
        debug_assert_eq!(self.ty, other.ty);
        self.to_f64() <= other.to_f64()
    }

    pub fn ieee_gt(self, other: Self) -> bool {
        debug_assert_eq!(self.ty, other.ty);
        self.to_f64() > other.to_f64()
    }

    pub fn ieee_ge(self, other: Self) -> bool {
        debug_assert_eq!(self.ty, other.ty);
        self.to_f64() >= other.to_f64()
    }

    pub fn eval_binary(self, op: FloatOp, rhs: Self) -> Self {
        debug_assert_eq!(self.ty, rhs.ty);
        // Deterministic NaN-ignoring min/max with canonical signed-zero tie-breaking
        // (`-0.0 < +0.0`) across all CPU architectures and SMT backends.
        if matches!(op, FloatOp::Min | FloatOp::Max) {
            if self.is_nan() {
                return rhs;
            }
            if rhs.is_nan() {
                return self;
            }
            let a = self.to_f64();
            let b = rhs.to_f64();
            if a == 0.0 && b == 0.0 {
                let neg = if op == FloatOp::Min {
                    a.is_sign_negative() || b.is_sign_negative()
                } else {
                    a.is_sign_negative() && b.is_sign_negative()
                };
                return Self::from_f64(self.ty, if neg { -0.0 } else { 0.0 });
            }
            return match op {
                FloatOp::Min => {
                    if a < b {
                        self
                    } else {
                        rhs
                    }
                }
                FloatOp::Max => {
                    if a > b {
                        self
                    } else {
                        rhs
                    }
                }
                _ => unreachable!(),
            };
        }
        match self.ty {
            FloatType::F32 => {
                let a = f32::from_bits(self.bits as u32);
                let b = f32::from_bits(rhs.bits as u32);
                let r = match op {
                    FloatOp::Add => a + b,
                    FloatOp::Sub => a - b,
                    FloatOp::Mul => a * b,
                    FloatOp::Div => a / b,
                    FloatOp::Rem => a % b,
                    _ => unreachable!(),
                };
                Self::from_bits(FloatType::F32, r.to_bits() as u64)
            }
            FloatType::F64 => {
                let a = f64::from_bits(self.bits);
                let b = f64::from_bits(rhs.bits);
                let r = match op {
                    FloatOp::Add => a + b,
                    FloatOp::Sub => a - b,
                    FloatOp::Mul => a * b,
                    FloatOp::Div => a / b,
                    FloatOp::Rem => a % b,
                    _ => unreachable!(),
                };
                Self::from_bits(FloatType::F64, r.to_bits())
            }
            // For f8 (p=4) and f16 (p=11), evaluating in f64 (p=53 > 2p+2) and rounding once
            // is provably free of double-rounding for +, -, *, /, sqrt.
            FloatType::F8 | FloatType::F16 => {
                let a = self.to_f64();
                let b = rhs.to_f64();
                let r = match op {
                    FloatOp::Add => a + b,
                    FloatOp::Sub => a - b,
                    FloatOp::Mul => a * b,
                    FloatOp::Div => a / b,
                    FloatOp::Rem => a % b,
                    _ => unreachable!(),
                };
                Self::from_f64(self.ty, r)
            }
        }
    }

    pub fn eval_unary(self, op: FloatOp) -> Self {
        match op {
            FloatOp::Neg => self.negate(),
            FloatOp::Abs => self.abs(),
            FloatOp::Floor => Self::from_f64(self.ty, self.to_f64().floor()),
            FloatOp::Ceil => Self::from_f64(self.ty, self.to_f64().ceil()),
            FloatOp::Round => Self::from_f64(self.ty, self.to_f64().round_ties_even()),
            FloatOp::Trunc => Self::from_f64(self.ty, self.to_f64().trunc()),
            FloatOp::Sqrt => match self.ty {
                FloatType::F32 => Self::from_bits(
                    FloatType::F32,
                    f32::from_bits(self.bits as u32).sqrt().to_bits() as u64,
                ),
                FloatType::F64 => {
                    Self::from_bits(FloatType::F64, f64::from_bits(self.bits).sqrt().to_bits())
                }
                FloatType::F8 | FloatType::F16 => Self::from_f64(self.ty, self.to_f64().sqrt()),
            },
            _ => unreachable!(),
        }
    }
}

impl Ord for FloatVal {
    fn cmp(&self, other: &Self) -> Ordering {
        self.total_cmp(*other)
    }
}

impl PartialOrd for FloatVal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for FloatVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_nan() {
            return write!(f, "NaN{}", self.ty);
        }
        let v = self.to_f64();
        if v.is_infinite() {
            return if v.is_sign_negative() {
                write!(f, "-Inf{}", self.ty)
            } else {
                write!(f, "Inf{}", self.ty)
            };
        }
        if v == 0.0 && v.is_sign_negative() {
            return write!(f, "-0.0{}", self.ty);
        }
        let s = match self.ty {
            FloatType::F32 => format!("{}", f32::from_bits(self.bits as u32)),
            _ => format!("{v}"),
        };
        if s.contains('.') || s.contains('e') || s.contains('E') {
            write!(f, "{s}{}", self.ty)
        } else {
            write!(f, "{s}.0{}", self.ty)
        }
    }
}

/// Parses a float literal (optional `f8`/`f16`/`f32`/`f64` suffix, optional `_` separators).
pub fn parse_literal(raw: &str, default_ty: FloatType) -> Result<FloatVal, String> {
    let (num_part, ty) = if let Some(s) = raw.strip_suffix("f64") {
        (s, FloatType::F64)
    } else if let Some(s) = raw.strip_suffix("f32") {
        (s, FloatType::F32)
    } else if let Some(s) = raw.strip_suffix("f16") {
        (s, FloatType::F16)
    } else if let Some(s) = raw.strip_suffix("f8") {
        (s, FloatType::F8)
    } else {
        (raw, default_ty)
    };
    let cleaned: String = num_part.chars().filter(|c| *c != '_').collect();
    match ty {
        FloatType::F32 => {
            let v: f32 = cleaned.parse().map_err(|_| format!("invalid `{ty}` literal `{raw}`"))?;
            Ok(FloatVal::from_bits(FloatType::F32, v.to_bits() as u64))
        }
        _ => {
            let v: f64 = cleaned.parse().map_err(|_| format!("invalid `{ty}` literal `{raw}`"))?;
            Ok(FloatVal::from_f64(ty, v))
        }
    }
}

/// Operations on sized floating-point values [`crate::Type::Float`].
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    Abs,
    Min,
    Max,
    Floor,
    Ceil,
    Round,
    Trunc,
    Sqrt,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    TotalEq,
    IsNan,
    IsInfinite,
    IsFinite,
    ToBits,
    FromBits(FloatType),
    Cast(FloatType),
    FromInt(FloatType),
    ToInt,
    Nan(FloatType),
    Inf(FloatType),
    NegInf(FloatType),
}

// ============================================================================
// Exact IEEE 754 binary16 (f16) and OCP FP8 E4M3FN (f8) conversions (RNE)
// ============================================================================

/// Converts IEEE 754 binary16 (`u16`) to exact `f64`.
pub fn f16_to_f64(bits: u16) -> f64 {
    let sign = ((bits >> 15) as u64) << 63;
    let exp = ((bits >> 10) & 0x1F) as u32;
    let frac = (bits & 0x03FF) as u64;
    if exp == 0 {
        if frac == 0 {
            f64::from_bits(sign)
        } else {
            // Subnormal: (-1)^s * frac * 2^-24
            let val = (frac as f64) * 2.0f64.powi(-24);
            if sign != 0 { -val } else { val }
        }
    } else if exp == 0x1F {
        if frac == 0 { f64::from_bits(sign | 0x7FF0_0000_0000_0000) } else { f64::NAN }
    } else {
        let f64_exp = (exp as u64 + (1023 - 15)) << 52;
        f64::from_bits(sign | f64_exp | (frac << 42))
    }
}

/// Converts `f64` to IEEE 754 binary16 (`u16`) with exact round-to-nearest-ties-to-even (RNE).
pub fn f64_to_f16(x: f64) -> u16 {
    let bits = x.to_bits();
    let sign = ((bits >> 63) as u16) << 15;
    let exp = ((bits >> 52) & 0x7FF) as i32;
    let frac = bits & 0x000F_FFFF_FFFF_FFFF;

    if exp == 0x7FF {
        return if frac != 0 { 0x7E00 } else { sign | 0x7C00 };
    }
    if exp == 0 && frac == 0 {
        return sign;
    }

    // Unbiased exponent e = exp - 1023; f16 biased exponent = e + 15 = exp - 1008.
    let f16_exp = exp - 1008;
    if f16_exp >= 31 {
        // Overflow to +/- Inf
        return sign | 0x7C00;
    }

    if f16_exp <= 0 {
        // Subnormal or underflow to zero.
        let shift = 1 - f16_exp; // shift right of full 53-bit significand
        if shift > 24 {
            return sign;
        }
        // Full significand with implicit 1 at bit 52 -> we want top 10 bits after shifting by (42 + shift).
        let sig = (1u64 << 52) | frac;
        let total_shift = 42 + shift as u32;
        if total_shift >= 64 {
            return sign;
        }
        let mut mant = sig >> total_shift;
        let half = 1u64 << (total_shift - 1);
        let rem = sig & ((1u64 << total_shift) - 1);
        if rem > half || (rem == half && (mant & 1) != 0) {
            mant += 1;
        }
        return sign | (mant as u16);
    }

    // Normal f16: keep top 10 bits of 52-bit frac, RNE on lower 42 bits.
    let mut mant = frac >> 42;
    let rem = frac & ((1u64 << 42) - 1);
    let half = 1u64 << 41;
    let mut out_exp = f16_exp as u16;
    if rem > half || (rem == half && (mant & 1) != 0) {
        mant += 1;
        if mant == (1 << 10) {
            mant = 0;
            out_exp += 1;
            if out_exp >= 31 {
                return sign | 0x7C00;
            }
        }
    }
    sign | (out_exp << 10) | (mant as u16)
}

/// Converts OCP FP8 E4M3FN (`u8`) to exact `f64`.
pub fn f8e4m3fn_to_f64(bits: u8) -> f64 {
    let sign = (bits & 0x80) != 0;
    let exp = (bits >> 3) & 0x0F;
    let frac = bits & 0x07;
    if exp == 0x0F && frac == 0x07 {
        return f64::NAN;
    }
    let val = if exp == 0 {
        // Subnormal or zero: frac * 2^-9
        (frac as f64) * 2.0f64.powi(-9)
    } else {
        // Normal: (1 + frac/8) * 2^(exp - 7)
        (1.0 + (frac as f64) / 8.0) * 2.0f64.powi((exp as i32) - 7)
    };
    if sign { -val } else { val }
}

/// Converts `f64` to OCP FP8 E4M3FN (`u8`) with exact round-to-nearest-ties-to-even (RNE).
/// Per OCP FP8 E4M3FN spec: no infinities; values exceeding max finite (±448.0) overflow to NaN
/// (non-saturating IEEE-style) — wait: OCP FP8 E4M3FN defines overflow to NaN (0x7F/0xFF) since
/// there is no infinity!
pub fn f64_to_f8e4m3fn(x: f64) -> u8 {
    let bits = x.to_bits();
    let sign = ((bits >> 63) as u8) << 7;
    let exp = ((bits >> 52) & 0x7FF) as i32;
    let frac = bits & 0x000F_FFFF_FFFF_FFFF;

    if exp == 0x7FF {
        // NaN or Inf -> canonical E4M3FN NaN
        return 0x7F;
    }
    if exp == 0 && frac == 0 {
        return sign;
    }

    // Unbiased exponent e = exp - 1023; E4M3 bias = 7 => f8_exp = exp - 1016.
    let f8_exp = exp - 1016;
    if f8_exp >= 16 {
        return 0x7F;
    }

    if f8_exp <= 0 {
        let shift = 1 - f8_exp;
        if shift > 10 {
            return sign;
        }
        let sig = (1u64 << 52) | frac;
        let total_shift = 49 + shift as u32;
        if total_shift >= 64 {
            return sign;
        }
        let mut mant = sig >> total_shift;
        let half = 1u64 << (total_shift - 1);
        let rem = sig & ((1u64 << total_shift) - 1);
        if rem > half || (rem == half && (mant & 1) != 0) {
            mant += 1;
        }
        return sign | (mant as u8);
    }

    let mut mant = frac >> 49;
    let rem = frac & ((1u64 << 49) - 1);
    let half = 1u64 << 48;
    let mut out_exp = f8_exp as u8;
    if rem > half || (rem == half && (mant & 1) != 0) {
        mant += 1;
        if mant == (1 << 3) {
            mant = 0;
            out_exp += 1;
        }
    }
    // E4M3FN: exp == 15 && mant == 7 is NaN, and exp >= 16 overflows to NaN.
    if out_exp >= 16 || (out_exp == 15 && mant == 7) {
        return 0x7F;
    }
    sign | (out_exp << 3) | (mant as u8)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn f8_e4m3fn_round_trips_and_limits() {
        assert_eq!(FloatVal::from_f64(FloatType::F8, 0.0).bits, 0x00);
        assert_eq!(FloatVal::from_f64(FloatType::F8, -0.0).bits, 0x80);
        assert_eq!(FloatVal::from_f64(FloatType::F8, 1.0).bits, 0x38);
        assert_eq!(FloatVal::from_f64(FloatType::F8, 448.0).bits, 0x7E);
        assert_eq!(FloatVal::from_f64(FloatType::F8, 448.0).to_f64(), 448.0);
        assert!(FloatVal::from_f64(FloatType::F8, 500.0).is_nan());
        // Smallest subnormal = 2^-9
        let min_sub = FloatVal::from_bits(FloatType::F8, 0x01);
        assert_eq!(min_sub.to_f64(), 2.0f64.powi(-9));
        assert_eq!(FloatVal::from_f64(FloatType::F8, min_sub.to_f64()).bits, 0x01);
    }

    #[test]
    fn f16_binary16_round_trips_and_rne() {
        assert_eq!(FloatVal::from_f64(FloatType::F16, 1.0).bits, 0x3C00);
        assert_eq!(FloatVal::from_f64(FloatType::F16, -2.0).bits, 0xC000);
        assert_eq!(FloatVal::from_f64(FloatType::F16, 65504.0).bits, 0x7BFF);
        assert_eq!(FloatVal::from_f64(FloatType::F16, 65504.0).to_f64(), 65504.0);
        assert!(FloatVal::from_f64(FloatType::F16, 100000.0).is_infinite());
        assert_eq!(FloatVal::from_bits(FloatType::F16, 0x0001).to_f64(), 2.0f64.powi(-24));
    }

    #[test]
    fn min_max_signed_zero_and_nan_are_deterministic() {
        for ty in [FloatType::F8, FloatType::F16, FloatType::F32, FloatType::F64] {
            let pos0 = FloatVal::from_f64(ty, 0.0);
            let neg0 = FloatVal::from_f64(ty, -0.0);
            let one = FloatVal::from_f64(ty, 1.0);
            let nan = FloatVal::nan(ty);
            assert_eq!(pos0.eval_binary(FloatOp::Min, neg0), neg0);
            assert_eq!(neg0.eval_binary(FloatOp::Min, pos0), neg0);
            assert_eq!(pos0.eval_binary(FloatOp::Max, neg0), pos0);
            assert_eq!(neg0.eval_binary(FloatOp::Max, pos0), pos0);
            assert_eq!(nan.eval_binary(FloatOp::Min, one), one);
            assert_eq!(one.eval_binary(FloatOp::Min, nan), one);
            assert_eq!(nan.eval_binary(FloatOp::Max, one), one);
            assert_eq!(one.eval_binary(FloatOp::Max, nan), one);
        }
    }

    #[test]
    fn characterization_parse_literal_double_rounds_f16_and_f8_decimal_midpoints() {
        // f16: 1.0 is 0x3C00 (even LSB), next representable value is 1 + 2^-10 = 0x3C01,
        // and the exact midpoint is 1 + 2^-11 = 1.00048828125.
        // 1.0004882812500000001 = 1 + 2^-11 + 10^-19 is strictly above the midpoint, so
        // direct round-to-nearest-even to binary16 must yield 0x3C01.
        // Follow-up fix contract: parse_literal should round directly to f16 -> 0x3C01.
        // Today parse_literal parses via f64 (half-ULP at 1.0 is 2^-53 ~= 1.11e-16 > 1e-19),
        // collapsing the value to the exact tie 1 + 2^-11, which f64_to_f16 ties-to-even
        // down to 0x3C00.
        let f16_val = parse_literal("1.0004882812500000001f16", FloatType::F64)
            .expect("f16 literal parses");
        assert_eq!(f16_val, FloatVal::from_bits(FloatType::F16, 0x3C00));

        // f8 (OCP E4M3FN): 1.0 is 0x38 (even LSB), next representable value is 1.125 = 0x39,
        // and the exact midpoint is 1 + 2^-4 = 1.0625.
        // 1.0625000000000000001 = 1.0625 + 10^-19 is strictly above the midpoint, so
        // direct round-to-nearest-even to f8 must yield 0x39.
        // Follow-up fix contract: parse_literal should round directly to f8 -> 0x39.
        // Today double rounding through f64 collapses to the exact tie 1.0625 -> 0x38.
        let f8_val =
            parse_literal("1.0625000000000000001f8", FloatType::F64).expect("f8 literal parses");
        assert_eq!(f8_val, FloatVal::from_bits(FloatType::F8, 0x38));
    }
}
