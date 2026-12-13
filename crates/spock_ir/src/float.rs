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
        FloatType::F8 => {
            parse_f8_literal(&cleaned).map_err(|()| format!("invalid `{ty}` literal `{raw}`"))
        }
        FloatType::F16 => {
            parse_f16_literal(&cleaned).map_err(|()| format!("invalid `{ty}` literal `{raw}`"))
        }
        FloatType::F32 => {
            let v: f32 = cleaned.parse().map_err(|_| format!("invalid `{ty}` literal `{raw}`"))?;
            Ok(FloatVal::from_bits(FloatType::F32, v.to_bits() as u64))
        }
        FloatType::F64 => {
            let v: f64 = cleaned.parse().map_err(|_| format!("invalid `{ty}` literal `{raw}`"))?;
            Ok(FloatVal::from_bits(FloatType::F64, v.to_bits()))
        }
    }
}

enum ParsedDecimal {
    Nan,
    Inf {
        neg: bool,
    },
    Zero {
        neg: bool,
    },
    Underflow {
        neg: bool,
    },
    Overflow {
        neg: bool,
    },
    /// Exact non-negative magnitude is `(scaled + frac) / 10^scale_exp` with `0 <= frac < 1`
    /// and `sticky == (frac > 0)`.
    Scaled {
        neg: bool,
        scaled: u128,
        sticky: bool,
    },
}

fn parse_decimal_exponent(s: &str) -> Result<i128, ()> {
    let (neg, digits) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    if digits.is_empty() {
        return Err(());
    }
    // Strictly larger than any possible slice length (`usize::MAX < 2^64`) while leaving
    // ample headroom below `i128::MAX` (~1.7e38) so digit-position adjustments never overflow.
    const EXP_CAP: i128 = 1_000_000_000_000_000_000_000_000_000_000;
    let mut mag: i128 = 0;
    for &b in digits.as_bytes() {
        if !b.is_ascii_digit() {
            return Err(());
        }
        let d = (b - b'0') as i128;
        mag = mag.saturating_mul(10).saturating_add(d).min(EXP_CAP);
    }
    Ok(if neg { -mag } else { mag })
}

/// Parses a decimal float string (matching Rust's `f64::from_str` grammar) into either a special
/// value, immediate overflow/underflow, or an exact fixed-point decimal `(scaled, sticky)` at
/// resolution `10^-scale_exp`.
fn parse_scaled_decimal(
    s: &str,
    scale_exp: u32,
    min_msd: i128,
    max_msd: i128,
) -> Result<ParsedDecimal, ()> {
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    if rest.is_empty() {
        return Err(());
    }
    if rest.eq_ignore_ascii_case("nan") {
        return Ok(ParsedDecimal::Nan);
    }
    if rest.eq_ignore_ascii_case("inf") || rest.eq_ignore_ascii_case("infinity") {
        return Ok(ParsedDecimal::Inf { neg });
    }

    let (mantissa, exp_val) = match rest.find(['e', 'E']) {
        Some(idx) => (&rest[..idx], parse_decimal_exponent(&rest[idx + 1..])?),
        None => (rest, 0i128),
    };
    let (int_part, frac_part) = match mantissa.find('.') {
        Some(idx) => (&mantissa[..idx], &mantissa[idx + 1..]),
        None => (mantissa, ""),
    };
    if int_part.is_empty() && frac_part.is_empty() {
        return Err(());
    }
    if !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(());
    }

    let int_nz = int_part.trim_start_matches('0');
    let (msd_exp, first_slice, second_slice) = if !int_nz.is_empty() {
        ((int_nz.len() - 1) as i128 + exp_val, int_nz.as_bytes(), frac_part.as_bytes())
    } else {
        let leading_frac_zeros = frac_part.bytes().take_while(|&b| b == b'0').count();
        let frac_nz = &frac_part[leading_frac_zeros..];
        if frac_nz.is_empty() {
            return Ok(ParsedDecimal::Zero { neg });
        }
        (-(leading_frac_zeros as i128 + 1) + exp_val, frac_nz.as_bytes(), &[][..])
    };

    if msd_exp > max_msd {
        return Ok(ParsedDecimal::Overflow { neg });
    }
    if msd_exp < min_msd {
        return Ok(ParsedDecimal::Underflow { neg });
    }

    let mut scaled: u128 = 0;
    let mut sticky = false;
    let mut shifted_place = msd_exp + scale_exp as i128;
    for &b in first_slice.iter().chain(second_slice.iter()) {
        let d = (b - b'0') as u128;
        if shifted_place >= 0 {
            if d != 0 {
                scaled += d * 10u128.pow(shifted_place as u32);
            }
            shifted_place -= 1;
        } else if d != 0 {
            sticky = true;
            break;
        }
    }

    Ok(ParsedDecimal::Scaled { neg, scaled, sticky })
}

/// Rounds a non-negative real value `x = (q + delta) * 2^-25` (`0 <= delta < 1`,
/// `inexact == (delta > 0)`) to IEEE 754 binary16 with round-to-nearest-ties-to-even (RNE).
fn round_q_to_f16(neg: bool, q: u64, inexact: bool) -> u16 {
    let sign: u16 = if neg { 0x8000 } else { 0 };
    if q < 2048 {
        let mut mant = (q >> 1) as u16;
        if (q & 1) != 0 && (inexact || (mant & 1) != 0) {
            mant += 1;
        }
        return sign | mant;
    }
    let bits = 64 - q.leading_zeros();
    let mut exp = bits - 11;
    if exp >= 31 {
        return sign | 0x7C00;
    }
    let shift = bits - 11;
    let mut sig = q >> shift;
    let half = 1u64 << (shift - 1);
    let rem = q & ((1u64 << shift) - 1);
    if rem > half || (rem == half && (inexact || (sig & 1) != 0)) {
        sig += 1;
        if sig == 2048 {
            sig = 1024;
            exp += 1;
            if exp >= 31 {
                return sign | 0x7C00;
            }
        }
    }
    sign | ((exp as u16) << 10) | ((sig & 0x03FF) as u16)
}

/// Rounds a non-negative real value `x = (q + delta) * 2^-10` (`0 <= delta < 1`,
/// `inexact == (delta > 0)`) to OCP FP8 E4M3FN with round-to-nearest-ties-to-even (RNE).
fn round_q_to_f8e4m3fn(neg: bool, q: u64, inexact: bool) -> u8 {
    let sign: u8 = if neg { 0x80 } else { 0 };
    if q < 16 {
        let mut mant = (q >> 1) as u8;
        if (q & 1) != 0 && (inexact || (mant & 1) != 0) {
            mant += 1;
        }
        return sign | mant;
    }
    let bits = 64 - q.leading_zeros();
    let mut exp = bits - 4;
    if exp >= 16 {
        return 0x7F;
    }
    let shift = bits - 4;
    let mut sig = q >> shift;
    let half = 1u64 << (shift - 1);
    let rem = q & ((1u64 << shift) - 1);
    if rem > half || (rem == half && (inexact || (sig & 1) != 0)) {
        sig += 1;
        if sig == 16 {
            sig = 8;
            exp += 1;
        }
    }
    if exp >= 16 || (exp == 15 && sig == 15) {
        return 0x7F;
    }
    sign | ((exp as u8) << 3) | ((sig & 0x07) as u8)
}

/// Single-rounding decimal parser for IEEE 754 binary16 (`f16`).
/// Every finite `f16` value and midpoint is an integer multiple of `2^-25 = 5^25 * 10^-25`,
/// so truncating the decimal expansion at `10^-25` with a sticky flag preserves exact RNE order.
fn parse_f16_literal(s: &str) -> Result<FloatVal, ()> {
    const FIVE_POW_25: u128 = 298_023_223_876_953_125;
    // x >= 10^5 > 65520 overflows; x < 10^-8 < 2^-25 underflows to +/-0.0.
    match parse_scaled_decimal(s, 25, -8, 4)? {
        ParsedDecimal::Nan => Ok(FloatVal::nan(FloatType::F16)),
        ParsedDecimal::Inf { neg } | ParsedDecimal::Overflow { neg } => {
            Ok(if neg { FloatVal::neg_inf(FloatType::F16) } else { FloatVal::inf(FloatType::F16) })
        }
        ParsedDecimal::Zero { neg } | ParsedDecimal::Underflow { neg } => {
            Ok(FloatVal::from_bits(FloatType::F16, if neg { 0x8000 } else { 0 }))
        }
        ParsedDecimal::Scaled { neg, scaled, sticky } => {
            let q = (scaled / FIVE_POW_25) as u64;
            let inexact = (scaled % FIVE_POW_25) != 0 || sticky;
            Ok(FloatVal::from_bits(FloatType::F16, round_q_to_f16(neg, q, inexact) as u64))
        }
    }
}

/// Single-rounding decimal parser for OCP FP8 E4M3FN (`f8`).
/// Every finite `f8` value and midpoint is an integer multiple of `2^-10 = 5^10 * 10^-10`,
/// so truncating the decimal expansion at `10^-10` with a sticky flag preserves exact RNE order.
fn parse_f8_literal(s: &str) -> Result<FloatVal, ()> {
    const FIVE_POW_10: u128 = 9_765_625;
    // x >= 10^3 > 464 overflows to canonical NaN; x < 10^-4 < 2^-10 underflows to +/-0.0.
    match parse_scaled_decimal(s, 10, -4, 2)? {
        ParsedDecimal::Nan | ParsedDecimal::Inf { .. } | ParsedDecimal::Overflow { .. } => {
            Ok(FloatVal::nan(FloatType::F8))
        }
        ParsedDecimal::Zero { neg } | ParsedDecimal::Underflow { neg } => {
            Ok(FloatVal::from_bits(FloatType::F8, if neg { 0x80 } else { 0 }))
        }
        ParsedDecimal::Scaled { neg, scaled, sticky } => {
            let q = (scaled / FIVE_POW_10) as u64;
            let inexact = (scaled % FIVE_POW_10) != 0 || sticky;
            Ok(FloatVal::from_bits(FloatType::F8, round_q_to_f8e4m3fn(neg, q, inexact) as u64))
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
    fn parse_literal_single_rounds_f16_and_f8_decimal_midpoints() {
        // f16: 1.0 is 0x3C00 (even LSB), next is 1 + 2^-10 = 0x3C01, midpoint is 1.00048828125.
        // Strictly above midpoint -> rounds up to 0x3C01.
        assert_eq!(
            parse_literal("1.0004882812500000001f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x3C01),
        );
        assert_eq!(
            parse_literal("-1.0004882812500000001f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0xBC01),
        );
        // Exact midpoint ties to even (0x3C00), and odd-LSB midpoint 1 + 3*2^-11 ties to 0x3C02.
        assert_eq!(
            parse_literal("1.00048828125f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x3C00),
        );
        assert_eq!(
            parse_literal("1.00146484375f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x3C02),
        );

        // f16: 2048.0 is 0x6800 (even LSB), next is 2050.0 = 0x6801, midpoint is 2049.0.
        // 2049 + 2^-42 is strictly above 2049.0, so direct RNE yields 2050.0 (0x6801),
        // whereas parsing via f64 rounds down to 2049.0 and then ties-to-even down to 2048.0.
        assert_eq!(
            parse_literal("2049.000000000000227373675443232059478759765625f16", FloatType::F64)
                .unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x6801),
        );
        assert_eq!(
            parse_literal("2049.0f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x6800),
        );

        // f8 (OCP E4M3FN): 1.0 is 0x38 (even LSB), next is 1.125 = 0x39, midpoint is 1.0625.
        // Strictly above midpoint -> rounds up to 0x39.
        assert_eq!(
            parse_literal("1.0625000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x39),
        );
        assert_eq!(
            parse_literal("-1.0625000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0xB9),
        );
        // Exact midpoint ties to even (0x38), and odd-LSB midpoint 1.1875 ties to 0x3A.
        assert_eq!(
            parse_literal("1.0625f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x38),
        );
        assert_eq!(
            parse_literal("1.1875f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x3A),
        );

        // Unsuffixed literals respect default_ty (as used in typed Spock state/init expressions).
        assert_eq!(
            parse_literal("1.0004882812500000001", FloatType::F16).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x3C01),
        );
        assert_eq!(
            parse_literal("1.0625000000000000001", FloatType::F8).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x39),
        );

        // Sticky tail strictly past 10^-25 (f16) and 10^-10 (f8) still breaks ties upward.
        assert_eq!(
            parse_literal(
                "1.00048828125000000000000000000000000000000000000001f16",
                FloatType::F64,
            )
            .unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x3C01),
        );
        assert_eq!(
            parse_literal("1.062500000000000000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x39),
        );
    }

    #[test]
    fn parse_literal_f16_and_f8_boundaries_specials_and_errors() {
        // f16 subnormal underflow boundary: midpoint(0, 2^-24) = 2^-25 = 0.0000000298023223876953125
        assert_eq!(
            parse_literal("0.0000000298023223876953125f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x0000),
        );
        assert_eq!(
            parse_literal("0.000000029802322387695312500000001f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x0001),
        );
        assert_eq!(
            parse_literal("-0.0000000298023223876953125f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x8000),
        );
        assert_eq!(
            parse_literal("-0.000000029802322387695312500000001f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x8001),
        );

        // f16 subnormal-to-normal boundary: midpoint(0x03FF, 0x0400) = 2047 * 2^-25
        assert_eq!(
            parse_literal("0.0000610053539276123046875f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x0400),
        );
        assert_eq!(
            parse_literal("0.0000610053539276123046874999999f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x03FF),
        );

        // f16 overflow boundary: max finite is 65504 (odd LSB 0x7BFF), midpoint 65520 ties to Inf.
        assert_eq!(
            parse_literal("65519.999999999999999999999999999999f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x7BFF),
        );
        assert_eq!(
            parse_literal("65520.0f16", FloatType::F64).unwrap(),
            FloatVal::inf(FloatType::F16),
        );
        assert_eq!(
            parse_literal("-65520.0f16", FloatType::F64).unwrap(),
            FloatVal::neg_inf(FloatType::F16),
        );

        // f8 subnormal underflow boundary: midpoint(0, 2^-9) = 2^-10 = 0.0009765625
        assert_eq!(
            parse_literal("0.0009765625f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x00),
        );
        assert_eq!(
            parse_literal("0.00097656250000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x01),
        );
        assert_eq!(
            parse_literal("-0.0009765625f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x80),
        );
        assert_eq!(
            parse_literal("-0.00097656250000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x81),
        );

        // f8 subnormal-to-normal boundary: midpoint(0x07, 0x08) = 15 * 2^-10 = 0.0146484375
        assert_eq!(
            parse_literal("0.0146484375f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x08),
        );
        assert_eq!(
            parse_literal("0.0146484374999999999999999f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x07),
        );

        // f8 overflow boundary: max finite is 448 (even LSB 0x7E), midpoint 464 ties down to 448;
        // anything strictly above 464 overflows to canonical NaN (0x7F).
        assert_eq!(
            parse_literal("464.0f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x7E),
        );
        assert_eq!(
            parse_literal("-464.0f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0xFE),
        );
        assert_eq!(
            parse_literal("464.0000000000000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::nan(FloatType::F8),
        );
        assert_eq!(
            parse_literal("-464.0000000000000000000000001f8", FloatType::F64).unwrap(),
            FloatVal::nan(FloatType::F8),
        );

        // Signed zeros, huge exponents, dot-edge forms, underscore separators, and special values.
        assert_eq!(
            parse_literal("-0.0f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x8000),
        );
        assert_eq!(
            parse_literal("-0f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x80),
        );
        assert_eq!(
            parse_literal("-0e99999999999999999999999999999999999999f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x8000),
        );
        assert_eq!(
            parse_literal("-1e-99999999999999999999999999999999999999f16", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F16, 0x8000),
        );
        assert_eq!(
            parse_literal("-1e-99999999999999999999999999999999999999f8", FloatType::F64).unwrap(),
            FloatVal::from_bits(FloatType::F8, 0x80),
        );
        assert_eq!(
            parse_literal("1e99999999999999999999999999999999999999f16", FloatType::F64).unwrap(),
            FloatVal::inf(FloatType::F16),
        );
        assert_eq!(
            parse_literal("1e99999999999999999999999999999999999999f8", FloatType::F64).unwrap(),
            FloatVal::nan(FloatType::F8),
        );
        assert_eq!(
            parse_literal(".5f16", FloatType::F64).unwrap(),
            FloatVal::from_f64(FloatType::F16, 0.5),
        );
        assert_eq!(
            parse_literal("5.f8", FloatType::F64).unwrap(),
            FloatVal::from_f64(FloatType::F8, 5.0),
        );
        assert_eq!(
            parse_literal("1_024.0f16", FloatType::F64).unwrap(),
            FloatVal::from_f64(FloatType::F16, 1024.0),
        );
        assert_eq!(parse_literal("NaNf16", FloatType::F64).unwrap(), FloatVal::nan(FloatType::F16),);
        assert_eq!(
            parse_literal("-NaNf16", FloatType::F64).unwrap(),
            FloatVal::nan(FloatType::F16),
        );
        assert_eq!(parse_literal("inff16", FloatType::F64).unwrap(), FloatVal::inf(FloatType::F16),);
        assert_eq!(
            parse_literal("-Infinityf16", FloatType::F64).unwrap(),
            FloatVal::neg_inf(FloatType::F16),
        );
        assert_eq!(parse_literal("inff8", FloatType::F64).unwrap(), FloatVal::nan(FloatType::F8),);
        assert_eq!(parse_literal("-inff8", FloatType::F64).unwrap(), FloatVal::nan(FloatType::F8),);

        // Invalid syntax matches f64::from_str rejections.
        for bad in ["", "+", "-", ".", "+.", "-.", "e1", "1e", "1e+", "1e-", "1.2.3", " 1.0", "abc"]
        {
            assert!(parse_literal(bad, FloatType::F16).is_err(), "expected f16 error for `{bad}`");
            assert!(parse_literal(bad, FloatType::F8).is_err(), "expected f8 error for `{bad}`");
        }
    }

    #[test]
    fn parse_literal_exhaustive_finite_round_trip_and_f8_midpoints() {
        // Every finite f8 bit pattern round-trips identically through decimal parsing.
        for raw in 0u8..=0xFF {
            let v = FloatVal::from_bits(FloatType::F8, raw as u64);
            if !v.is_finite() {
                continue;
            }
            let s = if v.bits == 0x80 { "-0.0".to_string() } else { format!("{:?}", v.to_f64()) };
            assert_eq!(parse_literal(&s, FloatType::F8).unwrap(), v, "f8 raw=0x{raw:02X} s={s}");
        }

        // Every adjacent positive f8 midpoint ties-to-even, and midpoint + 10^-25 rounds up.
        for mag in 0u8..0x7E {
            let lo = FloatVal::from_bits(FloatType::F8, mag as u64);
            let hi = FloatVal::from_bits(FloatType::F8, (mag + 1) as u64);
            let mid = 0.5 * (lo.to_f64() + hi.to_f64());
            let mid_exact = format!("{mid:.10}");
            let expected_tie = if (mag & 1) == 0 { lo } else { hi };
            assert_eq!(
                parse_literal(&mid_exact, FloatType::F8).unwrap(),
                expected_tie,
                "f8 exact midpoint between 0x{mag:02X} and 0x{:02X}: {mid_exact}",
                mag + 1,
            );
            let above_mid = format!("{mid_exact}000000000000001");
            assert_eq!(
                parse_literal(&above_mid, FloatType::F8).unwrap(),
                hi,
                "f8 above midpoint between 0x{mag:02X} and 0x{:02X}: {above_mid}",
                mag + 1,
            );
        }

        // Every finite f16 bit pattern round-trips identically through decimal parsing.
        for raw in 0u16..=0xFFFF {
            let v = FloatVal::from_bits(FloatType::F16, raw as u64);
            if !v.is_finite() {
                continue;
            }
            let s = if v.bits == 0x8000 { "-0.0".to_string() } else { format!("{:?}", v.to_f64()) };
            assert_eq!(parse_literal(&s, FloatType::F16).unwrap(), v, "f16 raw=0x{raw:04X} s={s}");
        }

        // Every adjacent positive f16 midpoint ties-to-even, and midpoint + 10^-45 rounds up.
        for mag in 0u16..0x7BFF {
            let lo = FloatVal::from_bits(FloatType::F16, mag as u64);
            let hi = FloatVal::from_bits(FloatType::F16, (mag + 1) as u64);
            let mid = 0.5 * (lo.to_f64() + hi.to_f64());
            let mid_exact = format!("{mid:.25}");
            let expected_tie = if (mag & 1) == 0 { lo } else { hi };
            assert_eq!(
                parse_literal(&mid_exact, FloatType::F16).unwrap(),
                expected_tie,
                "f16 exact midpoint between 0x{mag:04X} and 0x{:04X}: {mid_exact}",
                mag + 1,
            );
            let above_mid = format!("{mid_exact}00000000000000000001");
            assert_eq!(
                parse_literal(&above_mid, FloatType::F16).unwrap(),
                hi,
                "f16 above midpoint between 0x{mag:04X} and 0x{:04X}: {above_mid}",
                mag + 1,
            );
        }
    }
}
