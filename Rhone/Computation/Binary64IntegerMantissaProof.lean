/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Positivity
public import Rhone.Computation.IntegerRounding
public import Rhone.Computation.Binary64IntegerMantissa

/-! # Quotient/remainder construction equals rational nearest-even rounding -/

@[expose] public section
namespace Rhone.Computation.Binary64IntegerMantissaProof
open Rhone.Computation.Binary64IntegerMantissa

theorem roundQuotient_eq_nearestEven (n : Nat) {d : Nat} (hd : 0 < d) :
    (roundQuotient n d : Int) = RatRounding.nearestEven ((n : Rat) / (d : Rat)) := by
  simpa [roundQuotient, IntegerRounding.quotientNearest, Nat.shiftLeft_eq,
    Nat.and_one_is_mod, mul_comm] using IntegerRounding.quotientNearest_eq n hd

theorem scaled_denominator_positive {d : Nat} (hd : 0 < d) (e : Int) :
    0 < scaledDenominator d e := by
  dsimp only [scaledDenominator]
  split_ifs with ht
  · exact hd
  · rw [Nat.shiftLeft_eq]
    positivity

theorem scaled_ratio_eq_grid_argument (n : Nat) {d : Nat} (hd : 0 < d) (e : Int) :
    (scaledNumerator n e : Rat) / (scaledDenominator d e : Rat) =
      ((n : Rat) / (d : Rat)) / (2 : Rat) ^ (e - 52) := by
  have hdq : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  have hpow : (0 : Rat) < (2 : Rat) ^ (52 - e) := zpow_pos (by norm_num) _
  have hinv : ((2 : Rat) ^ (e - 52))⁻¹ = (2 : Rat) ^ (52 - e) := by
    rw [← zpow_neg]
    congr 1
    omega
  calc
    (scaledNumerator n e : Rat) / (scaledDenominator d e : Rat) =
        ((n : Rat) / (d : Rat)) * (2 : Rat) ^ (52 - e) := by
      by_cases ht : 0 ≤ 52 - e
      · have hp : (2 : Rat) ^ (52 - e).toNat = (2 : Rat) ^ (52 - e) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg ht]
        simp only [scaledNumerator, scaledDenominator, ht, ↓reduceIte,
          Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hp]
        ring
      · have hneg : 0 ≤ -(52 - e) := by omega
        have hp : (2 : Rat) ^ (-(52 - e)).toNat = ((2 : Rat) ^ (52 - e))⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg]
        simp only [scaledNumerator, scaledDenominator, ht, ↓reduceIte,
          Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hp]
        field_simp [ne_of_gt hdq, ne_of_gt hpow]
    _ = ((n : Rat) / (d : Rat)) / (2 : Rat) ^ (e - 52) := by
      conv_rhs => rw [div_eq_mul_inv, hinv]

theorem mantissa_eq_nearestEven_grid (n : Nat) {d : Nat} (hd : 0 < d) (e : Int) :
    (mantissa n d e : Int) =
      RatRounding.nearestEven (((n : Rat) / (d : Rat)) / (2 : Rat) ^ (e - 52)) := by
  calc
    (mantissa n d e : Int) = RatRounding.nearestEven
        ((scaledNumerator n e : Rat) / (scaledDenominator d e : Rat)) :=
      roundQuotient_eq_nearestEven (scaledNumerator n e) (scaled_denominator_positive hd e)
    _ = RatRounding.nearestEven (((n : Rat) / (d : Rat)) / (2 : Rat) ^ (e - 52)) :=
      congrArg RatRounding.nearestEven (scaled_ratio_eq_grid_argument n hd e)

end Rhone.Computation.Binary64IntegerMantissaProof
