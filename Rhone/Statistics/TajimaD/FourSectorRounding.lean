/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.FourSample

/-! # Outward rounding of the four-tip Tajima denominator by an integer square root

For a sector with exactly s segregating sites, the variance estimate has
numerator 83 s² + 87 s over 30855. A single integer square root gives rational
bounds on its square root at any positive precision scale. Sector numerators
can have either sign.
-/

@[expose] public section

namespace Rhone.Statistics

/-- Lower numerator at scale p for the four-tip denominator when S = s. -/
def tajimaFourSqrtFloor (s p : ℕ) : ℕ :=
  Nat.sqrt ((83 * s ^ 2 + 87 * s) * p ^ 2 / 30855)

theorem tajimaFourVariance_rational (s : ℕ) :
    tajimaVarianceEstimate 4 s = ((83 * s ^ 2 + 87 * s : ℕ) : ℝ) / 30855 := by
  unfold tajimaVarianceEstimate
  rw [tajimaE1_four, tajimaE2_four]
  push_cast
  ring

theorem tajimaFourSqrtFloor_bounds (s p : ℕ) (hp : 0 < p) :
    (tajimaFourSqrtFloor s p : ℝ) / p ≤ Real.sqrt (tajimaVarianceEstimate 4 s) ∧
      Real.sqrt (tajimaVarianceEstimate 4 s) < (tajimaFourSqrtFloor s p + 1 : ℝ) / p := by
  let a := (83 * s ^ 2 + 87 * s) * p ^ 2
  let b := tajimaFourSqrtFloor s p
  have lo : b ^ 2 * 30855 ≤ a :=
    (Nat.mul_le_mul_right 30855 (Nat.sqrt_le' (a / 30855))).trans
      (Nat.div_mul_le_self a 30855)
  have hi : a < (b + 1) ^ 2 * 30855 := by
    have h : a / 30855 + 1 ≤ (b + 1) ^ 2 := Nat.lt_succ_sqrt' (a / 30855)
    exact (Nat.lt_mul_div_succ a (by decide : 0 < 30855)).trans_le
      (by simpa only [Nat.mul_comm 30855] using Nat.mul_le_mul_right 30855 h)
  have lp : (0 : ℝ) < p := by exact_mod_cast hp
  have loR : (b : ℝ) ^ 2 * 30855 ≤ ((83 * s ^ 2 + 87 * s : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
    exact_mod_cast lo
  have hiR : ((83 * s ^ 2 + 87 * s : ℕ) : ℝ) * (p : ℝ) ^ 2 < ((b : ℝ) + 1) ^ 2 * 30855 := by
    exact_mod_cast hi
  rw [tajimaFourVariance_rational]
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos lp) (by norm_num)).2
    exact loR
  · apply (Real.sqrt_lt' (by positivity)).2
    rw [div_pow]
    exact (div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos lp)).2 hiR

/-- Either sign of the sector numerator receives an outward interval. -/
theorem tajimaFourSector_quotient_bounds (s p : ℕ) (hp : 0 < p)
    (hb : 0 < tajimaFourSqrtFloor s p) (c : ℝ) :
    let lo := (tajimaFourSqrtFloor s p : ℝ) / p
    let hi := (tajimaFourSqrtFloor s p + 1 : ℝ) / p
    min (c / lo) (c / hi) ≤ c / Real.sqrt (tajimaVarianceEstimate 4 s) ∧
      c / Real.sqrt (tajimaVarianceEstimate 4 s) ≤ max (c / lo) (c / hi) := by
  let lo := (tajimaFourSqrtFloor s p : ℝ) / p
  let hi := (tajimaFourSqrtFloor s p + 1 : ℝ) / p
  let x := Real.sqrt (tajimaVarianceEstimate 4 s)
  have h : lo ≤ x ∧ x < hi := tajimaFourSqrtFloor_bounds s p hp
  have h0 : 0 < lo := div_pos (by exact_mod_cast hb) (by exact_mod_cast hp)
  have hx := h0.trans_le h.1
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_left hc hx h.2.le),
      (div_le_div_of_nonneg_left hc h0 h.1).trans (le_max_left _ _)⟩
  · have hn : 0 ≤ -c := by linarith
    have first := div_le_div_of_nonneg_left hn h0 h.1
    have second := div_le_div_of_nonneg_left hn hx h.2.le
    simp only [neg_div, neg_le_neg_iff] at first second
    exact ⟨(min_le_left _ _).trans first, second.trans (le_max_right _ _)⟩

/-- Partial fractions of the three-epoch site-count generating function at θ = 1. -/
theorem tajimaFour_epoch_site_partial_fractions (z : ℝ) (hz : z ≤ 1) :
    6 / ((2 - z) * (3 - z) * (4 - z)) =
      3 / (2 - z) - 6 / (3 - z) + 3 / (4 - z) := by
  have h2 : 2 - z ≠ 0 := by linarith
  have h3 : 3 - z ≠ 0 := by linarith
  have h4 : 4 - z ≠ 0 := by linarith
  field_simp [h2, h3, h4]
  ring

/-- Partial fractions of the centered epoch numerator series for four tips. -/
theorem tajimaFour_epoch_centered_partial_fractions (z : ℝ) (hz : z ≤ 1) :
    6 / ((2 - z) * (3 - z) * (4 - z)) * z *
        (1 / (99 * (2 - z)) + 1 / (99 * (3 - z)) - 1 / (22 * (4 - z))) =
      -(13 / (66 * (2 - z))) + 2 / (33 * (2 - z) ^ 2) +
        35 / (33 * (3 - z)) - 2 / (11 * (3 - z) ^ 2) -
        19 / (22 * (4 - z)) - 6 / (11 * (4 - z) ^ 2) := by
  have h2 : 2 - z ≠ 0 := by linarith
  have h3 : 3 - z ≠ 0 := by linarith
  have h4 : 4 - z ≠ 0 := by linarith
  field_simp [h2, h3, h4]
  ring

end Rhone.Statistics
