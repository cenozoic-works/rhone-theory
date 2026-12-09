/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/ExpRemainder.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.exp_sub_one_sub_self_eq_tsum <-
    Descent.Coalescent.exp_sub_one_sub_self_eq_tsum, Rhone.Coalescent.norm_exp_sub_one_sub_self_le
    <- Descent.Coalescent.norm_exp_sub_one_sub_self_le,
    Rhone.Coalescent.norm_exp_sub_one_sub_self_le_sq <-
    Descent.Coalescent.norm_exp_sub_one_sub_self_le_sq, Rhone.Coalescent.norm_exp_le_exp_norm <-
    Descent.Coalescent.norm_exp_le_exp_norm
  changes: Ported from Lean v4.24.0 to v4.35.0-rc3; renamed namespace; updated exponential and
    summability APIs; citing docstrings; retained source section hypotheses.
-/
/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

/-! # Exponential remainder estimates -/

@[expose] public section

namespace Rhone

namespace Coalescent

set_option linter.unusedSectionVars false

open NormedSpace Nat

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Source: sauers2026_descent, “Descent.Coalescent.exp_sub_one_sub_self_eq_tsum”. -/
theorem exp_sub_one_sub_self_eq_tsum (x : 𝔸) :
    exp x - 1 - x = ∑' n : ℕ, ((n + 2)! : ℝ)⁻¹ • x ^ (n + 2) := by
  have hsum : Summable fun n : ℕ ↦ ((n ! : ℝ))⁻¹ • x ^ n :=
    expSeries_summable' (𝕂 := ℝ) x
  have h0 : exp x = ∑' n : ℕ, ((n ! : ℝ))⁻¹ • x ^ n := by
    rw [exp_eq_tsum ℝ]
  have hpeel1 : (∑' n : ℕ, ((n ! : ℝ))⁻¹ • x ^ n)
      = ((0 ! : ℝ))⁻¹ • x ^ 0 + ∑' n : ℕ, (((n + 1)! : ℝ))⁻¹ • x ^ (n + 1) :=
    hsum.tsum_eq_zero_add
  have hsum1 : Summable fun n : ℕ ↦ (((n + 1)! : ℝ))⁻¹ • x ^ (n + 1) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ ↦ ((n ! : ℝ))⁻¹ • x ^ n) 1).mpr hsum
  have hpeel2 : (∑' n : ℕ, (((n + 1)! : ℝ))⁻¹ • x ^ (n + 1))
      = (((0 + 1)! : ℝ))⁻¹ • x ^ (0 + 1) + ∑' n : ℕ, (((n + 2)! : ℝ))⁻¹ • x ^ (n + 2) := by
    have := hsum1.tsum_eq_zero_add
    simpa using this
  rw [h0, hpeel1, hpeel2]
  simp

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_exp_sub_one_sub_self_le”. -/
theorem norm_exp_sub_one_sub_self_le (x : 𝔸) :
    ‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have hreal : Real.exp ‖x‖ - 1 - ‖x‖ = ∑' n : ℕ, ((n + 2)! : ℝ)⁻¹ * ‖x‖ ^ (n + 2) := by
    have h := exp_sub_one_sub_self_eq_tsum (𝔸 := ℝ) ‖x‖
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [smul_eq_mul] using h
  rw [exp_sub_one_sub_self_eq_tsum, hreal]
  have hsummable : Summable fun n : ℕ ↦ ‖((n + 2)! : ℝ)⁻¹ • x ^ (n + 2)‖ := by
    have hs : Summable fun n : ℕ ↦ ‖((n ! : ℝ))⁻¹ • x ^ n‖ :=
      norm_expSeries_summable' (𝕂 := ℝ) x
    simpa using (summable_nat_add_iff
      (f := fun n : ℕ ↦ ‖((n ! : ℝ))⁻¹ • x ^ n‖) 2).mpr hs
  refine le_trans (norm_tsum_le_tsum_norm hsummable) ?_
  refine hsummable.tsum_le_tsum (fun n ↦ ?_) ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)
  · have h := exp_sub_one_sub_self_eq_tsum (𝔸 := ℝ) ‖x‖
    have hs : Summable fun n : ℕ ↦ ‖((n ! : ℝ))⁻¹ • (‖x‖ : ℝ) ^ n‖ :=
      norm_expSeries_summable' (𝕂 := ℝ) ‖x‖
    have hs2 : Summable fun n : ℕ ↦ ‖((n + 2)! : ℝ)⁻¹ • (‖x‖ : ℝ) ^ (n + 2)‖ := by
      simpa using (summable_nat_add_iff
        (f := fun n : ℕ ↦ ‖((n ! : ℝ))⁻¹ • (‖x‖ : ℝ) ^ n‖) 2).mpr hs
    refine hs2.congr fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_exp_sub_one_sub_self_le_sq”. -/
theorem norm_exp_sub_one_sub_self_le_sq {x : 𝔸} (hx : ‖x‖ ≤ 1) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  refine le_trans (norm_exp_sub_one_sub_self_le x) ?_
  have h := Real.abs_exp_sub_one_sub_id_le (x := ‖x‖) (by rwa [abs_of_nonneg (norm_nonneg x)])
  have hrw : |Real.exp ‖x‖ - 1 - ‖x‖| = Real.exp ‖x‖ - 1 - ‖x‖ := by
    refine abs_of_nonneg ?_
    have := Real.add_one_le_exp ‖x‖
    linarith
  rw [hrw] at h
  exact h

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_exp_le_exp_norm”. -/
theorem norm_exp_le_exp_norm [NormOneClass 𝔸] (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have hreal : Real.exp ‖x‖ = ∑' n : ℕ, ((n ! : ℝ))⁻¹ * ‖x‖ ^ n := by
    rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ]
    simp [smul_eq_mul]
  rw [exp_eq_tsum ℝ, hreal]
  have hsummable : Summable fun n : ℕ ↦ ‖((n ! : ℝ))⁻¹ • x ^ n‖ :=
    norm_expSeries_summable' (𝕂 := ℝ) x
  refine le_trans (norm_tsum_le_tsum_norm hsummable) ?_
  refine hsummable.tsum_le_tsum (fun n ↦ ?_) ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact norm_pow_le' x h
  · have hs : Summable fun n : ℕ ↦ ‖((n ! : ℝ))⁻¹ • (‖x‖ : ℝ) ^ n‖ :=
      norm_expSeries_summable' (𝕂 := ℝ) ‖x‖
    refine hs.congr fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]

end Coalescent

end Rhone
