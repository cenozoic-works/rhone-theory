/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.TajimaD.ScaleBound
public import Rhone.Statistics.TajimaDNumerator

/-! # Truncation error for the standardized statistic under marked Kingman mutation -/

@[expose] public section
namespace Rhone.Statistics
open MeasureTheory Coalescent
open scoped NNReal

private abbrev Marked (n : ℕ) :=
  KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)

private def count {n : ℕ} (x : Marked n) : ℕ := ∑ b, x.2 b

private theorem count_cast {n : ℕ} (x : Marked n) :
    (count x : ℝ) = markedKingmanSegregating n x := by
  simp only [count, markedKingmanSegregating, Nat.cast_sum]

private theorem kingmanBranchPairWeight_le {n : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n)) :
    kingmanBranchPairWeight n B ≤ (n : ℝ) / (2 * (n - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold kingmanBranchPairWeight
  apply (div_le_div_iff₀ (mul_pos h1 h2) (mul_pos (by norm_num) h2)).2
  have h : 2 * (B.card : ℝ) * (n - B.card) * 2 ≤ (n : ℝ) * n := by
    nlinarith [sq_nonneg (2 * (B.card : ℝ) - n)]
  calc
    _ = (2 * (B.card : ℝ) * (n - B.card) * 2) * (n - 1) := by ring
    _ ≤ ((n : ℝ) * n) * (n - 1) := mul_le_mul_of_nonneg_right h h2.le
    _ = _ := by ring

private theorem markedKingmanPi_le {n : ℕ} (hn : 2 ≤ n) (x : Marked n) :
    markedKingmanPi n x ≤ ((n : ℝ) / (2 * (n - 1))) * markedKingmanSegregating n x := by
  unfold markedKingmanPi markedKingmanSegregating
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (kingmanBranchPairWeight_le hn b.2) (Nat.cast_nonneg _)

noncomputable def kingmanTajimaTailConstant (n : ℕ) : ℝ :=
  max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹ * (Real.sqrt (tajimaE1 n : ℝ))⁻¹

theorem norm_markedKingmanTajimaD_le {n : ℕ} (hn : 4 ≤ n)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :
    ‖markedKingmanTajimaD n x‖ ≤ kingmanTajimaTailConstant n * markedKingmanSegregating n x := by
  have hn₂ : 2 ≤ n := by omega
  have hs : 0 ≤ markedKingmanSegregating n x := count_cast x ▸ Nat.cast_nonneg _
  have ha : 0 ≤ (tajimaA1 n : ℝ)⁻¹ := inv_nonneg.mpr (tajimaA1_real_pos hn₂).le
  have hw : 0 ≤ markedKingmanWatterson n x := div_nonneg hs (tajimaA1_real_pos hn₂).le
  let C := max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹
  have hnum : ‖markedKingmanTajimaNumerator n x‖ ≤ C * markedKingmanSegregating n x := by
    rw [Real.norm_eq_abs, abs_le]
    unfold markedKingmanTajimaNumerator
    constructor
    · have h₁ := markedKingmanPi_nonneg hn₂ x
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right ((n : ℝ) / (2 * (n - 1)))
        (tajimaA1 n : ℝ)⁻¹) hs
      rw [markedKingmanWatterson, div_eq_mul_inv, mul_comm (markedKingmanSegregating n x)]
      change (tajimaA1 n : ℝ)⁻¹ * markedKingmanSegregating n x ≤
        C * markedKingmanSegregating n x at h₂
      linarith
    · have h₁ := markedKingmanPi_le hn₂ x
      have h₂ := mul_le_mul_of_nonneg_right (le_max_left ((n : ℝ) / (2 * (n - 1)))
        (tajimaA1 n : ℝ)⁻¹) hs
      change ((n : ℝ) / (2 * (n - 1))) * markedKingmanSegregating n x ≤
        C * markedKingmanSegregating n x at h₂
      linarith
  have hD : markedKingmanTajimaD n x =
      markedKingmanTajimaNumerator n x * inverseDenominator n (count x) := by
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq, ← count_cast,
      inverseDenominator, div_eq_mul_inv]
  rw [hD, norm_mul]
  calc
    _ ≤ (C * markedKingmanSegregating n x) * (Real.sqrt (tajimaE1 n : ℝ))⁻¹ :=
      mul_le_mul hnum (inverseDenominator_bound hn _) (norm_nonneg _)
        (mul_nonneg (ha.trans (le_max_right _ _)) hs)
    _ = _ := by unfold kingmanTajimaTailConstant C; ring

theorem integrable_markedKingmanTajimaD {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    Integrable (markedKingmanTajimaD n) (markedKingmanLaw n θ) :=
  ((integrable_markedKingmanSegregating n θ).const_mul (kingmanTajimaTailConstant n)).mono'
    (measurable_markedKingmanTajimaD n).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_markedKingmanTajimaD_le hn))

/-- The discarded portion of the actual Kingman mean is bounded by the discarded first moment
of the segregating count. This certifies the truncation error in a finite-site-sector sum. -/
theorem markedKingmanTajimaD_truncation_error {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (M : ℕ) :
    ‖(∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) -
      (∫ x in {x | markedKingmanSegregating n x ≤ (M : ℝ)}, markedKingmanTajimaD n x
        ∂markedKingmanLaw n θ)‖ ≤
      kingmanTajimaTailConstant n *
        ∫ x in {x | (M : ℝ) < markedKingmanSegregating n x}, markedKingmanSegregating n x
          ∂markedKingmanLaw n θ := by
  let μ := markedKingmanLaw n θ
  let A := {x | markedKingmanSegregating n x ≤ (M : ℝ)}
  have hA : MeasurableSet A := measurableSet_le (measurable_markedKingmanSegregating n) measurable_const
  have hAc : Aᶜ = {x | (M : ℝ) < markedKingmanSegregating n x} := by
    ext x
    simp [A]
  change ‖(∫ x, markedKingmanTajimaD n x ∂μ) -
    (∫ x in A, markedKingmanTajimaD n x ∂μ)‖ ≤ _
  rw [← hAc, ← integral_const_mul]
  have hsplit := integral_add_compl hA (integrable_markedKingmanTajimaD hn θ)
  rw [← hsplit, add_sub_cancel_left]
  exact norm_integral_le_of_norm_le
    ((integrable_markedKingmanSegregating n θ).const_mul _).integrableOn
    (Filter.Eventually.of_forall (norm_markedKingmanTajimaD_le hn))

/-- The discarded first moment equals the exact total mean minus the retained first moment. -/
theorem markedKingmanSegregating_tail_first_moment {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (M : ℕ) :
    (∫ x in {x | (M : ℝ) < markedKingmanSegregating n x}, markedKingmanSegregating n x
      ∂markedKingmanLaw n θ) =
    (θ : ℝ) * (tajimaA1 n : ℝ) -
      ∫ x in {x | markedKingmanSegregating n x ≤ (M : ℝ)}, markedKingmanSegregating n x
        ∂markedKingmanLaw n θ := by
  let A := {x | markedKingmanSegregating n x ≤ (M : ℝ)}
  have hA : MeasurableSet A := measurableSet_le (measurable_markedKingmanSegregating n) measurable_const
  have hAc : Aᶜ = {x | (M : ℝ) < markedKingmanSegregating n x} := by
    ext x
    simp [A]
  rw [← hAc, ← markedKingmanSegregating_mean hn θ,
    ← integral_add_compl hA (integrable_markedKingmanSegregating n θ), add_sub_cancel_left]

end Rhone.Statistics
