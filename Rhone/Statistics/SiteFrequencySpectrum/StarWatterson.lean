/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.StarFiniteDimLaw
public import Rhone.Coalescent.ContinuousTimeGenealogy.Exp
public import Rhone.Probability.PoissonMoments
public import Rhone.Statistics.Watterson
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Watterson's estimator under a star-shaped Λ coalescent

Source: watterson1975, p. 258, eq. (1.4a)–(1.5a); berestycki2009, sec. 3.1.4. -/

@[expose] public section
namespace Rhone.Statistics.StarWatterson

open Rhone.Combinatorics Finset MeasureTheory ProbabilityTheory Rhone.Coalescent Rhone.Probability Set
open scoped ENNReal NNReal

noncomputable def activeBranches (n : ℕ) (clock t : ℝ) : ℕ :=
  let π := starFinitePartition (⊥ : Finpartition (univ : Finset (Fin n))) clock t
  if π.parts.card ≤ 1 then 0 else π.parts.card

theorem activeBranches_eq {n : ℕ} (hn : 2 ≤ n) (clock t : ℝ) :
    activeBranches n clock t = if t < clock then n else 0 := by
  unfold activeBranches starFinitePartition
  by_cases h : clock ≤ t
  · have htop : (⊤ : Finpartition (univ : Finset (Fin n))).parts.card ≤ 1 := by
      simpa using Finset.card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin n)))
    simp [h, not_lt.mpr h, htop]
  · simp [h, lt_of_not_ge h, show ¬ n ≤ 1 by omega]

theorem total_length {n : ℕ} (hn : 2 ≤ n) (clock : ℝ) :
    (∫⁻ t, if 0 < t then (activeBranches n clock t : ℝ≥0∞) else 0) =
      (n : ℝ≥0∞) * ENNReal.ofReal clock := by
  have hfun : (fun t => if 0 < t then (activeBranches n clock t : ℝ≥0∞) else 0) =
      (Ioo (0:ℝ) clock).indicator (fun _ => (n : ℝ≥0∞)) := by
    funext t
    by_cases ht : 0 < t <;> by_cases hc : t < clock <;>
      simp [activeBranches_eq hn, ht, hc, Set.indicator, Set.mem_Ioo]
  rw [hfun, lintegral_indicator measurableSet_Ioo, lintegral_const]
  simp [Real.volume_Ioo]

noncomputable def siteCountLaw (n : ℕ) (θ : ℝ≥0) : Measure ℕ :=
  (expMeasure 1).bind fun t => poissonMeasure ((θ * n / 2) * Real.toNNReal t)

private theorem measurable_count_given_clock (n : ℕ) (θ : ℝ≥0) :
    Measurable (fun t : ℝ => poissonMeasure ((θ * n / 2) * Real.toNNReal t)) :=
  measurable_poissonMeasure.comp (measurable_const.mul (by fun_prop))

instance (n : ℕ) (θ : ℝ≥0) : IsProbabilityMeasure (siteCountLaw n θ) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  apply MeasureTheory.isProbabilityMeasure_bind (measurable_count_given_clock n θ).aemeasurable
  exact Filter.Eventually.of_forall fun _ => inferInstance

private theorem lintegral_poisson_count (r : ℝ≥0) :
    (∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂poissonMeasure r) = (r : ℝ≥0∞) := by
  have hi : Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_eq_abs, abs_of_nonneg] using (poisson_hasSum_count r).summable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k),
    poisson_integral_count]
  simp

theorem mean_site_count (n : ℕ) (θ : ℝ≥0) :
    (∫ k : ℕ, (k : ℝ) ∂siteCountLaw n θ) = (θ : ℝ) * n / 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k)
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable]
  rw [siteCountLaw, Measure.lintegral_bind (measurable_count_given_clock n θ).aemeasurable
    (measurable_of_countable _).aemeasurable]
  simp_rw [lintegral_poisson_count, ENNReal.coe_mul, ENNReal.coe_nnreal_eq]
  have hclip (t : ℝ) : ENNReal.ofReal (t.toNNReal : ℝ) = ENNReal.ofReal t := by
    by_cases h : 0 ≤ t
    · rw [Real.coe_toNNReal t h]
    · simp [Real.toNNReal_of_nonpos (le_of_not_ge h), ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
  simp_rw [hclip]
  rw [lintegral_const_mul _ (by fun_prop), ContinuousTimeGenealogy.lintegral_id_expMeasure (by norm_num : (0:ℝ)<1)]
  simp
  positivity

theorem watterson_mean (n : ℕ) (θ : ℝ≥0) :
    (∫ k : ℕ, (wattersonEstimator n k : ℝ) ∂siteCountLaw n θ) =
      ((θ : ℝ) * n / 2) / (tajimaA1 n : ℝ) := by
  simp only [wattersonEstimator, Rat.cast_div, Rat.cast_natCast, integral_div, mean_site_count]

theorem star_four_tip_bias (θ : ℝ≥0) :
    (∫ k : ℕ, (wattersonEstimator 4 k : ℝ) ∂siteCountLaw 4 θ) = (12/11:ℝ) * θ := by
  rw [watterson_mean]
  have ha : tajimaA1 4 = 11/6 := by
    norm_num [tajimaA1, harmonic_succ, harmonic_zero]
  rw [ha]
  push_cast
  ring

theorem four_tip_not_unbiased (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ k : ℕ, (wattersonEstimator 4 k : ℝ) ∂siteCountLaw 4 θ) ≠ (θ : ℝ) := by
  rw [star_four_tip_bias]
  have hp : 0 < (θ : ℝ) := hθ
  linarith

private theorem star_harmonic_strict (k : ℕ) :
    harmonic (k+3) < ((k:ℚ)+4)/2 := by
  induction k with
  | zero => norm_num [harmonic_succ, harmonic_zero]
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, harmonic_succ]
    push_cast
    have hd : (0:ℚ) < k+3+1 := by positivity
    have hinv : ((k:ℚ)+3+1)⁻¹ < 1/2 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hd (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℚ) k]
    linarith

theorem star_bias_all_larger {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (hθ : 0 < θ) :
    (θ : ℝ) < ∫ k : ℕ, (wattersonEstimator n k : ℝ) ∂siteCountLaw n θ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
  have hh : (tajimaA1 (k+4) : ℝ) < ((k:ℝ)+4)/2 := by
    rw [tajimaA1, show k+4-1 = k+3 by omega]
    have hc := (Rat.cast_lt (K := ℝ)).mpr (star_harmonic_strict k)
    push_cast at hc
    exact hc
  have hq : (0 : ℚ) < tajimaA1 (k+4) := harmonic_pos (by omega)
  have hp : (0 : ℝ) < (tajimaA1 (k+4) : ℝ) := by exact_mod_cast hq
  rw [watterson_mean, lt_div_iff₀ hp]
  push_cast
  nlinarith [mul_lt_mul_of_pos_left hh (show (0:ℝ) < θ from hθ)]

theorem star_two_and_three_unbiased (θ : ℝ≥0) :
    (∫ k : ℕ, (wattersonEstimator 2 k : ℝ) ∂siteCountLaw 2 θ) = θ ∧
    (∫ k : ℕ, (wattersonEstimator 3 k : ℝ) ∂siteCountLaw 3 θ) = θ := by
  have h2 : tajimaA1 2 = 1 := by norm_num [tajimaA1, harmonic_succ, harmonic_zero]
  have h3 : tajimaA1 3 = 3/2 := by norm_num [tajimaA1, harmonic_succ, harmonic_zero]
  rw [watterson_mean, watterson_mean, h2, h3]
  push_cast
  constructor <;> ring

theorem count_intensity_eq_branch_integral {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (clock : ℝ) :
    (((θ * (n : ℝ≥0) / 2) * Real.toNNReal clock : ℝ≥0) : ℝ≥0∞) =
      (θ / 2 : ℝ≥0) * (∫⁻ t, if 0 < t then (activeBranches n clock t : ℝ≥0∞) else 0) := by
  have half (u : ℝ≥0) : θ * u / 2 = (θ / 2) * u := by ring
  rw [total_length hn, half (n : ℝ≥0)]
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.ofReal, mul_assoc]

#print axioms star_bias_all_larger
#print axioms four_tip_not_unbiased
#print axioms count_intensity_eq_branch_integral
end Rhone.Statistics.StarWatterson
