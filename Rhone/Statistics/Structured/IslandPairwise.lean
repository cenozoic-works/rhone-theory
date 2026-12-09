/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.IslandPairAllelicIdentity
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Infinite-sites pairwise differences under structured island sampling -/

@[expose] public section
namespace Rhone.Statistics.IslandPairwise

open MeasureTheory ProbabilityTheory Rhone.Coalescent.IslandPair
open Rhone.Statistics.IslandPairWatterson Rhone.Statistics.IslandPairAllelicIdentity
open scoped BigOperators ENNReal NNReal

abbrev MarkSites (counts : ℕ × ℕ) := Fin counts.1 ⊕ Fin counts.2

def derivedAt {counts : ℕ × ℕ} (tip : Fin 2) : MarkSites counts → Bool
  | .inl _ => decide (tip = 0)
  | .inr _ => decide (tip = 1)

def pairwiseDifferences (counts : ℕ × ℕ) : ℕ :=
  ∑ site : MarkSites counts, if derivedAt 0 site ≠ derivedAt 1 site then 1 else 0

theorem pairwiseDifferences_eq_add (counts : ℕ × ℕ) :
    pairwiseDifferences counts = counts.1 + counts.2 := by
  simp [pairwiseDifferences, derivedAt, Fintype.sum_sum_type]

private theorem conditional_sum_law (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0)
    (p : Path 2) :
    (((branchKernel m c hm hc μ).prod (branchKernel m c hm hc μ)) p).map
        pairwiseDifferences = segregatingKernel 2 m c hm hc μ p := by
  rw [Kernel.prod_apply]
  rw [show pairwiseDifferences = (fun z : ℕ × ℕ => z.1 + z.2) from
    funext pairwiseDifferences_eq_add]
  change ((poissonMeasure _).prod (poissonMeasure _)).map
      (fun z : ℕ × ℕ => z.1 + z.2) = poissonMeasure _
  calc
    _ = poissonMeasure (μ * (pairTime 2 m c hm hc p).toNNReal +
        μ * (pairTime 2 m c hm hc p).toNNReal) := poissonMeasure_conv_poissonMeasure _ _
    _ = _ := by rw [← two_mul, mul_assoc]

theorem mean_pairwiseDifferences (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0)
    (a b : Fin 2) :
    (∫ z : Path 2 × (ℕ × ℕ), (pairwiseDifferences z.2 : ℝ)
        ∂markedPairLaw m c hm hc μ a b) =
      2 * (μ : ℝ) * meanTime 2 m c (some (a,b)) := by
  let ρ := (chain 2 m c hm.le hc.le).jumpHoldLaw (some (a,b))
  let T := pairTime 2 m c hm hc
  let K := (branchKernel m c hm hc μ).prod (branchKernel m c hm hc μ)
  have ht : Measurable T := measurable_pairTime 2 m c hm hc
  have hne : (∫⁻ p, T p ∂ρ) ≠ ⊤ := by
    change (∫⁻ p, (chain 2 m c hm.le hc.le).timeBefore {none} p ∂ρ) ≠ ⊤
    rw [lintegral_timeBefore 2 (by omega) m c hm hc]
    exact ENNReal.ofReal_ne_top
  have hT : Integrable (fun p => (T p).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top ht.aemeasurable hne
  have hmapped (p : Path 2) :
      ∫ z, (pairwiseDifferences z : ℝ) ∂K p =
        2 * (μ : ℝ) * (T p).toReal := by
    rw [← integral_map (Measurable.of_discrete (f := pairwiseDifferences)).aemeasurable
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).aestronglyMeasurable,
      conditional_sum_law m c hm hc μ]
    change ∫ n : ℕ, (n : ℝ) ∂poissonMeasure _ = _
    rw [Rhone.Probability.poisson_integral_count]
    simp [T, ENNReal.coe_toNNReal_eq_toReal]
  have hi : Integrable (fun z : Path 2 × (ℕ × ℕ) => (pairwiseDifferences z.2 : ℝ))
      (ρ ⊗ₘ K) := by
    have hobs : Measurable (fun z : Path 2 × (ℕ × ℕ) => (pairwiseDifferences z.2 : ℝ)) :=
      (Measurable.of_discrete (f := fun z : ℕ × ℕ => (pairwiseDifferences z : ℝ))).comp
        measurable_snd
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · have h := Rhone.Probability.poisson_integrable_count
        (2 * μ * (T p).toNNReal)
      change Integrable (fun n : ℕ => (n : ℝ)) (segregatingKernel 2 m c hm hc μ p) at h
      rw [← conditional_sum_law m c hm hc μ p] at h
      exact h.comp_measurable Measurable.of_discrete
    · simp_rw [Real.norm_natCast, hmapped]
      exact hT.const_mul _
  change (∫ z : Path 2 × (ℕ × ℕ), (pairwiseDifferences z.2 : ℝ) ∂(ρ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi]
  simp_rw [hmapped]
  rw [integral_const_mul, integral_toReal ht.aemeasurable (ae_lt_top ht hne)]
  change 2 * (μ : ℝ) * (∫⁻ p, (chain 2 m c hm.le hc.le).timeBefore {none} p ∂ρ).toReal = _
  rw [lintegral_timeBefore 2 (by omega) m c hm hc]
  have hn : 0 ≤ meanTime 2 m c (some (a,b)) := by
    by_cases hab : a = b <;> simp [meanTime, sameTime, differentTime, hab] <;> positivity
  rw [ENNReal.toReal_ofReal hn]

theorem deme_units_same (γ : ℝ) (hγ : 0 < γ) (θ : ℝ≥0) (a : Fin 2) :
    (∫ z : Path 2 × (ℕ × ℕ), (pairwiseDifferences z.2 : ℝ)
        ∂markedPairLaw (γ / 2) 1 (by positivity) (by norm_num) (θ / 2) a a) =
      2 * (θ : ℝ) := by
  have hm : 0 < γ / 2 := by positivity
  have hc : (0 : ℝ) < 1 := by norm_num
  rw [mean_pairwiseDifferences, meanTime_eq_expectedTime 2 (by omega) _ _ hm hc,
    expectedTime_same 2 (by omega) _ _ hm hc]
  push_cast
  ring

theorem deme_units_split (γ : ℝ) (hγ : 0 < γ) (θ : ℝ≥0) (a b : Fin 2) (hab : a ≠ b) :
    (∫ z : Path 2 × (ℕ × ℕ), (pairwiseDifferences z.2 : ℝ)
        ∂markedPairLaw (γ / 2) 1 (by positivity) (by norm_num) (θ / 2) a b) =
      (θ : ℝ) * (2 + 1 / γ) := by
  have hm : 0 < γ / 2 := by positivity
  have hc : (0 : ℝ) < 1 := by norm_num
  rw [mean_pairwiseDifferences, meanTime_eq_expectedTime 2 (by omega) _ _ hm hc,
    expectedTime_different 2 (by omega) _ _ hm hc _ _ hab]
  push_cast
  norm_num
  ring_nf
  simp

theorem pairwise_deme_units_counterexample :
    (∫ z : Path 2 × (ℕ × ℕ), (pairwiseDifferences z.2 : ℝ)
        ∂markedPairLaw (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 0) ≠ 1 := by
  rw [deme_units_same 1 (by norm_num) 1]
  norm_num

end Rhone.Statistics.IslandPairwise
