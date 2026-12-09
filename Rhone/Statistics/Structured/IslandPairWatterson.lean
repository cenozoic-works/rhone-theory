/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.IslandPairExpected
public import Rhone.Probability.FinitePoissonCounts
public import Rhone.Statistics.Watterson

/-! # Watterson's two-tip statistic under island sampling -/

@[expose] public section
namespace Rhone.Statistics.IslandPairWatterson

open MeasureTheory ProbabilityTheory Rhone.Coalescent.IslandPair
open scoped NNReal ENNReal

abbrev Path (d : ℕ) := (ℕ → State d) × (ℕ → ℝ)

noncomputable def pairTime (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (p : Path d) : ℝ≥0∞ :=
  (chain d m c hm.le hc.le).timeBefore {none} p

theorem measurable_pairTime (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c) :
    Measurable (pairTime d m c hm hc) := by
  unfold pairTime Rhone.MarkovChain.RateChain.timeBefore Rhone.MarkovChain.RateChain.costBefore
  apply Measurable.tsum
  intro k
  have hs : Measurable (fun p : Path d => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have ht : Measurable (fun p : Path d => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  refine Measurable.ite (hs (MeasurableSet.of_discrete)) measurable_const ?_
  simp only [one_mul, Rhone.MarkovChain.RateChain.holdTime]
  have hr : Measurable (chain d m c hm.le hc.le).rate := Measurable.of_discrete
  exact (ht.div (hr.comp hs)).ennreal_ofReal

noncomputable def segregatingKernel (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (μ : ℝ≥0) : Kernel (Path d) ℕ where
  toFun p := poissonMeasure (2 * μ * (pairTime d m c hm hc p).toNNReal)
  measurable' := Rhone.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul (measurable_pairTime d m c hm hc).ennreal_toNNReal)

instance (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0) :
    IsMarkovKernel (segregatingKernel d m c hm hc μ) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

noncomputable def markedLaw (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (μ : ℝ≥0) (a b : Fin d) : Measure (Path d × ℕ) :=
  (chain d m c hm.le hc.le).jumpHoldLaw (some (a,b)) ⊗ₘ segregatingKernel d m c hm hc μ

instance (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0) (a b : Fin d) :
    IsProbabilityMeasure (markedLaw d m c hm hc μ a b) := by
  unfold markedLaw
  infer_instance

private theorem meanTime_nonneg (d : ℕ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (a b : Fin d) : 0 ≤ meanTime d m c (some (a,b)) := by
  by_cases hab : a = b
  · simp [meanTime, sameTime, hab, div_nonneg (Nat.cast_nonneg _) hc.le]
  · simp [meanTime, differentTime, sameTime, hab]
    positivity

theorem integral_segregating (d : ℕ) (hd : 2 ≤ d) (m c : ℝ)
    (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0) (a b : Fin d) :
    (∫ z : Path d × ℕ, (z.2 : ℝ) ∂markedLaw d m c hm hc μ a b) =
      2 * (μ : ℝ) * meanTime d m c (some (a,b)) := by
  let ρ := (chain d m c hm.le hc.le).jumpHoldLaw (some (a,b))
  let T := pairTime d m c hm hc
  have hT : Measurable T := measurable_pairTime d m c hm hc
  have hE : (∫⁻ p, T p ∂ρ) = ENNReal.ofReal (meanTime d m c (some (a,b))) :=
    lintegral_timeBefore d hd m c hm hc (some (a,b))
  have hfinite : (∫⁻ p, T p ∂ρ) ≠ ⊤ := by rw [hE]; exact ENNReal.ofReal_ne_top
  have hti : Integrable (fun p => (T p).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable hfinite
  have hkernel (p : Path d) :
      (∫ n : ℕ, (n : ℝ) ∂segregatingKernel d m c hm hc μ p) =
        2 * (μ : ℝ) * (T p).toReal := by
    rw [show segregatingKernel d m c hm hc μ p =
      poissonMeasure (2 * μ * (T p).toNNReal) from rfl, Rhone.Probability.poisson_integral_count]
    simp [ENNReal.coe_toNNReal_eq_toReal]
  have hi : Integrable (fun z : Path d × ℕ => (z.2 : ℝ)) (markedLaw d m c hm hc μ a b) := by
    change Integrable _ (ρ ⊗ₘ segregatingKernel d m c hm hc μ)
    apply (Measure.integrable_compProd_iff (by fun_prop)).mpr
    refine ⟨Filter.Eventually.of_forall fun p => Rhone.Probability.poisson_integrable_count _, ?_⟩
    simp_rw [Real.norm_natCast, hkernel]
    exact hti.const_mul _
  unfold markedLaw at hi ⊢
  rw [Measure.integral_compProd hi]
  simp_rw [hkernel]
  change (∫ p, 2 * (μ : ℝ) * (T p).toReal ∂ρ) = _
  rw [integral_const_mul, integral_toReal hT.aemeasurable (ae_lt_top hT hfinite), hE,
    ENNReal.toReal_ofReal (meanTime_nonneg d m c hm hc a b)]

def pairEstimator (s : ℕ) : ℝ := (wattersonEstimator 2 (s : ℚ) : ℝ)

theorem pairEstimator_eq (s : ℕ) : pairEstimator s = s := by
  norm_num [pairEstimator, wattersonEstimator, tajimaA1, harmonic]

theorem same_deme_mean (d : ℕ) (hd : 2 ≤ d) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (μ : ℝ≥0) (a : Fin d) :
    (∫ z : Path d × ℕ, pairEstimator z.2 ∂markedLaw d m c hm hc μ a a) =
      2 * (μ : ℝ) * (d / c) := by
  simp_rw [pairEstimator_eq]
  rw [integral_segregating d hd m c hm hc, meanTime_eq_expectedTime d hd m c hm hc,
    expectedTime_same d hd m c hm hc]

theorem different_deme_mean (d : ℕ) (hd : 2 ≤ d) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (μ : ℝ≥0) (a b : Fin d) (hab : a ≠ b) :
    (∫ z : Path d × ℕ, pairEstimator z.2 ∂markedLaw d m c hm hc μ a b) =
      2 * (μ : ℝ) * (d / c + (d - 1 : ℕ) / (2 * m)) := by
  simp_rw [pairEstimator_eq]
  rw [integral_segregating d hd m c hm hc, meanTime_eq_expectedTime d hd m c hm hc,
    expectedTime_different d hd m c hm hc a b hab]

theorem no_design_independent_theta :
    ¬ ∃ θ : ℝ, ∀ a b : Fin 2,
      (∫ z : Path 2 × ℕ, pairEstimator z.2
        ∂markedLaw 2 1 1 (by norm_num) (by norm_num) 1 a b) = θ := by
  rintro ⟨θ, h⟩
  have hs := same_deme_mean 2 (by omega) 1 1 (by norm_num) (by norm_num) 1 0
  have hd := different_deme_mean 2 (by omega) 1 1 (by norm_num) (by norm_num) 1 0 1
    (by decide)
  rw [h] at hs hd
  norm_num at hs hd
  linarith

theorem deme_units_same_deme (γ : ℝ) (hγ : 0 < γ) (θ : ℝ≥0) (a : Fin 2) :
    (∫ z : Path 2 × ℕ, pairEstimator z.2
      ∂markedLaw 2 (γ / 2) 1 (by positivity) (by norm_num) (θ / 2) a a) = 2 * (θ : ℝ) := by
  rw [same_deme_mean 2 (by omega)]
  push_cast
  ring

theorem deme_units_split (γ : ℝ) (hγ : 0 < γ) (θ : ℝ≥0)
    (a b : Fin 2) (hab : a ≠ b) :
    (∫ z : Path 2 × ℕ, pairEstimator z.2
      ∂markedLaw 2 (γ / 2) 1 (by positivity) (by norm_num) (θ / 2) a b) =
      (θ : ℝ) * (2 + 1 / γ) := by
  rw [different_deme_mean 2 (by omega) _ _ _ _ _ a b hab]
  push_cast
  norm_num
  ring_nf
  simp

theorem deme_units_counterexample :
    (∫ z : Path 2 × ℕ, pairEstimator z.2
      ∂markedLaw 2 (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 0) ≠ 1 := by
  rw [deme_units_same_deme 1 (by norm_num) 1]
  norm_num

end Rhone.Statistics.IslandPairWatterson
