/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.WeakPathDomination

/-! # Uniform testing limits on one weakly selected Wright–Fisher trajectory -/

@[expose] public section
namespace Rhone.Statistics

open MeasureTheory Filter Topology Set Rhone.MarkovChain
open scoped ENNReal

private theorem rejection_integral_le {A : Type*} [MeasurableSpace A]
    (P Q : Measure A) [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 ≤ c)
    (h : P ≤ ENNReal.ofReal c • Q) (reject : A → ℝ)
    (hm : Measurable reject) (hb : ∀ a, reject a ∈ Icc 0 1) :
    (∫ a, reject a ∂P) ≤ c*(∫ a, reject a ∂Q) := by
  have hint : Integrable reject Q := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb a).1] using (hb a).2)
  have hpower := integral_mono_measure h (ae_of_all _ fun a => (hb a).1)
    (hint.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul] using hpower

theorem testing_errors_of_domination {A : Type*} [MeasurableSpace A]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : ℝ} (hc : 1 ≤ c) (h : P ≤ ENNReal.ofReal c • Q) (reject : A → ℝ)
    (hm : Measurable reject) (hb : ∀ a, reject a ∈ Icc 0 1) :
    1/c ≤ (∫ a, reject a ∂Q) + (∫ a, 1-reject a ∂P) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hint (μ : Measure A) [IsProbabilityMeasure μ] : Integrable reject μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun a => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hb a).1] using (hb a).2)
  have hpower := rejection_integral_le P Q hc0.le h reject hm hb
  have hmiss : 0 ≤ ∫ a, 1-reject a ∂P := integral_nonneg (fun a => sub_nonneg.mpr (hb a).2)
  have htotal : (∫ a, 1-reject a ∂P) = 1 - ∫ a, reject a ∂P := by
    rw [integral_sub (integrable_const _) (hint P)]
    simp
  apply (div_le_iff₀ hc0).mpr
  nlinarith only [hpower,htotal,mul_nonneg (sub_nonneg.mpr hc) hmiss]

theorem wfWeak_single_trajectory_testing_bound {A : Type*} [MeasurableSpace A]
    (N : ℕ) (σ : ℝ) (i : Fin (N+1)) (observe : (ℕ → Fin (N+1)) → A) (ho : Measurable observe)
    (reject : A → ℝ) (hr : Measurable reject) (hb : ∀ a, reject a ∈ Icc 0 1) :
    Real.exp (-|σ|) ≤
      (∫ a, reject a ∂((wfChain N).pathLaw i).map observe) +
      (∫ a, 1-reject a ∂((wfSelectedChain N (σ/N)).pathLaw i).map observe) := by
  let : IsProbabilityMeasure (((wfChain N).pathLaw i).map observe) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (((wfSelectedChain N (σ/N)).pathLaw i).map observe) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  have h := testing_errors_of_domination _ _ (Real.one_le_exp (abs_nonneg σ))
    (wfWeak_pathLaw_map_le N σ i observe ho) reject hr hb
  simpa only [Real.exp_neg,one_div] using h

theorem wfWeak_power_le_size_from_start {A : Type*} [MeasurableSpace A] {N : ℕ} (hN : 0 < N)
    (σ : ℝ) (i : Fin (N+1)) (observe : (ℕ → Fin (N+1)) → A) (ho : Measurable observe)
    (reject : A → ℝ) (hr : Measurable reject) (hb : ∀ a, reject a ∈ Icc 0 1) :
    (∫ a, reject a ∂((wfSelectedChain N (σ/N)).pathLaw i).map observe) ≤
      Real.exp (max σ 0-σ*wfGridShare i) * (∫ a, reject a ∂((wfChain N).pathLaw i).map observe) := by
  let : IsProbabilityMeasure (((wfChain N).pathLaw i).map observe) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  apply rejection_integral_le _ _ (Real.exp_pos _).le _ reject hr hb
  rw [← Measure.map_smul _ ho.aemeasurable]
  exact Measure.map_mono (wfWeak_pathLaw_le_from_start hN σ i) ho

end Rhone.Statistics
