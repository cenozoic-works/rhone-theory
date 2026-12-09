/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Analysis.HausdorffMoment
public import Rhone.Diffusion.WrightFisher.EntropyProduction
public import Rhone.Diffusion.WrightFisher.ExpectationDerivative
public import Rhone.Diffusion.WrightFisher.StationaryEntropy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! # Time derivative of relative entropy along regular selected Wright–Fisher densities -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory InformationTheory ProbabilityTheory Set Filter Polynomial
open scoped NNReal ENNReal Topology

private theorem ae_eq_of_polynomial_test_functions {π : Measure ℝ} [IsFiniteMeasure π]
    (hπ : ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {C : ℝ}
    (hfb : ∀ᵐ x ∂π, ‖f x‖ ≤ C) (hgb : ∀ᵐ x ∂π, ‖g x‖ ≤ C)
    (h : ∀ p : ℝ[X], (∫ x, p.eval x * f x ∂π) = ∫ x, p.eval x * g x ∂π) :
    f =ᵐ[π] g := by
  let d (k : ℝ → ℝ) (x : ℝ) := ENNReal.ofReal (C + k x)
  have hd (k : ℝ → ℝ) (hk : Measurable k) : Measurable (d k) :=
    (measurable_const.add hk).ennreal_ofReal
  have hnonneg (k : ℝ → ℝ) (hb : ∀ᵐ x ∂π, ‖k x‖ ≤ C) :
      ∀ᵐ x ∂π, 0 ≤ C + k x := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_le] at hx
    linarith [hx.1]
  have hfinite (k : ℝ → ℝ) (hk : Measurable k) (hb : ∀ᵐ x ∂π, ‖k x‖ ≤ C) :
      IsFiniteMeasure (π.withDensity (d k)) := by
    have hint : Integrable (fun x => C + k x) π := (integrable_const C).add
      (Integrable.of_bound hk.aestronglyMeasurable C hb)
    exact isFiniteMeasure_withDensity_ofReal hint.2
  let : IsFiniteMeasure (π.withDensity (d f)) := hfinite f hf hfb
  let : IsFiniteMeasure (π.withDensity (d g)) := hfinite g hg hgb
  have hsupport (k : ℝ → ℝ) : π.withDensity (d k) (Icc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous π (d k) (mem_ae_iff.1 hπ)
  have hmoment (k : ℝ → ℝ) (hk : Measurable k) (hb : ∀ᵐ x ∂π, ‖k x‖ ≤ C) (n : ℕ) :
      (∫ x, x ^ n ∂π.withDensity (d k)) =
        (∫ x, C * x ^ n ∂π) + ∫ x, x ^ n * k x ∂π := by
    rw [integral_withDensity_eq_integral_toReal_smul (hd k hk)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hbPow : ∀ᵐ x ∂π, ‖x ^ n‖ ≤ 1 := by
      filter_upwards [hπ] with x hx
      rw [norm_pow, Real.norm_of_nonneg hx.1]
      exact pow_le_one₀ hx.1 hx.2
    have hpow : Integrable (fun x : ℝ => x ^ n) π :=
      Integrable.of_bound (measurable_id.pow_const n).aestronglyMeasurable 1 hbPow
    have hkpow : Integrable (fun x => x ^ n * k x) π := by
      apply Integrable.of_bound ((measurable_id.pow_const n).mul hk).aestronglyMeasurable (1 * C)
      filter_upwards [hb, hbPow] with x hx hxp
      change ‖x ^ n * k x‖ ≤ 1 * C
      rw [norm_mul]
      exact mul_le_mul hxp hx (norm_nonneg _) zero_le_one
    rw [← integral_add (hpow.const_mul C) hkpow]
    apply integral_congr_ae
    filter_upwards [hnonneg k hb] with x hx
    change (ENNReal.ofReal (C + k x)).toReal * x ^ n = C * x ^ n + x ^ n * k x
    rw [ENNReal.toReal_ofReal hx]
    ring
  have heq : π.withDensity (d f) = π.withDensity (d g) :=
    Rhone.Analysis.HausdorffMoment.eq_of_moments_eq (hsupport f) (hsupport g) fun n => by
      rw [hmoment f hf hfb, hmoment g hg hgb]
      congr 1
      simpa only [eval_pow, eval_X] using h (X ^ n)
  have hfRN := Measure.rnDeriv_withDensity π (hd f hf)
  have hgRN := Measure.rnDeriv_withDensity π (hd g hg)
  rw [heq] at hfRN
  filter_upwards [hfRN.symm.trans hgRN, hnonneg f hfb, hnonneg g hgb] with x hEq hf0 hg0
  have hReal := congrArg ENNReal.toReal hEq
  change (ENNReal.ofReal (C + f x)).toReal = (ENNReal.ofReal (C + g x)).toReal at hReal
  rw [ENNReal.toReal_ofReal hf0, ENNReal.toReal_ofReal hg0] at hReal
  exact add_left_cancel hReal

private theorem hasDerivAt_pathMarginal_kl_of_density
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    {lo t hi : ℝ} (ht : t ∈ Ioo lo hi)
    (ρ v : ℝ → ℝ → ℝ) (hmeas : ∀ u ∈ Ioo lo hi, Measurable (ρ u)) (hv : Measurable (v t))
    {m M B : ℝ} (hm : 0 < m)
    (hbound : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      ρ u x ∈ Icc m M ∧ ‖v u x‖ ≤ B)
    (hderiv : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ρ s x) (v u x) u)
    (hmarg : ∀ u ∈ Ioo lo hi, Q.map (fun w => w u.toNNReal) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (ρ u x))) :
    HasDerivAt (fun u : ℝ => (klDiv (Q.map (fun w => w u.toNNReal))
      (wrightMeasureSel sigma theta1 theta2)).toReal)
      (∫ x, Real.log (ρ t x) * v t x ∂wrightMeasureSel sigma theta1 theta2) t := by
  let π := wrightMeasureSel sigma theta1 theta2
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  let : IsProbabilityMeasure Q := hQ.1
  have hπ : ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  have hI : ∀ᶠ u in 𝓝 t, u ∈ Ioo lo hi := Ioo_mem_nhds ht.1 ht.2
  have logCont : ContinuousOn Real.log (Icc m M) := fun x hx =>
    (Real.continuousAt_log (hm.trans_le hx.1).ne').continuousWithinAt
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn logCont
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_klFun.continuousOn (s := Icc m M))
  have hEq (u : ℝ) (hu : u ∈ Ioo lo hi) :
      (klDiv (Q.map (fun w => w u.toNNReal)) π).toReal = ∫ x, klFun (ρ u x) ∂π := by
    let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ u x)
    have hd : Measurable d := (hmeas u hu).ennreal_ofReal
    have hmap : Q.map (fun w => w u.toNNReal) = π.withDensity d := hmarg u hu
    have hac : Q.map (fun w => w u.toNNReal) ≪ π :=
      hmap ▸ withDensity_absolutelyContinuous π d
    rw [toReal_klDiv_eq_integral_klFun hac]
    apply integral_congr_ae
    have hRN : (Q.map (fun w => w u.toNNReal)).rnDeriv π =ᵐ[π] d := by
      rw [hmap]
      exact Measure.rnDeriv_withDensity π hd
    filter_upwards [hRN, hπ] with x hxRN hx
    have hp : 0 ≤ ρ u x := hm.le.trans (hbound u hu x hx).1.1
    rw [hxRN]
    exact congrArg klFun (ENNReal.toReal_ofReal hp)
  have him : Integrable (fun x => klFun (ρ t x)) π := by
    apply Integrable.of_bound (measurable_klFun.comp (hmeas t ht)).aestronglyMeasurable K
    filter_upwards [hπ] with x hx
    exact hK _ (hbound t ht x hx).1
  have hderivIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := π) (F := fun u x => klFun (ρ u x)) (F' := fun u x => Real.log (ρ u x) * v u x)
    (bound := fun _ => L * B) hI
    (hI.mono (fun u hu => (measurable_klFun.comp (hmeas u hu)).aestronglyMeasurable))
    him ((Real.measurable_log.comp (hmeas t ht)).mul hv).aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · exact hderivIntegral.congr_of_eventuallyEq (hI.mono (fun u hu => hEq u hu))
  · filter_upwards [hπ] with x hx u hu
    rw [norm_mul]
    have hL' := hL _ (hbound u hu x hx).1
    exact mul_le_mul hL' (hbound u hu x hx).2 (norm_nonneg _) ((norm_nonneg _).trans hL')
  · filter_upwards [hπ] with x hx u hu
    exact (hasDerivAt_klFun (hm.trans_le (hbound u hu x hx).1.1).ne').comp u
      (hderiv u hu x hx)

theorem IsWrightFisherSelectionMutationInitialLaw.hasDerivAt_relativeEntropy_of_density_velocity
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    {lo t hi : ℝ} (ht : t ∈ Ioo lo hi)
    (ρ v : ℝ → ℝ → ℝ) (hmeas : ∀ u ∈ Ioo lo hi, Measurable (ρ u)) (hv : Measurable (v t))
    {m M B : ℝ} (hm : 0 < m)
    (hbound : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      ρ u x ∈ Icc m M ∧ ‖v u x‖ ≤ B)
    (hderiv : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ρ s x) (v u x) u)
    (hmarg : ∀ u ∈ Ioo lo hi, Q.map (fun w => w u.toNNReal) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (ρ u x)))
    (p : ℝ[X]) (hpolynomial : ∀ x ∈ Icc (0 : ℝ) 1, ρ t x = p.eval x)
    (hvelocity : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2, v t x =
      wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) x) :
    HasDerivAt (fun u : ℝ => (klDiv (Q.map (fun w => w u.toNNReal))
      (wrightMeasureSel sigma theta1 theta2)).toReal)
      (-(1 / 2 : ℝ) * ∫ x, x * (1 - x) * p.derivative.eval x ^ 2 / p.eval x
        ∂wrightMeasureSel sigma theta1 theta2) t := by
  apply (hasDerivAt_pathMarginal_kl_of_density h1 h2 hQ ht ρ v hmeas hv hm
    hbound hderiv hmarg).congr_deriv
  rw [← integral_log_mul_selected_generator sigma h1 h2 p]
  · have hπ : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2, x ∈ Icc (0 : ℝ) 1 :=
      mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
    apply integral_congr_ae
    filter_upwards [hπ, hvelocity] with x hx hvel
    rw [hpolynomial x hx, hvel]
  · intro x hx
    rw [← hpolynomial x hx]
    exact hm.trans_le (hbound t ht x hx).1.1

theorem IsWrightFisherSelectionMutationInitialLaw.hasDerivAt_relativeEntropy_of_contDiff_density
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    {lo t hi : ℝ} (ht : t ∈ Ioo lo hi) (ht0 : 0 < t)
    (ρ v : ℝ → ℝ → ℝ) (hmeas : ∀ u ∈ Ioo lo hi, Measurable (ρ u)) (hv : Measurable (v t))
    {m M B : ℝ} (hm : 0 < m)
    (hbound : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      ρ u x ∈ Icc m M ∧ ‖v u x‖ ≤ B)
    (hderiv : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ρ s x) (v u x) u)
    (hmarg : ∀ u ∈ Ioo lo hi, Q.map (fun w => w u.toNNReal) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (ρ u x)))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hdensity : ∀ x ∈ Icc (0 : ℝ) 1, ρ t x = g x) :
    HasDerivAt (fun u : ℝ => (klDiv (Q.map (fun w => w u.toNNReal))
      (wrightMeasureSel sigma theta1 theta2)).toReal)
      (-(1 / 2 : ℝ) * ∫ x, x * (1 - x) * deriv g x ^ 2 / g x
        ∂wrightMeasureSel sigma theta1 theta2) t := by
  let π := wrightMeasureSel sigma theta1 theta2
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hπ : ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  have hI : ∀ᶠ u in 𝓝 t, u ∈ Ioo lo hi := Ioo_mem_nhds ht.1 ht.2
  let G (q : ℝ[X]) := wfSelectionMutationGenerator sigma theta1 theta2 (fun z => q.eval z)
  have hG (q : ℝ[X]) : Continuous (G q) := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => q.eval z) x)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  have hObs (f : ℝ → ℝ) (hf : Continuous f) (u : ℝ) (hu : u ∈ Ioo lo hi) :
      (∫ w, f (w u.toNNReal) ∂Q) = ∫ x, ρ u x * f x ∂π := by
    rw [← integral_map (ContinuousMap.measurable_eval _).aemeasurable hf.aestronglyMeasurable,
      hmarg u hu, integral_withDensity_eq_integral_toReal_smul (hmeas u hu).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hπ] with x hx
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hm.le.trans (hbound u hu x hx).1.1)]
  have hlinDer (f : ℝ → ℝ) (hf : Continuous f) :
      HasDerivAt (fun u : ℝ => ∫ w, f (w u.toNNReal) ∂Q)
        (∫ x, v t x * f x ∂π) t := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (0 : ℝ) 1))
    have hint : Integrable (fun x => ρ t x * f x) π := by
      apply Integrable.of_bound ((hmeas t ht).mul hf.measurable).aestronglyMeasurable (M * C)
      filter_upwards [hπ] with x hx
      have hρ := (hbound t ht x hx).1
      change ‖ρ t x * f x‖ ≤ M * C
      rw [norm_mul, Real.norm_of_nonneg (hm.le.trans hρ.1)]
      exact mul_le_mul hρ.2 (hC x hx) (norm_nonneg _) (hm.le.trans (hρ.1.trans hρ.2))
    have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π)
      (F := fun u x => ρ u x * f x) (F' := fun u x => v u x * f x)
      (bound := fun _ => B * C) hI
      (hI.mono (fun u hu => ((hmeas u hu).mul hf.measurable).aestronglyMeasurable))
      hint (hv.mul hf.measurable).aestronglyMeasurable ?_ (integrable_const _) ?_).2
    · exact hD.congr_of_eventuallyEq (hI.mono (fun u hu => hObs f hf u hu))
    · filter_upwards [hπ] with x hx u hu
      rw [norm_mul]
      have hB := (hbound u hu x hx).2
      exact mul_le_mul hB (hC x hx) (norm_nonneg _) ((norm_nonneg _).trans hB)
    · filter_upwards [hπ] with x hx u hu
      exact (hderiv u hu x hx).mul_const (f x)
  let Lg := wfSelectionMutationGenerator sigma theta1 theta2 g
  have hLg : Continuous Lg := by
    have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have := hgd.continuous_deriv_one
    have := hgd.continuous
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2 g x)
    simp only [wfSelectionMutationGenerator, wfGenerator]
    fun_prop
  have htest (q : ℝ[X]) :
      (∫ x, q.eval x * v t x ∂π) = ∫ x, q.eval x * Lg x ∂π := by
    calc
      (∫ x, q.eval x * v t x ∂π) = ∫ x, v t x * q.eval x ∂π := by
        simp only [mul_comm]
      _ = ∫ w, G q (w t.toNNReal) ∂Q :=
        (hlinDer (fun x => q.eval x) q.continuous).unique
          (hQ.hasDerivAt_polynomial_expectation q ht0)
      _ = ∫ x, ρ t x * G q x ∂π := hObs (G q) (hG q) t ht
      _ = ∫ x, g x * G q x ∂π :=
        integral_congr_ae (hπ.mono fun x hx => congrArg (· * G q x) (hdensity x hx))
      _ = ∫ x, q.eval x * Lg x ∂π :=
        calc
          (∫ x, g x * G q x ∂π) =
              -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * deriv g x * q.derivative.eval x ∂π :=
            integral_mul_selected_generator_polynomial_dirichlet sigma h1 h2 q
              (hg.continuous_deriv (by norm_num)).continuousOn
              (fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt)
          _ = -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * q.derivative.eval x * deriv g x ∂π := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = ∫ x, q.eval x * Lg x ∂π :=
            (integral_mul_selected_generator_contDiff_dirichlet sigma h1 h2
              q.derivative.continuous.continuousOn (fun x _ => q.hasDerivAt x) hg).symm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hLg.continuousOn (s := Icc (0 : ℝ) 1))
  have hvelocity : v t =ᵐ[π] Lg :=
    ae_eq_of_polynomial_test_functions hπ hv hLg.measurable
      (hπ.mono fun x hx => (hbound t ht x hx).2.trans (le_max_left B C))
      (hπ.mono fun x hx => (hC x hx).trans (le_max_right B C)) htest
  apply (hasDerivAt_pathMarginal_kl_of_density h1 h2 hQ ht ρ v hmeas hv hm
    hbound hderiv hmarg).congr_deriv
  rw [← integral_log_mul_selected_generator_contDiff sigma h1 h2 hg]
  · apply integral_congr_ae
    filter_upwards [hπ, hvelocity] with x hx hvx
    rw [hdensity x hx, hvx]
  · intro x hx
    rw [← hdensity x hx]
    exact hm.trans_le (hbound t ht x hx).1.1

theorem IsWrightFisherSelectionMutationInitialLaw.hasDerivAt_relativeEntropy_of_polynomial_density
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    {lo t hi : ℝ} (ht : t ∈ Ioo lo hi) (ht0 : 0 < t)
    (ρ v : ℝ → ℝ → ℝ) (hmeas : ∀ u ∈ Ioo lo hi, Measurable (ρ u)) (hv : Measurable (v t))
    {m M B : ℝ} (hm : 0 < m)
    (hbound : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      ρ u x ∈ Icc m M ∧ ‖v u x‖ ≤ B)
    (hderiv : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ρ s x) (v u x) u)
    (hmarg : ∀ u ∈ Ioo lo hi, Q.map (fun w => w u.toNNReal) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (ρ u x)))
    (p : ℝ[X]) (hpolynomial : ∀ x ∈ Icc (0 : ℝ) 1, ρ t x = p.eval x) :
    HasDerivAt (fun u : ℝ => (klDiv (Q.map (fun w => w u.toNNReal))
      (wrightMeasureSel sigma theta1 theta2)).toReal)
      (-(1 / 2 : ℝ) * ∫ x, x * (1 - x) * p.derivative.eval x ^ 2 / p.eval x
        ∂wrightMeasureSel sigma theta1 theta2) t := by
  have hp : ContDiff ℝ 2 (fun x : ℝ => p.eval x) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 2
  simpa only [Polynomial.deriv] using
    hQ.hasDerivAt_relativeEntropy_of_contDiff_density h1 h2 ht ht0 ρ v hmeas hv hm
      hbound hderiv hmarg hp hpolynomial

end Rhone.Diffusion
