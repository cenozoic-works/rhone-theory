/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.KimuraScaleGeometry
public import Rhone.Diffusion.WrightFisher.Selection.BoundaryAbsorption
public import Rhone.Diffusion.WrightFisher.Selection.FiniteAbsorption
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Selected Wright–Fisher first-hit fixation probability

Source: durrett2008, “Theorem 7.7”; durrett2008, “Example 7.11”; durrett2008, “Example 7.12”;
durrett2008, eq. (7.20)–(7.21), pp. 263–265. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Polynomial Probability
open scoped NNReal BoundedContinuousFunction

theorem first_one_before_zero_probability_of_harmonic_scale
    {b : ℝ → ℝ} (hb : Continuous b) {H : ℝ → ℝ} (hc2 : ContDiff ℝ 2 H)
    (H0 : H 0 = 0) (H1 : H 1 = 1)
    (hrange : ∀ {z : ℝ}, z ∈ Icc 0 1 → H z ∈ Icc 0 1)
    (hgen : ∀ z, wfDriftGenerator b H z = 0)
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsMartingaleSolution (wfDriftGenerator b) polynomialFunctions (Icc 0 1) x P)
    (habs : ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1))
    (hhit : ∀ᵐ w ∂P, ∃ t : ℝ≥0, w t = 0 ∨ w t = 1) :
    P {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} =
      ENNReal.ofReal (H x) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let F : Set C(ℝ≥0, ℝ) := wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero
  have hbound (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
      ‖H (clampUnit (w t))‖ ≤ 1 := by
    have hh := hrange (clampUnit_mem (w t))
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact hh.2
  have hint (t : ℝ≥0) : Integrable
      (fun w : C(ℝ≥0, ℝ) => H (clampUnit (w t))) P :=
    (integrable_const (1 : ℝ)).mono'
      (hc2.continuous.comp
        (continuous_clampUnit.comp (continuous_eval_const t))).aestronglyMeasurable
      (Eventually.of_forall (hbound t))
  have hraw (t : ℝ≥0) : Integrable
      (fun w : C(ℝ≥0, ℝ) => H (w t)) P :=
    (hint t).congr (hP.mem.mono fun w hw => by simp only [clampUnit_of_mem (hw t)])
  have hmean (t : ℝ≥0) :
      (∫ w, H (clampUnit (w t)) ∂P) = H x := by
    have hm := hP.wfDrift_martingale_contDiff hb hc2
      0 t (show (0 : ℝ≥0) ≤ t from bot_le) 0 Fin.elim0 (fun j => j.elim0)
      (BoundedContinuousFunction.const _ 1)
    simp only [hgen, intervalIntegral.integral_zero, sub_zero,
      BoundedContinuousFunction.const_apply, mul_one] at hm
    rw [integral_sub (hraw t) (hraw 0)] at hm
    have hstart : (∫ w, H (w (0 : ℝ≥0)) ∂P) =
        H x := by
      rw [integral_congr_ae (hP.start.mono fun w hw => congrArg H hw)]
      simp
    rw [integral_congr_ae (g := fun w => H (w t))
      (hP.mem.mono fun w hw => by simp only [clampUnit_of_mem (hw t)])]
    linarith
  have hlimit : ∀ᵐ w ∂P,
      Tendsto (fun n : ℕ => H (clampUnit (w (n : ℝ≥0))))
      atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [habs, hhit] with w hab hhit
    have heventually (t : ℝ≥0) (c : ℝ) (hconst : ∀ u, t ≤ u → w u = c) :
        ∀ᶠ n : ℕ in atTop, w (n : ℝ≥0) = c := by
      filter_upwards [eventually_ge_atTop ⌈(t : ℝ)⌉₊] with n hn
      apply hconst
      have hn' : (⌈(t : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact_mod_cast (Nat.le_ceil (t : ℝ)).trans hn'
    by_cases hwF : w ∈ F
    · obtain ⟨t, ht, _⟩ := (show ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0 from hwF)
      have hev := heventually t 1 (fun u htu => hab.2 t u htu ht)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      simp only [hn, Set.indicator_of_mem hwF,
        clampUnit_of_mem (show (1 : ℝ) ∈ Icc 0 1 by norm_num), H1]
    · obtain ⟨t, ht | ht⟩ := hhit
      · have hev := heventually t 0 (fun u htu => hab.1 t u htu ht)
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with n hn
        simp only [hn, Set.indicator_of_notMem hwF,
          clampUnit_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num), H0]
      · exfalso
        apply hwF
        refine ⟨t, ht, ?_⟩
        intro u hut hu
        have hz := hab.1 u t hut hu
        linarith
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hc2.continuous.comp
      (continuous_clampUnit.comp (continuous_eval_const (n : ℝ≥0)))).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n => Eventually.of_forall (hbound (n : ℝ≥0))) hlimit
  have heq : (∫ w, F.indicator (fun _ => (1 : ℝ)) w ∂P) = H x := by
    apply tendsto_nhds_unique hlim
    change Tendsto (fun n : ℕ => ∫ w, H (clampUnit (w (n : ℝ≥0))) ∂P)
      atTop (𝓝 (H x))
    simpa only [hmean] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => H x) atTop (𝓝 (H x)))
  have hreal : (P F).toReal = H x := by
    simpa [integral_indicator hF, Measure.real, hF] using heq
  change P F = ENNReal.ofReal (H x)
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top P F)]

/-- Source: durrett2008, “Theorem 7.7”; durrett2008, “Example 7.11”; durrett2008, “Example 7.12”;
durrett2008, eq. (7.20)–(7.21), pp. 263–265. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.first_one_before_zero_probability
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    P {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} =
      ENNReal.ofReal (kimuraFixationFn sigma x) := by
  obtain ⟨hc2, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry sigma
  have hrange {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      kimuraFixationFn sigma z ∈ Icc (0 : ℝ) 1 := by
    have hg := hgeo z hz
    constructor
    · exact (mul_nonneg hm.le hz.1).trans hg.2.2.1
    · have hl := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
      linarith [hg.2.2.2.2.1]
  exact first_one_before_zero_probability_of_harmonic_scale
    (b := fun z => sigma * z * (1 - z)) (by fun_prop) hc2 (kimuraFixationFn_zero _)
    (kimuraFixationFn_one _) hrange
    (fun z => by simpa only [wfDriftGenerator, wfGeneratorSel, mul_assoc] using
      wfGeneratorSel_kimuraFixationFn sigma z)
    hP.toGenicDrift
    hP.boundary_absorbing_ae hP.boundary_hit_ae

end Rhone.Diffusion
