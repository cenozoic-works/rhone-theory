/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BoundaryAbsorption
public import Rhone.Diffusion.WrightFisher.FiniteAbsorption
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Neutral Wright–Fisher first-hit fixation probability

Source: durrett2008, “Theorem 7.7”; durrett2008, “Example 7.11”; durrett2008, pp. 263–265. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Polynomial Probability
open scoped NNReal BoundedContinuousFunction

/-- Source: durrett2008, “Theorem 7.7”; durrett2008, “Example 7.11”; durrett2008, pp. 263–265. -/
theorem IsWrightFisherDiffusionLaw.first_one_before_zero_probability
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    P {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} =
      ENNReal.ofReal x := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let F : Set C(ℝ≥0, ℝ) := wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero
  have hbound (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ‖clampUnit (w t)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (clampUnit_mem _).1]
    exact (clampUnit_mem _).2
  have hint (t : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) => clampUnit (w t)) P :=
    (integrable_const (1 : ℝ)).mono'
      (continuous_clampUnit.comp (continuous_eval_const t)).aestronglyMeasurable
      (Eventually.of_forall (hbound t))
  have hraw (t : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) => w t) P :=
    (hint t).congr (hP.mem.mono fun w hw => clampUnit_of_mem (hw t))
  have hmean (t : ℝ≥0) : (∫ w, clampUnit (w t) ∂P) = x := by
    have hm := hP.martingale (fun y => (X : ℝ[X]).eval y) ⟨X, rfl⟩
      0 t (show (0 : ℝ≥0) ≤ t from bot_le) 0 Fin.elim0 (fun j => j.elim0)
      (BoundedContinuousFunction.const _ 1)
    have hgen : wfGenerator (fun y : ℝ => y) = fun _ => 0 := by
      funext y
      simpa only [eval_X] using (show wfGenerator (fun z => (X : ℝ[X]).eval z) y = 0 from by
        rw [wfGenerator_eval]
        simp)
    simp only [eval_X] at hm
    simp only [hgen, intervalIntegral.integral_zero, sub_zero,
      BoundedContinuousFunction.const_apply, mul_one] at hm
    rw [integral_sub (hraw t) (hraw 0)] at hm
    have hstart : (∫ w, w (0 : ℝ≥0) ∂P) = x := by
      rw [integral_congr_ae hP.start]
      simp
    rw [integral_congr_ae (hP.mem.mono fun w hw => clampUnit_of_mem (hw t))]
    linarith
  have hlimit : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => clampUnit (w (n : ℝ≥0)))
      atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [hP.boundary_absorbing_ae, hP.boundary_hit_ae] with w hab hhit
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
      simp [hn, Set.indicator_of_mem hwF, clampUnit_of_mem (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
    · obtain ⟨t, ht | ht⟩ := hhit
      · have hev := heventually t 0 (fun u htu => hab.1 t u htu ht)
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with n hn
        simp [hn, Set.indicator_of_notMem hwF,
          clampUnit_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num)]
      · exfalso
        apply hwF
        refine ⟨t, ht, ?_⟩
        intro u hut hu
        have hz := hab.1 u t hut hu
        linarith
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (continuous_clampUnit.comp (continuous_eval_const (n : ℝ≥0))).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n => Eventually.of_forall (hbound (n : ℝ≥0))) hlimit
  have heq : (∫ w, F.indicator (fun _ => (1 : ℝ)) w ∂P) = x := by
    apply tendsto_nhds_unique hlim
    change Tendsto (fun n : ℕ => ∫ w, clampUnit (w (n : ℝ≥0)) ∂P) atTop (𝓝 x)
    simpa only [hmean] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  have hreal : (P F).toReal = x := by
    simpa [integral_indicator hF, Measure.real, hF] using heq
  change P F = ENNReal.ofReal x
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top P F)]

end Rhone.Diffusion
