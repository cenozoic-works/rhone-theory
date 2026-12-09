/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.KimuraScaleGeometry
public import Rhone.Diffusion.WrightFisher.BoundaryAbsorption

/-!
# Boundary absorption of the selected Wright–Fisher law -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem boundary_absorbing_ae_of_harmonic_scale
    {b : ℝ → ℝ} (hb : Continuous b) {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv H z)
    (hgen : ∀ z, wfDriftGenerator b H z = 0)
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsMartingaleSolution (wfDriftGenerator b) polynomialFunctions (Icc 0 1) x P) :
    ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨m, _, hm, _, hg⟩ := normalizedScale_geometry hH H0 H1 hpos
  let f : C(ℝ, ℝ) := ⟨H, hH.continuous⟩
  let F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun w => f.comp w
  have hFc : Continuous F := f.continuous_postcomp
  let Q : Measure C(ℝ≥0, ℝ) := P.map F
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hqmem : ∀ᵐ v ∂Q, ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1 := by
    have hs : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hFc.measurable.aemeasurable hs).2
    filter_upwards [hP.mem] with w hw
    intro t
    change H (w t) ∈ Icc (0 : ℝ) 1
    have hh := hg (w t) (hw t)
    constructor
    · exact (mul_nonneg hm.le (hw t).1).trans hh.2.2.1
    · have hp := mul_nonneg hm.le (sub_nonneg.mpr (hw t).2)
      linarith [hh.2.2.2.2.1]
  have hqmart : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ v, (v t - v s) * h (fun j => v (r j)) ∂Q) = 0 := by
    intro s t hst k r hr h
    let c : C((Fin k → ℝ), (Fin k → ℝ)) :=
      ⟨fun z j => H (z j),
        continuous_pi fun j => hH.continuous.comp (continuous_apply j)⟩
    have hh := hP.wfDrift_martingale_contDiff hb hH s t hst k r hr (h.compContinuous c)
    have hc : Continuous (fun v : C(ℝ≥0, ℝ) =>
        (v t - v s) * h (fun j => v (r j))) :=
      ((continuous_eval_const t).sub (continuous_eval_const s)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ v, (v t - v s) * h (fun j => v (r j)) ∂P.map F) = 0
    rw [integral_map hFc.measurable.aemeasurable hc.aestronglyMeasurable]
    simpa only [hgen, intervalIntegral.integral_zero, sub_zero,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.comp_apply, f, F, c,
      ContinuousMap.coe_mk] using hh
  have ha := boundary_absorbing_ae_of_coordinate_martingale hqmem hqmart
  have hap := ae_of_ae_map hFc.measurable.aemeasurable ha
  filter_upwards [hap, hP.mem] with w hw hmem
  constructor
  · intro s t hst hs
    have hh := hw.1 s t hst (by
      change H (w s) = 0
      rw [hs]
      exact H0)
    change H (w t) = 0 at hh
    have hb := (hg (w t) (hmem t)).2.2.1
    have hnon := (hmem t).1
    nlinarith
  · intro s t hst hs
    have hh := hw.2 s t hst (by
      change H (w s) = 1
      rw [hs]
      exact H1)
    change H (w t) = 1 at hh
    have hb := (hg (w t) (hmem t)).2.2.2.2.1
    have hnon := (hmem t).2
    nlinarith

theorem IsWrightFisherSelectionMutationDiffusionLaw.boundary_absorbing_ae
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1) := by
  obtain ⟨hf, m, _, hm, _, hg⟩ := kimuraFixationFn_geometry sigma
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv (kimuraFixationFn sigma) z :=
    fun z hz => hm.trans_le (hg z hz).1
  exact boundary_absorbing_ae_of_harmonic_scale
    (b := fun z => sigma * z * (1 - z)) (by fun_prop) hf
    (kimuraFixationFn_zero sigma) (kimuraFixationFn_one sigma) hpos
    (fun z => by simpa only [wfDriftGenerator, wfGeneratorSel, mul_assoc] using
      wfGeneratorSel_kimuraFixationFn sigma z)
    hP.toGenicDrift

end Rhone.Diffusion
