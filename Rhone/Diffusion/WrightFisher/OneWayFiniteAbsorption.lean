/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.OneWayMeanHitting

/-!
# Finite absorption with one-way mutation -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set Rhone.Probability
open scoped NNReal ENNReal

theorem IsWrightFisherSelectionMutationDiffusionLaw.oneWayMutation_lower_absorbed_ae
    {sigma theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 theta2 x P)
    (h2 : 0 < theta2) :
    ∀ᵐ w ∂P, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → w t = 0 := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let half : C(ℝ, ℝ) := ⟨fun z => z/2, continuous_id.div_const 2⟩
  let Half : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun w => half.comp w
  have hHalfc : Continuous Half := half.continuous_postcomp
  let rho : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w => wfFirstBoundaryTime (Half w)
  have hrhom : Measurable rho := measurable_wfFirstBoundaryTime.comp hHalfc.measurable
  let tau : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w =>
    sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t = 0})
  have hrhoeq : rho =ᵐ[P] tau := by
    filter_upwards [hP.mem] with w hw
    have hs : {t : ℝ≥0 | (Half w) t = 0 ∨ (Half w) t = 1} =
        {t : ℝ≥0 | w t = 0} := by
      ext t
      change w t/2 = 0 ∨ w t/2 = 1 ↔ w t = 0
      constructor
      · rintro (hh | hh)
        · linarith only [hh]
        · linarith only [hh, (hw t).2]
      · intro hh
        exact Or.inl (by rw [hh]; ring)
    change sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t : ℝ≥0 | (Half w) t = 0 ∨ (Half w) t = 1}) = _
    rw [hs]
  have hmean : (∫⁻ w, rho w ∂P) ≤
      ENNReal.ofReal (4*Real.exp (2*|sigma|)/min (1/2 : ℝ) theta2) := by
    rw [lintegral_congr_ae hrhoeq]
    exact hP.oneWayMutation_lower_mean_hit_bound h2
  have hfinite : ∀ᵐ w ∂P, rho w ≠ ∞ :=
    (ae_lt_top hrhom (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmean)).mono
      fun w hw => hw.ne
  filter_upwards [hfinite, hP.mem, hP.lower_boundary_absorbing_ae h2.le] with w hf hw ha
  have hbound : rho w ≤ ((rho w).toNNReal : ℝ≥0∞) :=
    le_of_eq (ENNReal.coe_toNNReal hf).symm
  have hhit := (wfFirstBoundaryTime_le_iff (Half w) (rho w).toNNReal).mp hbound
  rcases hhit with ⟨s, hs, hs0⟩ | ⟨s, hs, hs1⟩
  · have hz : w s = 0 := by change w s/2 = 0 at hs0; linarith only [hs0]
    exact ⟨s, fun t hst => ha s t hst hz⟩
  · change w s/2 = 1 at hs1
    linarith only [hs1, (hw s).2]

theorem IsWrightFisherSelectionMutationDiffusionLaw.oneWayMutation_upper_absorbed_ae
    {sigma theta1 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 0 x P)
    (h1 : 0 < theta1) :
    ∀ᵐ w ∂P, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → w t = 1 := by
  have hh := hP.reflect.oneWayMutation_lower_absorbed_ae h1
  have ha := ae_of_ae_map continuous_wfSMReflectPath.measurable.aemeasurable hh
  filter_upwards [ha] with w hw
  obtain ⟨T, hT⟩ := hw
  refine ⟨T, fun t ht => ?_⟩
  have hh := hT t ht
  change 1-w t = 0 at hh
  linarith only [hh]

end Rhone.Diffusion
