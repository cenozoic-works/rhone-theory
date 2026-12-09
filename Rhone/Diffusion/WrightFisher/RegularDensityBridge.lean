/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.EntropyRate
public import Rhone.Diffusion.WrightFisher.MarginalBounds

/-! # Initial bounds for continuous Wright–Fisher density representatives -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

theorem volume_restrict_Icc_absolutelyContinuous_wrightMeasureSel
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    volume.restrict (Icc (0 : ℝ) 1) ≪ wrightMeasureSel sigma theta1 theta2 := by
  let : IsProbabilityMeasure (betaMeasure theta1 theta2) := isProbabilityMeasureBeta h1 h2
  have hB : volume.restrict (Ioo (0 : ℝ) 1) ≪ betaMeasure theta1 theta2 := by
    intro s hs
    have hp : Measurable (betaPDF theta1 theta2) :=
      (measurable_betaPDFReal theta1 theta2).ennreal_ofReal
    rw [betaMeasure, withDensity_apply_eq_zero hp] at hs
    rw [Measure.restrict_apply' measurableSet_Ioo]
    apply measure_mono_null (t := {x | betaPDF theta1 theta2 x ≠ 0} ∩ s) ?_ hs
    rintro x ⟨hxs, hx⟩
    exact ⟨(ENNReal.ofReal_pos.mpr (betaPDFReal_pos hx.1 hx.2 h1 h2)).ne', hxs⟩
  have hBres : (betaMeasure theta1 theta2).restrict (Icc (0 : ℝ) 1) =
      betaMeasure theta1 theta2 :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hExp : Integrable (fun x : ℝ => Real.exp (2 * sigma * x)) (betaMeasure theta1 theta2) := by
    rw [← hBres]
    exact (show Continuous (fun x : ℝ => Real.exp (2 * sigma * x)) by fun_prop).continuousOn
      |>.integrableOn_compact isCompact_Icc
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact hB.trans (absolutelyContinuous_tilted hExp)

theorem wrightMeasureSel_continuousOn_bounds_of_ae
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {m M : ℝ} (hmM : m ≤ M)
    (hb : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2, g x ∈ Icc m M) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc m M := by
  let clamped (x : ℝ) := max m (min M (g x))
  have hc : ContinuousOn clamped (Icc (0 : ℝ) 1) :=
    ContinuousOn.sup continuousOn_const (ContinuousOn.inf continuousOn_const hg)
  have hac := volume_restrict_Icc_absolutelyContinuous_wrightMeasureSel sigma h1 h2
  have hEqAe : clamped =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g := by
    filter_upwards [hac.ae_le hb] with x hx
    exact (congrArg (max m) (min_eq_right hx.2)).trans (max_eq_right hx.1)
  have hEq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hEqAe hc hg
  intro x hx
  rw [← hEq hx]
  exact ⟨le_max_left .., max_le hmM (min_le_left ..)⟩

theorem IsWrightFisherSelectionMutationInitialLaw.continuous_marginal_density_bounds
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (hac : μ ≪ wrightMeasureSel sigma theta1 theta2) {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M)
    (hb : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2,
      ENNReal.ofReal m ≤ μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ∧
        μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ≤ ENNReal.ofReal M)
    (t : ℝ≥0) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hmeas : Measurable g)
    (hDensity : Q.map (fun w => w t) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (g x))) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc m M := by
  let : IsProbabilityMeasure (wrightMeasureSel sigma theta1 theta2) :=
    isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hRN : (Q.map (fun w => w t)).rnDeriv (wrightMeasureSel sigma theta1 theta2) =ᵐ[
      wrightMeasureSel sigma theta1 theta2] fun x => ENNReal.ofReal (g x) := by
    rw [hDensity]
    exact Measure.rnDeriv_withDensity _ hmeas.ennreal_ofReal
  apply wrightMeasureSel_continuousOn_bounds_of_ae sigma h1 h2 hg hmM
  filter_upwards [(hQ.marginal_rnDeriv_bounds h1 h2 hac hb t).2, hRN] with x hx hr
  rw [hr] at hx
  exact ⟨(ENNReal.ofReal_le_ofReal_iff'.mp hx.1).resolve_right hm.not_ge,
    (ENNReal.ofReal_le_ofReal_iff (hm.le.trans hmM)).mp hx.2⟩

theorem IsWrightFisherSelectionMutationInitialLaw.relativeEntropy_le_exp_of_initial_density_bounds
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (hac : μ ≪ wrightMeasureSel sigma theta1 theta2)
    {lo hi s t : ℝ} (hlo : 0 ≤ lo) (hs : s ∈ Ioo lo hi) (ht : t ∈ Ioo lo hi) (hst : s ≤ t)
    (ρ v : ℝ → ℝ → ℝ)
    (hmeas : ∀ u ∈ Ioo lo hi, Measurable (ρ u)) (hv : ∀ u ∈ Ioo lo hi, Measurable (v u))
    {m M B : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hb : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2,
      ENNReal.ofReal m ≤ μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ∧
        μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ≤ ENNReal.ofReal M)
    (hvelocity : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1, ‖v u x‖ ≤ B)
    (hderiv : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ρ s x) (v u x) u)
    (hmarg : ∀ u ∈ Ioo lo hi, Q.map (fun w => w u.toNNReal) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (ρ u x)))
    (hsmooth : ∀ u ∈ Ioo lo hi, ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ρ u x = g x) :
    (klDiv (Q.map (fun w => w t.toNNReal)) (wrightMeasureSel sigma theta1 theta2)).toReal ≤
      Real.exp (-((theta1 + theta2) * Real.exp (-2 * |sigma|) / (2 * M)) * (t - s)) *
        (klDiv (Q.map (fun w => w s.toNNReal)) (wrightMeasureSel sigma theta1 theta2)).toReal := by
  apply hQ.relativeEntropy_le_exp_of_contDiff_densities h1 h2 hlo hs ht hst
    ρ v hmeas hv (B := B) hm ?_ hderiv hmarg hsmooth
  intro u hu
  obtain ⟨g, hg, hgu⟩ := hsmooth u hu
  have hc : ContinuousOn (ρ u) (Icc (0 : ℝ) 1) := hg.continuous.continuousOn.congr hgu
  exact fun x hx => ⟨hQ.continuous_marginal_density_bounds h1 h2 hac hm hmM hb u.toNNReal
    hc (hmeas u hu) (hmarg u hu) x hx, hvelocity u hu x hx⟩

end Rhone.Diffusion
