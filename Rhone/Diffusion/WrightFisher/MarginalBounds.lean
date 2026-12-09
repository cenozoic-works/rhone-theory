/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.InitialDensityLaw

/-! # Stationary-relative bounds on selected Wright–Fisher marginals -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal ENNReal

theorem IsWrightFisherSelectionMutationInitialLaw.marginal_between_stationary_smul
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (hac : μ ≪ wrightMeasureSel sigma theta1 theta2) {m M : ℝ≥0∞}
    (hb : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2,
      m ≤ μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ∧
        μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ≤ M)
    (t : ℝ≥0) :
    m • (wrightMeasureSel sigma theta1 theta2) ≤ Q.map (fun w => w t) ∧
      Q.map (fun w => w t) ≤ M • (wrightMeasureSel sigma theta1 theta2) := by
  let π := wrightMeasureSel sigma theta1 theta2
  obtain ⟨P, hP, hmarg, _⟩ := wrightFisherSelectionMutation_stationaryPathLaw_exists sigma h1 h2
  let : IsProbabilityMeasure Q := hQ.1
  let X (w : C(ℝ≥0, ℝ)) := w 0
  have hX : Measurable X := ContinuousMap.measurable_eval _
  let : IsProbabilityMeasure μ := hQ.2.1 ▸
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let d := μ.rnDeriv π
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hTilt : Q = P.withDensity (d ∘ X) :=
    hQ.unique h1.le h2.le (hP.withDensity_initial_rnDeriv hac)
  have hbP : ∀ᵐ w ∂P, m ≤ (d ∘ X) w ∧ (d ∘ X) w ≤ M := by
    apply (ae_map_iff hX.aemeasurable
      ((measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const))).1
    rw [hmarg 0]
    exact hb
  have hLow : m • P ≤ P.withDensity (d ∘ X) := by
    rw [← withDensity_const]
    exact withDensity_mono (hbP.mono fun _ hw => hw.1)
  have hHigh : P.withDensity (d ∘ X) ≤ M • P := by
    rw [← withDensity_const]
    exact withDensity_mono (hbP.mono fun _ hw => hw.2)
  have ht : Measurable (fun w : C(ℝ≥0, ℝ) => w t) := ContinuousMap.measurable_eval _
  have hl := Measure.map_mono hLow ht
  have hh := Measure.map_mono hHigh ht
  rw [Measure.map_smul _ ht.aemeasurable, hmarg t, ← hTilt] at hl
  rw [Measure.map_smul _ ht.aemeasurable, hmarg t, ← hTilt] at hh
  exact ⟨hl, hh⟩

theorem IsWrightFisherSelectionMutationInitialLaw.marginal_rnDeriv_bounds
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (hac : μ ≪ wrightMeasureSel sigma theta1 theta2) {m M : ℝ≥0∞}
    (hb : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2,
      m ≤ μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ∧
        μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) x ≤ M)
    (t : ℝ≥0) :
    Q.map (fun w => w t) ≪ wrightMeasureSel sigma theta1 theta2 ∧
      ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2,
        m ≤ (Q.map (fun w => w t)).rnDeriv (wrightMeasureSel sigma theta1 theta2) x ∧
          (Q.map (fun w => w t)).rnDeriv (wrightMeasureSel sigma theta1 theta2) x ≤ M := by
  let π := wrightMeasureSel sigma theta1 theta2
  let ν := Q.map (fun w => w t)
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (ContinuousMap.measurable_eval _).aemeasurable).2
      inferInstance
  obtain ⟨hLower, hUpper⟩ := hQ.marginal_between_stationary_smul h1 h2 hac hb t
  have hν : ν ≪ π := by
    intro s hs
    apply nonpos_iff_eq_zero.mp
    refine (hUpper s).trans ?_
    change (M • π) s ≤ 0
    simp only [Measure.smul_apply, hs, smul_zero, le_refl]
  refine ⟨hν, ?_⟩
  let d := ν.rnDeriv π
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hDensity : π.withDensity d = ν := Measure.withDensity_rnDeriv_eq ν π hν
  have hLow : (fun _ => m) ≤ᵐ[π] d := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hDensity]
    exact hLower s
  have hHigh : d ≤ᵐ[π] (fun _ => M) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hd
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hDensity]
    exact hUpper s
  exact hLow.and hHigh

end Rhone.Diffusion
