/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.NeutralDensity
public import Rhone.Diffusion.WrightFisher.Selection.DensityTransfer
public import Rhone.Diffusion.WrightFisher.MarginalBounds

/-! # Uniform eventual bounds for selected Wright–Fisher marginals -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

theorem selected_endpoint_eventual_stationary_bounds_of_neutral
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ m M : ℝ≥0∞, 0 < m ∧ M < ∞ ∧
      ∀ {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw 0 a b μ P →
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        ∀ t : ℝ≥0, T ≤ t →
          m • wrightMeasureSel sigma a b ≤ Q.map (fun w => w t) ∧
            Q.map (fun w => w t) ≤ M • wrightMeasureSel sigma a b := by
  obtain ⟨T, hT, hN⟩ := neutral_endpoint_eventual_minorization ha hb
  let R := wfSelectionStationaryComparisonRadius sigma a b T
  let m := ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (Real.exp (-R))
  let M := ENNReal.ofReal (3 / 2 : ℝ) * ENNReal.ofReal (Real.exp R)
  have hm : 0 < m := ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hM : M < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨T, hT, m, M, hm, hM, ?_⟩
  intro μ P Q hP hQ t ht
  let π := wrightMeasureSel sigma a b
  let ν := Q.map (fun w => w T)
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (ContinuousMap.measurable_eval T).aemeasurable).2 inferInstance
  obtain ⟨hl, hu⟩ := hN hP T le_rfl
  have hL : m • π ≤ ν := hP.selected_marginal_minorization_of_neutral hQ ha hb T hl
  have hU : ν ≤ M • π := hP.selected_marginal_upper_of_neutral hQ ha hb T hu
  have hac : ν ≪ π := by
    intro s hs
    exact nonpos_iff_eq_zero.mp ((hU s).trans (by
      simp only [Measure.smul_apply, hs, smul_zero, le_refl]))
  let d := ν.rnDeriv π
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hD : π.withDensity d = ν := Measure.withDensity_rnDeriv_eq ν π hac
  have hLow : (fun _ => m) ≤ᵐ[π] d := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hD]
    exact hL s
  have hHigh : d ≤ᵐ[π] (fun _ => M) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hd
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hD]
    exact hU s
  have hShift := (hQ.shift T).marginal_between_stationary_smul ha hb hac (hLow.and hHigh) (t - T)
  have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w (t - T)) := ContinuousMap.measurable_eval _
  have hs : Continuous (wfSMShiftPath T) :=
    ContinuousMap.continuous_precomp ⟨fun u => T + u, continuous_const.add continuous_id⟩
  rw [Measure.map_map heval hs.measurable] at hShift
  have he : (fun w : C(ℝ≥0, ℝ) => w (t - T)) ∘ wfSMShiftPath T = fun w => w t := by
    funext w
    change w (T + (t - T)) = w t
    rw [add_tsub_cancel_of_le ht]
  rwa [he] at hShift

end Rhone.Diffusion
