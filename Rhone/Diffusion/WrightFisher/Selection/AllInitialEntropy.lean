/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.GeometricEntropy

/-! # Quantitative convergence from arbitrary selected Wright–Fisher starts -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem smul_measure_mono (c : ℝ≥0∞) {P Q : Measure ℝ} (h : P ≤ Q) :
    c • P ≤ c • Q := fun s => mul_le_mul_of_nonneg_left (h s) bot_le

theorem IsWrightFisherSelectionMutationInitialLaw.reverseGroundWeight_windowLaw
    {sigma a b : ℝ} {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (T : ℝ≥0) :
    IsWrightFisherSelectionMutationWindowLaw 0 a b T μ
      (Q.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma a b T w)⁻¹)) := by
  simpa only [add_neg_cancel, wfGroundTransitionWeight_reverse] using
    hQ.groundTransition_windowLaw (-sigma) ha hb T

theorem selected_endpoint_stationary_bounds
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ m M : ℝ≥0∞, 0 < m ∧ M < ∞ ∧
      ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        m • wrightMeasureSel sigma a b ≤ Q.map (fun w => w T) ∧
          Q.map (fun w => w T) ≤ M • wrightMeasureSel sigma a b := by
  obtain ⟨T, hT, hN⟩ := neutral_window_endpoint_eventual_minorization ha hb
  let r := |sigma| + (sigma ^ 2 / 8 + |sigma| * max a b / 2) * (T : ℝ)
  let l := ENNReal.ofReal (Real.exp (-r))
  let u := ENNReal.ofReal (Real.exp r)
  let c := ENNReal.ofReal (Real.exp (-2 * |sigma|))
  let d := ENNReal.ofReal (Real.exp (2 * |sigma|))
  let m := l * (ENNReal.ofReal (1 / 2) * c)
  let M := u * (ENNReal.ofReal (3 / 2) * d)
  have hm : 0 < m := by unfold m l c; positivity
  have hM : M < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ⟨T, hT, m, M, hm, hM, ?_⟩
  intro μ Q hQ
  let P := Q.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma a b T w)⁻¹)
  let E (w : C(ℝ≥0, ℝ)) := w T
  let ν := Q.map E
  let β := betaMeasure a b
  let π := wrightMeasureSel sigma a b
  have hInv : l * u = 1 := by
    dsimp only [l, u]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hI : ∀ᵐ w ∂Q, Real.exp (-r) ≤ (wfSelectionGroundWeight sigma a b T w)⁻¹ ∧
      (wfSelectionGroundWeight sigma a b T w)⁻¹ ≤ Real.exp r := by
    filter_upwards [hQ.2.2.1] with w hw
    obtain ⟨hl, hu⟩ := wfSelectionGroundWeight_bounds sigma ha.le hb.le T hw
    exact ⟨by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hu,
      by rw [← neg_neg r, Real.exp_neg (-r)]; exact inv_anti₀ (Real.exp_pos _) hl⟩
  have hL : l • Q ≤ P := by
    rw [← withDensity_const]
    exact withDensity_mono (hI.mono fun _ hw => ENNReal.ofReal_le_ofReal hw.1)
  have hU : P ≤ u • Q := by
    rw [← withDensity_const]
    exact withDensity_mono (hI.mono fun _ hw => ENNReal.ofReal_le_ofReal hw.2)
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hln := Measure.map_mono hL hE
  have hun := Measure.map_mono hU hE
  rw [Measure.map_smul _ hE.aemeasurable] at hln hun
  have hlow : l • P.map E ≤ ν := by
    have h := smul_measure_mono l hun
    rwa [smul_smul, hInv, one_smul] at h
  have hhigh : ν ≤ u • P.map E := by
    have h := smul_measure_mono u hln
    rwa [smul_smul, mul_comm u l, hInv, one_smul] at h
  obtain ⟨hlb, hub⟩ := hN T le_rfl (hQ.reverseGroundWeight_windowLaw ha.le hb.le T)
  obtain ⟨hlπ, huπ⟩ := beta_between_wrightMeasureSel_smul sigma ha hb
  constructor
  · calc
      _ = l • (ENNReal.ofReal (1 / 2) • (c • π)) := by simp only [smul_smul, m, π]
      _ ≤ l • (ENNReal.ofReal (1 / 2) • β) :=
        smul_measure_mono _ (smul_measure_mono _ hlπ)
      _ ≤ l • P.map E := smul_measure_mono _ hlb
      _ ≤ _ := hlow
  · calc
      _ ≤ u • P.map E := hhigh
      _ ≤ u • (ENNReal.ofReal (3 / 2) • β) := smul_measure_mono _ hub
      _ ≤ u • (ENNReal.ofReal (3 / 2) • (d • π)) :=
        smul_measure_mono _ (smul_measure_mono _ huπ)
      _ = _ := by simp only [smul_smul, M, π]

theorem selected_endpoint_eventual_stationary_bounds
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ m M : ℝ≥0∞, 0 < m ∧ M < ∞ ∧
      ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        ∀ t : ℝ≥0, T ≤ t →
          m • wrightMeasureSel sigma a b ≤ Q.map (fun w => w t) ∧
            Q.map (fun w => w t) ≤ M • wrightMeasureSel sigma a b := by
  obtain ⟨T, hT, m, M, hm, hM, hBounds⟩ := selected_endpoint_stationary_bounds sigma ha hb
  refine ⟨T, hT, m, M, hm, hM, ?_⟩
  intro μ Q hQ t ht
  have h := hBounds (hQ.shift (t - T))
  have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w T) := ContinuousMap.measurable_eval _
  have hShift : Continuous (wfSMShiftPath (t - T)) :=
    ContinuousMap.continuous_precomp ⟨fun z => t - T + z, continuous_const.add continuous_id⟩
  have hcomp : (fun w : C(ℝ≥0, ℝ) => w T) ∘ wfSMShiftPath (t - T) = fun w => w t := by
    funext w
    change w (t - T + T) = w t
    rw [tsub_add_cancel_of_le ht]
  rwa [Measure.map_map heval hShift.measurable, hcomp] at h

theorem selected_marginal_geometric_relativeEntropy_all_initial_laws
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T₀ T : ℝ≥0, 0 < T₀ ∧ 0 < T ∧ ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        ∀ (n : ℕ) (t : ℝ≥0), T₀ + (n + 1) • T ≤ t →
          let D := klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma a b)
          D ≠ ∞ ∧ D.toReal ≤ C * q ^ (n + 1) := by
  obtain ⟨T₀, hT₀, _, M, _, _, hBounds⟩ := selected_endpoint_stationary_bounds sigma ha hb
  obtain ⟨T, hT, q, C, hq, hq1, hC, hRate⟩ :=
    selected_marginal_geometric_relativeEntropy sigma ha hb
  refine ⟨T₀, T, hT₀, hT, q, C, hq, hq1, hC, ?_⟩
  intro μ Q hQ n t ht
  let π := wrightMeasureSel sigma a b
  let ν := Q.map (fun w => w T₀)
  have hU : ν ≤ M • π := (hBounds hQ).2
  have hac : ν ≪ π := by
    intro s hs
    exact nonpos_iff_eq_zero.mp ((hU s).trans (by
      simp only [Measure.smul_apply, hs, smul_zero, le_refl]))
  let u := t - T₀
  have ht₀ : T₀ ≤ t := (le_add_right le_rfl).trans ht
  have hu : (n + 1) • T ≤ u := le_tsub_of_add_le_right (by rwa [add_comm])
  have hRate' := hRate (hQ.shift T₀) hac n u hu
  have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w u) := ContinuousMap.measurable_eval _
  have hShift : Continuous (wfSMShiftPath T₀) :=
    ContinuousMap.continuous_precomp ⟨fun z => T₀ + z, continuous_const.add continuous_id⟩
  have hcomp : (fun w : C(ℝ≥0, ℝ) => w u) ∘ wfSMShiftPath T₀ = fun w => w t := by
    funext w
    change w (T₀ + (t - T₀)) = w t
    rw [add_tsub_cancel_of_le ht₀]
  dsimp only at hRate'
  rwa [Measure.map_map heval hShift.measurable, hcomp] at hRate'

end Rhone.Diffusion
