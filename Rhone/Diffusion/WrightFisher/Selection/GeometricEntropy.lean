/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.GeometricConvergence

/-! # Geometric relative-entropy convergence from bounded selected marginal densities -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set ProbabilityTheory InformationTheory
open scoped NNReal ENNReal

private theorem klDiv_bound_of_probability_measure_sandwich
    {ν π : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hL : ENNReal.ofReal m • π ≤ ν) (hU : ν ≤ ENNReal.ofReal M • π) :
    klDiv ν π ≠ ∞ ∧ (klDiv ν π).toReal ≤ (M - 1) * (1 - m) := by
  have hac : ν ≪ π := by
    intro s hs
    exact nonpos_iff_eq_zero.mp ((hU s).trans (by
      simp only [Measure.smul_apply, hs, smul_zero, le_refl]))
  let r := ν.rnDeriv π
  let d (x : ℝ) := (r x).toReal
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hd : Measurable d := hr.ennreal_toReal
  have hD : π.withDensity r = ν := Measure.withDensity_rnDeriv_eq ν π hac
  have hLow : (fun _ => ENNReal.ofReal m) ≤ᵐ[π] r := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hD]
    exact hL s
  have hHigh : r ≤ᵐ[π] (fun _ => ENNReal.ofReal M) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hD]
    exact hU s
  have hb : ∀ᵐ x ∂π, d x ∈ Icc m M := by
    filter_upwards [hLow, hHigh] with x hxl hxh
    have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxh
    exact ⟨by simpa only [d, ENNReal.toReal_ofReal hm.le] using ENNReal.toReal_mono ht hxl,
      by simpa only [d, ENNReal.toReal_ofReal hM] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hxh⟩
  have hdi : Integrable d π := by
    apply Integrable.of_bound hd.aestronglyMeasurable M
    filter_upwards [hb] with x hx
    exact (Real.norm_of_nonneg (hm.le.trans hx.1)).trans_le hx.2
  have hmass : (∫ x, d x ∂π) = 1 := by
    simpa only [smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] using
      (integral_rnDeriv_smul hac (f := fun _ => (1 : ℝ)))
  obtain ⟨L, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_klFun.continuousOn (s := Icc m M))
  have hKi : Integrable (fun x => klFun (d x)) π := by
    apply Integrable.of_bound (measurable_klFun.comp hd).aestronglyMeasurable L
    filter_upwards [hb] with x hx
    exact hK _ hx
  refine ⟨klDiv_ne_top_iff.mpr ⟨hac, (integrable_klFun_rnDeriv_iff hac).mp hKi⟩, ?_⟩
  let l (x : ℝ) := (M + m - 2) * (d x - 1)
  have hli : Integrable l π := (hdi.sub (integrable_const _)).const_mul _
  have hbound :
      (∫ x, klFun (d x) ∂π) ≤ ∫ x, l x + (M - 1) * (1 - m) ∂π := by
    apply integral_mono_ae hKi (hli.add (integrable_const _))
    filter_upwards [hb] with x hx
    change klFun (d x) ≤ l x + (M - 1) * (1 - m)
    have hLog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hm.trans_le hx.1))
      (hm.le.trans hx.1)
    have h1 : klFun (d x) ≤ (d x - 1) ^ 2 := by
      unfold klFun
      linarith only [hLog]
    refine h1.trans ?_
    unfold l
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  rw [toReal_klDiv_eq_integral_klFun hac]
  refine hbound.trans_eq ?_
  rw [integral_add hli (integrable_const _)]
  have hz : (∫ x, l x ∂π) = 0 := by
    unfold l
    rw [integral_const_mul, integral_sub hdi (integrable_const 1), hmass]
    simp
  rw [hz]
  simp

theorem selected_marginal_geometric_relativeEntropy
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        μ ≪ wrightMeasureSel sigma a b →
        ∀ (n : ℕ) (t : ℝ≥0), (n + 1) • T ≤ t →
          let D := klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma a b)
          D ≠ ∞ ∧ D.toReal ≤ C * q ^ (n + 1) := by
  obtain ⟨T₀, hT₀, _, M, _, hM, hBounds⟩ :=
    selected_endpoint_eventual_stationary_bounds_of_neutral sigma ha hb
  obtain ⟨T₁, hT₁, q, hq, hq1, hLower⟩ := selected_marginal_geometric_lower sigma ha hb
  let T := max T₀ T₁
  let C := max (1 : ℝ) M.toReal - 1
  refine ⟨T, hT₀.trans_le (le_max_left ..), q, C, hq, hq1, sub_nonneg.mpr (le_max_left ..), ?_⟩
  intro μ Q hQ hac n t ht
  let π := wrightMeasureSel sigma a b
  let ν := Q.map (fun w => w t)
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (ContinuousMap.measurable_eval t).aemeasurable).2 inferInstance
  have h0 : Measurable (fun w : C(ℝ≥0, ℝ) => w (0 : ℝ≥0)) :=
    ContinuousMap.measurable_eval _
  let : IsProbabilityMeasure μ := hQ.2.1 ▸
    (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).2 inferInstance
  have hπβ : π ≪ betaMeasure a b := tilted_absolutelyContinuous _ _
  obtain ⟨N, hN⟩ := exists_neutral_initialLaw_of_absolutelyContinuous_beta ha hb (hac.trans hπβ)
  have hTt : T ≤ t :=
    (show T ≤ (n + 1) • T by rw [succ_nsmul]; exact le_add_left le_rfl).trans ht
  have hU : ν ≤ M • π := (hBounds hN hQ t ((le_max_left ..).trans hTt)).2
  have hU' : ν ≤ ENNReal.ofReal (max (1 : ℝ) M.toReal) • π := by
    refine hU.trans ?_
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    have hm' : M ≤ ENNReal.ofReal (max (1 : ℝ) M.toReal) := by
      calc
        M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right (1 : ℝ) M.toReal)
    exact mul_le_mul_of_nonneg_right hm' bot_le
  have hTime : (n + 1) • T₁ ≤ t := le_trans (by gcongr; exact le_max_right ..) ht
  have hL : ENNReal.ofReal (1 - q ^ (n + 1)) • π ≤ ν := hLower hQ hac (n + 1) t hTime
  have hL0 : 0 < 1 - q ^ (n + 1) := sub_pos.mpr
    (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero n))
  have h := klDiv_bound_of_probability_measure_sandwich hL0
    ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left ..)) hL hU'
  simpa only [sub_sub_cancel] using h

theorem selected_marginal_geometric_relativeEntropy_of_matched_neutral
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T₀ T : ℝ≥0, 0 < T₀ ∧ 0 < T ∧ ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw 0 a b μ P →
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        ∀ (n : ℕ) (t : ℝ≥0), T₀ + (n + 1) • T ≤ t →
          let D := klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma a b)
          D ≠ ∞ ∧ D.toReal ≤ C * q ^ (n + 1) := by
  obtain ⟨T₀, hT₀, _, M, _, _, hBounds⟩ :=
    selected_endpoint_eventual_stationary_bounds_of_neutral sigma ha hb
  obtain ⟨T, hT, q, C, hq, hq1, hC, hRate⟩ :=
    selected_marginal_geometric_relativeEntropy sigma ha hb
  refine ⟨T₀, T, hT₀, hT, q, C, hq, hq1, hC, ?_⟩
  intro μ P Q hP hQ n t ht
  let π := wrightMeasureSel sigma a b
  let ν := Q.map (fun w => w T₀)
  have hU : ν ≤ M • π := (hBounds hP hQ T₀ le_rfl).2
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
