/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherUltimateSelection

/-! # Exact distinguishability of two genic selection laws over the whole lifetime -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.Diffusion Rhone.Probability MeasureTheory Filter Topology Set InformationTheory
open scoped NNReal ENNReal

noncomputable def wfGenicLifetimeInformation (s x : ℝ) : ℝ :=
  if s=0 then x*(1-x) else (kimuraFixationFn s x-x)/s

theorem wfGenic_window_information_limit {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (hx : x ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => ∫ w, wfObservedHeterozygosity (n:ℝ≥0) w ∂P) atTop
      (𝓝 (wfGenicLifetimeInformation s x)) := by
  by_cases hs : s=0
  · subst s
    simp only [wfGenicLifetimeInformation,ite_true,wfGenic_expected_neutral_path_information hP,
      NNReal.coe_natCast]
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const (x*(1-x))
  · simpa [wfGenicLifetimeInformation,hs,Function.comp_def] using
      (wfGenic_lifetime_expected_information hP hx hs).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ≥0)) atTop atTop)

theorem wfGenic_lifetime_integral {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (hx : x ∈ Icc 0 1) :
    Integrable wfLifetimeHeterozygosity P ∧
      (∫ w, wfLifetimeHeterozygosity w ∂P) = wfGenicLifetimeInformation s x := by
  have := hP.isProbabilityMeasure
  let H (n : ℕ) := wfObservedHeterozygosity (n:ℝ≥0)
  have hnn n : 0 ≤ᵐ[P] H n := hP.mem.mono fun w hw => (wfObservedHeterozygosity_bounds _ w hw).1
  have hi (n : ℕ) : Integrable (H n) P := by
    apply Integrable.of_bound (continuous_wfObservedHeterozygosity _).aestronglyMeasurable (n:ℝ)
    filter_upwards [hP.mem] with w hw
    have h := wfObservedHeterozygosity_bounds (n:ℝ≥0) w hw
    simpa only [H,Real.norm_eq_abs,abs_of_nonneg h.1,NNReal.coe_natCast] using h.2
  have hmono : ∀ᵐ w ∂P, Monotone (fun n => H n w) := by
    filter_upwards [hP.mem] with w hw i j hij
    let V (u : ℝ) := w u.toNNReal*(1-w u.toNNReal)
    have hW := w.continuous.comp continuous_real_toNNReal
    have hV : Continuous V := hW.mul (continuous_const.sub hW)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hV.intervalIntegrable (0:ℝ) i) (hV.intervalIntegrable (i:ℝ) j)
    have hplus : 0 ≤ ∫ u in (i:ℝ)..(j:ℝ), V u := intervalIntegral.integral_nonneg_of_forall
      (by exact_mod_cast hij) (fun u => mul_nonneg (hw _).1 (sub_nonneg.mpr (hw _).2))
    change (∫ u in (0:ℝ)..(i:ℝ), V u) ≤ ∫ u in (0:ℝ)..(j:ℝ), V u
    linarith
  have hpoint : ∀ᵐ w ∂P, Tendsto (fun n => H n w) atTop (𝓝 (wfLifetimeHeterozygosity w)) := by
    filter_upwards [wfGenic_eventually_lifetime_occupation hP] with w hw
    have h' := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ≥0)) atTop atTop).eventually hw
    exact tendsto_const_nhds.congr' (h'.mono fun _ h => h.symm)
  have hp : 0 ≤ᵐ[P] wfLifetimeHeterozygosity := by
    filter_upwards [hpoint,ae_all_iff.mpr hnn] with w hw h
    exact ge_of_tendsto' hw h
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (hmono.mono fun w h i j hij => ENNReal.ofReal_le_ofReal (h hij))
    (hpoint.mono fun w h => (ENNReal.continuous_ofReal.tendsto _).comp h)
  have hco (n : ℕ) : (∫⁻ w, ENNReal.ofReal (H n w) ∂P) = ENNReal.ofReal (∫ w, H n w ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (hnn n)).symm
  simp only [hco] at hlim
  have hfinite := tendsto_nhds_unique hlim ((ENNReal.continuous_ofReal.tendsto _).comp
    (wfGenic_window_information_limit hP hx))
  have hI : Integrable wfLifetimeHeterozygosity P :=
    (lintegral_ofReal_ne_top_iff_integrable measurable_wfLifetimeHeterozygosity.aestronglyMeasurable hp).mp
      (hfinite.trans_ne ENNReal.ofReal_ne_top)
  exact ⟨hI,tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hi hI hmono hpoint)
    (wfGenic_window_information_limit hP hx)⟩

theorem wfGenic_ultimate_mean {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (hx : x ∈ Icc 0 1) :
    (∫ w, wfUltimateFrequency w ∂P) = kimuraFixationFn s x := by
  obtain ⟨_,m,_,hm,_,hg⟩ := kimuraFixationFn_geometry s
  have hpos := (mul_nonneg hm.le hx.1).trans (hg x hx).2.2.1
  have hf : P wfFirstOneBeforeZero = ENNReal.ofReal (kimuraFixationFn s x) :=
    hP.first_one_before_zero_probability
  simp [wfUltimateFrequency,integral_indicator measurableSet_wfFirstOneBeforeZero,Measure.real,hf,hpos]

theorem wfGenic_full_lifetime_kl {s r x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) (hx : x ∈ Icc 0 1) :
    klDiv P Q = ENNReal.ofReal ((s-r)^2/2*wfGenicLifetimeInformation s x) := by
  have := hP.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  let K (w : C(ℝ≥0,ℝ)) := (s-r)*(wfUltimateFrequency w-x)-(s^2-r^2)/2*wfLifetimeHeterozygosity w
  let g := wfGenicLifetimeWeight r s x
  have hg : Measurable g := measurable_wfGenicLifetimeWeight r s x
  have hPQ : P = Q.withDensity g := wfGenic_lifetime_likelihood hQ hP
  have hac : P ≪ Q := hPQ ▸ withDensity_absolutelyContinuous Q g
  have hrn : P.rnDeriv Q =ᵐ[Q] g := by rw [hPQ]; exact Measure.rnDeriv_withDensity Q hg
  have hll : llr P Q =ᵐ[P] K := by
    filter_upwards [hac.ae_le hrn] with w hw
    rw [llr,hw,show g w = ENNReal.ofReal (Real.exp (K w)) from rfl,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp]
  have hF : Integrable wfUltimateFrequency P :=
    (integrable_const (1:ℝ)).indicator measurableSet_wfFirstOneBeforeZero
  obtain ⟨hH,hmean⟩ := wfGenic_lifetime_integral hP hx
  have hD := hF.sub (integrable_const x)
  have hK : Integrable K P := (hD.const_mul (s-r)).sub (hH.const_mul _)
  rw [klDiv_of_ac_of_integrable hac (hK.congr hll.symm),integral_congr_ae hll,
    show (∫ w, K w ∂P) = _ from integral_sub (hD.const_mul (s-r)) (hH.const_mul ((s^2-r^2)/2)),
    integral_const_mul,integral_const_mul,integral_sub hF (integrable_const x),hmean,
    wfGenic_ultimate_mean hP hx]
  simp only [integral_const,probReal_univ,one_smul,add_sub_cancel_right]
  have hd : kimuraFixationFn s x-x = s*wfGenicLifetimeInformation s x := by
    by_cases hs : s=0
    · simp [hs,kimuraFixationFn_zero_left]
    · simp only [wfGenicLifetimeInformation,ite_eq_right hs]
      field_simp
  rw [hd]
  congr 1
  ring

end Rhone.Statistics
