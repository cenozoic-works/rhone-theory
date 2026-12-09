/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherNeutralPathInformation
public import Rhone.Diffusion.WrightFisher.Selection.FixationProbability

/-! # What remains observable after the selected population fixes -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.Diffusion Rhone.Probability MeasureTheory Filter Topology Set InformationTheory
open scoped NNReal ENNReal

noncomputable def wfUltimateFrequency (w : C(ℝ≥0,ℝ)) : ℝ :=
  wfFirstOneBeforeZero.indicator (fun _ => 1) w

theorem measurable_wfUltimateFrequency : Measurable wfUltimateFrequency :=
  measurable_const.indicator measurableSet_wfFirstOneBeforeZero

theorem wfGenic_eventually_absorbed_observation {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) :
    ∀ᵐ w ∂P, ∀ᶠ T : ℝ≥0 in atTop, w T = wfUltimateFrequency w ∧ stopContinuousPath T w = w := by
  filter_upwards [hP.boundary_absorbing_ae,hP.boundary_hit_ae] with w ha hh
  obtain ⟨u,hu⟩ := hh
  have stable : ∀ v, u ≤ v → w v = w u := by
    rcases hu with h | h
    · exact fun v hv => (ha.1 u v hv h).trans h.symm
    · exact fun v hv => (ha.2 u v hv h).trans h.symm
  have hfinal : w u = wfUltimateFrequency w := by
    by_cases hF : w ∈ wfFirstOneBeforeZero
    · obtain ⟨v,hv,hpre⟩ := hF
      rw [wfUltimateFrequency,indicator_of_mem (show w ∈ wfFirstOneBeforeZero from ⟨v,hv,hpre⟩)]
      rcases le_total u v with h | h
      · exact (stable v h).symm.trans hv
      · exact ha.2 v u h hv
    · rw [wfUltimateFrequency,indicator_of_notMem hF]
      rcases hu with h | h
      · exact h
      · exfalso
        apply hF
        exact ⟨u,h, fun v hv hv0 => by linarith [ha.1 v u hv hv0]⟩
  filter_upwards [eventually_ge_atTop u] with T hT
  refine ⟨(stable T hT).trans hfinal,?_⟩
  ext v
  change w (min v T) = w v
  rcases le_total v T with hv | hv
  · rw [min_eq_left hv]
  · rw [min_eq_right hv,stable T hT,stable v (hT.trans hv)]

theorem wfGenic_mean_frequency_tendsto_fixation {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (hx : x ∈ Icc 0 1) :
    Tendsto (fun T : ℝ≥0 => ∫ w, w T ∂P) atTop (𝓝 (kimuraFixationFn s x)) := by
  have := hP.isProbabilityMeasure
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := (atTop : Filter ℝ≥0))
    (F := fun t (w : C(ℝ≥0,ℝ)) => w t) (f := wfUltimateFrequency) (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => (continuous_eval_const t).aestronglyMeasurable)
    (Eventually.of_forall fun t => hP.mem.mono fun w hw => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hw t).1] using (hw t).2)
    (integrable_const (1:ℝ)) ((wfGenic_eventually_absorbed_observation hP).mono
      fun w hw => tendsto_const_nhds.congr' (hw.mono fun _ h => h.1.symm))
  obtain ⟨_,m,_,hm,_,hg⟩ := kimuraFixationFn_geometry s
  have hpos := (mul_nonneg hm.le hx.1).trans (hg x hx).2.2.1
  have hf : P wfFirstOneBeforeZero = ENNReal.ofReal (kimuraFixationFn s x) :=
    hP.first_one_before_zero_probability
  have he : (∫ w, wfUltimateFrequency w ∂P) = kimuraFixationFn s x := by
    simp [wfUltimateFrequency,integral_indicator measurableSet_wfFirstOneBeforeZero,Measure.real,hf,hpos]
  rwa [he] at hlim

theorem wfGenic_lifetime_expected_information {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (hx : x ∈ Icc 0 1) (hs : s ≠ 0) :
    Tendsto (fun T : ℝ≥0 => ∫ w, wfObservedHeterozygosity T w ∂P) atTop
      (𝓝 ((kimuraFixationFn s x-x)/s)) := by
  have h := ((wfGenic_mean_frequency_tendsto_fixation hP hx).sub_const x).div_const s
  apply h.congr'
  filter_upwards with t
  rw [wfGenic_mean_displacement hP t]
  field_simp

private theorem wfGenic_stopped_weighted_event_tendsto {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (a : ℝ≥0 → C(ℝ≥0,ℝ) → ℝ≥0∞) (b : C(ℝ≥0,ℝ) → ℝ≥0∞)
    (ha : ∀ T, Measurable (a T)) (c : ℝ)
    (hb : ∀ T, ∀ᵐ w ∂P, a T w ≤ ENNReal.ofReal c)
    (hlt : ∀ᵐ w ∂P, ∀ᶠ T in atTop, a T w = b w)
    (A : Set C(ℝ≥0,ℝ)) (hA : MeasurableSet A) :
    Tendsto (fun T => ((P.withDensity (a T)).map (stopContinuousPath T)) A) atTop
      (𝓝 ((P.withDensity b) A)) := by
  have := hP.isProbabilityMeasure
  let B (T : ℝ≥0) := (stopContinuousPath T) ⁻¹' A
  have hB (T : ℝ≥0) : MeasurableSet (B T) := (continuous_stopContinuousPath T).measurable hA
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := P)
    (l := (atTop : Filter ℝ≥0)) (F := fun u => (B u).indicator (a u))
    (f := A.indicator b) (fun _ => ENNReal.ofReal c)
    (Eventually.of_forall fun T => (ha T).indicator (hB T))
    (Eventually.of_forall fun T => (hb T).mono fun w hw => by
      by_cases h : w ∈ B T
      · simpa only [indicator_of_mem h] using hw
      · simp [h])
    (by simp)
    (by
      filter_upwards [wfGenic_eventually_absorbed_observation hP,hlt] with w hw hwt
      apply tendsto_const_nhds.congr'
      filter_upwards [hw,hwt] with T hST hAeq
      by_cases h : w ∈ A
      · have h' : w ∈ B T := by simpa only [B,mem_preimage,hST.2] using h
        simp only [indicator_of_mem h,indicator_of_mem h',hAeq]
      · have h' : w ∉ B T := by simpa only [B,mem_preimage,hST.2] using h
        simp only [indicator_of_notMem h,indicator_of_notMem h'])
  simpa only [lintegral_indicator (hB _),lintegral_indicator hA,Measure.map_apply
    (continuous_stopContinuousPath _).measurable hA,withDensity_apply _ (hB _),withDensity_apply _ hA,B] using hlim

theorem wfGenic_opposite_sign_lifetime {σ x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x Q) :
    Q = P.withDensity (fun w => ENNReal.ofReal (Real.exp (2*σ*(wfUltimateFrequency w-x)))) := by
  ext A hA
  let f (y : ℝ) := ENNReal.ofReal (Real.exp (2*σ*(y-x)))
  have hf : Measurable f := by unfold f; fun_prop
  have hright := wfGenic_stopped_weighted_event_tendsto hP (fun T w => f (w T))
    (fun w => f (wfUltimateFrequency w)) (fun T => hf.comp (ContinuousMap.measurable_eval T))
    (Real.exp (|2*σ| *(1+|x|))) (fun T => hP.mem.mono fun w hw => by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hdist : |w T-x| ≤ 1+|x| := by
        calc
          _ ≤ |w T-(0:ℝ)| + |0-x| := abs_sub_le _ _ _
          _ ≤ _ := by simpa [abs_of_nonneg (hw T).1] using (hw T).2
      calc
        _ ≤ |2*σ*(w T-x)| := le_abs_self _
        _ = |2*σ| *|w T-x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist (abs_nonneg _))
    ((wfGenic_eventually_absorbed_observation hP).mono fun w hw => hw.mono fun T h => congrArg f h.1)
    A hA
  have hleft := wfGenic_stopped_weighted_event_tendsto hQ (fun _ _ => 1) (fun _ => 1)
    (fun _ => measurable_const) 1 (fun _ => ae_of_all _ fun _ => by simp)
    (ae_of_all _ fun _ => Eventually.of_forall fun _ => rfl) A hA
  simp only [withDensity_const,one_smul] at hleft
  have he (T : ℝ≥0) : Q.map (stopContinuousPath T) =
      (P.withDensity (fun w => f (w T))).map (stopContinuousPath T) := wfGenic_opposite_sign_stopped hP hQ T
  simp only [← he] at hright
  exact tendsto_nhds_unique hleft hright

theorem wfGenic_fixation_outcome_signed_bridge {σ x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x Q) :
    ProbabilityTheory.condDistrib id wfUltimateFrequency Q =ᵐ[Q.map wfUltimateFrequency]
      ProbabilityTheory.condDistrib id wfUltimateFrequency P := by
  exact condDistrib_same_of_observed_density wfUltimateFrequency id measurable_wfUltimateFrequency
    measurable_id (fun y => ENNReal.ofReal (Real.exp (2*σ*(y-x)))) (by fun_prop)
    (wfGenic_opposite_sign_lifetime hP hQ)

noncomputable def wfLifetimeHeterozygosity (w : C(ℝ≥0,ℝ)) : ℝ :=
  limsup (fun n : ℕ => wfObservedHeterozygosity (n:ℝ≥0) w) atTop

theorem measurable_wfLifetimeHeterozygosity : Measurable wfLifetimeHeterozygosity :=
  Measurable.limsup (fun n : ℕ => (continuous_wfObservedHeterozygosity (n:ℝ≥0)).measurable)

theorem wfGenic_eventually_lifetime_occupation {s x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) :
    ∀ᵐ w ∂P, ∀ᶠ T : ℝ≥0 in atTop, wfObservedHeterozygosity T w = wfLifetimeHeterozygosity w := by
  filter_upwards [hP.boundary_absorbing_ae,hP.boundary_hit_ae] with w ha hh
  obtain ⟨u,hu⟩ := hh
  let V (v : ℝ) := w v.toNNReal*(1-w v.toNNReal)
  have hW := w.continuous.comp continuous_real_toNNReal
  have hc : Continuous V := hW.mul (continuous_const.sub hW)
  have hv (v : ℝ) (h : (u:ℝ) ≤ v) : V v = 0 := by
    have huv : u ≤ v.toNNReal := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (u.coe_nonneg.trans h)]
      exact h
    rcases hu with h0 | h1
    · simp [V,ha.1 _ _ huv h0]
    · simp [V,ha.2 _ _ huv h1]
  have hstab (t : ℝ≥0) (ht : u ≤ t) : wfObservedHeterozygosity t w = wfObservedHeterozygosity u w := by
    have h₀ : (∫ v in (u:ℝ)..(t:ℝ), V v) = 0 := by
      calc _ = ∫ _ in (u:ℝ)..(t:ℝ), (0:ℝ) := by
                apply intervalIntegral.integral_congr
                intro v hv'
                exact hv v ((le_inf (le_refl (u:ℝ)) (show (u:ℝ) ≤ t from ht)).trans hv'.1)
           _ = 0 := by simp
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (0:ℝ) u) (hc.intervalIntegrable (u:ℝ) t)
    rw [h₀,add_zero] at hsum
    exact hsum.symm
  have hn : ∀ᶠ n : ℕ in atTop, u ≤ (n:ℝ≥0) := by
    filter_upwards [eventually_ge_atTop ⌈(u:ℝ)⌉₊] with n hn
    exact_mod_cast (Nat.le_ceil (u:ℝ)).trans (show (⌈(u:ℝ)⌉₊:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)
  have hev : ∀ᶠ n : ℕ in atTop, wfObservedHeterozygosity (n:ℝ≥0) w = wfObservedHeterozygosity u w :=
    hn.mono (fun n hu => hstab n hu)
  have heq : wfLifetimeHeterozygosity w = wfObservedHeterozygosity u w :=
    (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq
  filter_upwards [eventually_ge_atTop u] with T hT
  exact (hstab T hT).trans heq.symm

noncomputable def wfGenicLifetimeWeight (s r x : ℝ) (w : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((r-s)*(wfUltimateFrequency w-x)-(r^2-s^2)/2*wfLifetimeHeterozygosity w))

theorem measurable_wfGenicLifetimeWeight (s r x : ℝ) : Measurable (wfGenicLifetimeWeight s r x) := by
  unfold wfGenicLifetimeWeight
  have := measurable_wfUltimateFrequency
  have := measurable_wfLifetimeHeterozygosity
  fun_prop

private theorem wfGenic_lifetime_increasing_magnitude {s r x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) (hsr : s^2 ≤ r^2) :
    Q = P.withDensity (wfGenicLifetimeWeight s r x) := by
  ext A hA
  let a (T : ℝ≥0) (w : C(ℝ≥0,ℝ)) := ENNReal.ofReal (Real.exp
    ((r-s)*(w T-x)-(r^2-s^2)/2*wfObservedHeterozygosity T w))
  have ha (T : ℝ≥0) : Measurable (a T) := by
    exact ((continuous_const.mul ((continuous_eval_const T).sub continuous_const)).sub
      (continuous_const.mul (continuous_wfObservedHeterozygosity T))).rexp.measurable.ennreal_ofReal
  have hb (T : ℝ≥0) : ∀ᵐ w ∂P, a T w ≤ ENNReal.ofReal (Real.exp (|r-s| * (1+|x|))) := by
    filter_upwards [hP.mem] with w hw
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := (wfObservedHeterozygosity_bounds T w hw).1
    have hdist : |w T-x| ≤ 1+|x| := by
      calc
        _ ≤ |w T-(0:ℝ)| + |0-x| := abs_sub_le _ _ _
        _ ≤ _ := by simpa [abs_of_nonneg (hw T).1] using (hw T).2
    calc
      _ ≤ (r-s)*(w T-x) := sub_le_self _ (mul_nonneg (by linarith) hh)
      _ ≤ |(r-s)*(w T-x)| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
  have hlim := wfGenic_stopped_weighted_event_tendsto hP a (wfGenicLifetimeWeight s r x) ha _ hb
    (by
      filter_upwards [wfGenic_eventually_absorbed_observation hP,wfGenic_eventually_lifetime_occupation hP]
        with w hf hh
      filter_upwards [hf,hh] with T hT hH
      simp only [a,wfGenicLifetimeWeight,hT.1,hH]) A hA
  have hq := wfGenic_stopped_weighted_event_tendsto hQ (fun _ _ => 1) (fun _ => 1)
    (fun _ => measurable_const) 1 (fun _ => ae_of_all _ fun _ => by simp)
    (ae_of_all _ fun _ => Eventually.of_forall fun _ => rfl) A hA
  simp only [withDensity_const,one_smul] at hq
  have he (T : ℝ≥0) : Q.map (stopContinuousPath T) = (P.withDensity (a T)).map (stopContinuousPath T) :=
    wfGenic_path_likelihood hP hQ T
  simp only [← he] at hlim
  exact tendsto_nhds_unique hq hlim

theorem wfGenic_lifetime_likelihood {s r x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) :
    Q = P.withDensity (wfGenicLifetimeWeight s r x) := by
  rcases le_total (s^2) (r^2) with h | h
  · exact wfGenic_lifetime_increasing_magnitude hP hQ h
  · rw [wfGenic_lifetime_increasing_magnitude hQ hP h]
    have he (w : C(ℝ≥0,ℝ)) : wfGenicLifetimeWeight s r x w = (wfGenicLifetimeWeight r s x w)⁻¹ := by
      unfold wfGenicLifetimeWeight
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg]
      congr 2
      ring
    rw [show wfGenicLifetimeWeight s r x = (fun w => (wfGenicLifetimeWeight r s x w)⁻¹) from funext he]
    exact (withDensity_inv_same (measurable_wfGenicLifetimeWeight r s x)
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)).symm

theorem wfGenic_lifetime_selection_bridge {s r x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) :
    let X (w : C(ℝ≥0,ℝ)) := (wfUltimateFrequency w,wfLifetimeHeterozygosity w)
    ProbabilityTheory.condDistrib id X Q =ᵐ[Q.map X] ProbabilityTheory.condDistrib id X P := by
  dsimp only
  apply condDistrib_same_of_observed_density _ id
    (measurable_wfUltimateFrequency.prodMk measurable_wfLifetimeHeterozygosity) measurable_id
    (fun y : ℝ × ℝ => ENNReal.ofReal (Real.exp ((r-s)*(y.1-x)-(r^2-s^2)/2*y.2))) (by fun_prop)
  exact wfGenic_lifetime_likelihood hP hQ

end Rhone.Statistics
