/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.GroundWeightMartingale

/-! # The selected martingale identities under a fixed-horizon neutral path tilt -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Function Rhone.Probability
open scoped NNReal ENNReal

theorem IsWrightFisherSelectionMutationInitialLaw.integral_groundTransition_tilt_of_stopped
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) {s t : ℝ≥0} (hst : s ≤ t)
    (F : C(ℝ≥0, ℝ) → ℝ) (hF : Measurable F) :
    (∫ w, F (stopContinuousPath s w) ∂P.withDensity
      (fun w => ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 t w))) =
      ∫ w, wfGroundTransitionWeight rho sigma theta1 theta2 s w *
        F (stopContinuousPath s w) ∂P := by
  let Q (v : ℝ≥0) := P.withDensity
    (fun w => ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 v w))
  have hS := continuous_stopContinuousPath s
  change (∫ w, F (stopContinuousPath s w) ∂Q t) = _
  rw [← integral_map hS.measurable.aemeasurable hF.aestronglyMeasurable,
    hP.groundTransition_stopped_projective sigma h1 h2 s t hst,
    integral_map hS.measurable.aemeasurable hF.aestronglyMeasurable]
  change (∫ w, F (stopContinuousPath s w) ∂P.withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_wfGroundTransitionWeight rho sigma theta1 theta2 s).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with w
  have hW : 0 ≤ wfGroundTransitionWeight rho sigma theta1 theta2 s w := (Real.exp_pos _).le
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hW]

private theorem stopContinuousPath_of_le {s t : ℝ≥0} (hst : s ≤ t)
    (w : C(ℝ≥0, ℝ)) :
    stopContinuousPath s (stopContinuousPath t w) = stopContinuousPath s w := by
  ext u
  exact congrArg w (min_eq_left ((min_le_right u s).trans hst))

private theorem integral_intervalIntegral_swap_of_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] (Q : Measure Ω) [IsFiniteMeasure Q] {s t : ℝ} (hst : s ≤ t)
    {F : Ω → ℝ → ℝ} (hF : Continuous (uncurry F)) {C : ℝ}
    (hC : ∀ᵐ w ∂Q, ∀ u ∈ Icc s t, ‖F w u‖ ≤ C) :
    (∫ w, (∫ u in s..t, F w u) ∂Q) = ∫ u in s..t, (∫ w, F w u ∂Q) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  apply integral_integral_swap
  apply Integrable.of_bound hF.aestronglyMeasurable C
  apply (Measure.ae_prod_iff_ae_ae (p := fun z => ‖uncurry F z‖ ≤ C)
    (measurableSet_le hF.measurable.norm measurable_const)).2
  filter_upwards [hC] with w hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hw u ⟨hu.1.le, hu.2⟩

private theorem continuous_groundTransitionWeight_uncurry (rho sigma theta1 theta2 : ℝ) :
    Continuous (fun wu : C(ℝ≥0, ℝ) × ℝ =>
      wfGroundTransitionWeight rho sigma theta1 theta2 wu.2.toNNReal wu.1) := by
  have hV : Continuous (wfGroundTransitionPotential rho sigma theta1 theta2) := by
    unfold wfGroundTransitionPotential wfSelectionGroundPotential
    fun_prop
  have hX : Continuous (fun wu : C(ℝ≥0, ℝ) × ℝ => wu.1 wu.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hJ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0)
    (f := fun (wu : C(ℝ≥0, ℝ) × ℝ) v => wfGroundTransitionPotential rho sigma theta1 theta2
      (wu.1 v.toNNReal))
    (hV.comp (hX.comp (continuous_fst.fst.prodMk continuous_snd)))
    ((NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_snd)
  unfold wfGroundTransitionWeight
  exact Real.continuous_exp.comp
    ((continuous_const.mul (hX.sub ((continuous_eval_const 0).comp continuous_fst))).sub hJ)

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_tilt_martingale_on_window
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) :
    let Q := P.withDensity (fun w =>
      ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 T w))
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t, wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f
        (w u.toNNReal)) * H (stopContinuousPath s w) ∂Q) = 0 := by
  intro Q
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure Q := hP.isProbabilityMeasure_groundTransition_tilt sigma h1 h2 T
  let Ω := C(ℝ≥0, ℝ)
  let Z := wfGroundTransitionWeight rho sigma theta1 theta2
  let G := wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f
  let Hs := H ∘ stopContinuousPath s
  have hHs : Continuous Hs := hH.comp (continuous_stopContinuousPath s)
  have hG : Continuous G := by
    have hfd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have := hfd.continuous_deriv_one
    have := hfd.continuous
    change Continuous (fun x => wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f x)
    simp only [wfSelectionMutationGenerator, wfGenerator]
    fun_prop
  let F (w : Ω) (u : ℝ) := G (w u.toNNReal) * Hs w
  have hF : Continuous (uncurry F) :=
    (hG.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).mul
      (hHs.comp continuous_fst)
  have hsupp : ∀ᵐ w ∂Q, ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous P _).ae_le hP.2.2.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  have hb (w : Ω) (hw : ∀ u, w u ∈ Icc (0 : ℝ) 1) (u : ℝ) : ‖F w u‖ ≤ C * B := by
    change ‖G (w u.toNNReal) * Hs w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC _ (hw _)) (hB _) (norm_nonneg _) hC0
  let R := |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 + |rho * sigma| / 4) * (T : ℝ)
  have hZb (w : Ω) (hw : ∀ u, w u ∈ Icc (0 : ℝ) 1) (u : ℝ≥0) (hu : u ≤ T) :
      ‖Z u w‖ ≤ Real.exp R := by
    have hn : 0 ≤ Z u w := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hn]
    refine (wfGroundTransitionWeight_bounds rho sigma h1 h2 u hw).2.trans (Real.exp_le_exp.mpr ?_)
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ (T : ℝ) from hu) (by
      have : 0 ≤ max theta1 theta2 := h1.trans (le_max_left ..)
      positivity)
  have hswapQ := integral_intervalIntegral_swap_of_uniform_bound Q
    (show (s : ℝ) ≤ t from hst) hF (hsupp.mono fun w hw u _ => hb w hw u)
  have hWc : Continuous (uncurry fun w u => Z u.toNNReal w * F w u) :=
    (continuous_groundTransitionWeight_uncurry rho sigma theta1 theta2).mul hF
  have hswapP := integral_intervalIntegral_swap_of_uniform_bound P
    (show (s : ℝ) ≤ t from hst) hWc (C := Real.exp R * (C * B))
    (hP.2.2.1.mono fun w hw u hu => by
      rw [norm_mul]
      exact mul_le_mul (hZb w hw _ ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans htT))
        (hb w hw u) (norm_nonneg _) (Real.exp_pos _).le)
  have hTest (k : ℝ → ℝ) (hk : Continuous k) (u : ℝ≥0) (hsu : s ≤ u) (hu : u ≤ T) :
      (∫ w, k (w u) * Hs w ∂Q) = ∫ w, Z u w * (k (w u) * Hs w) ∂P := by
    have he := hP.integral_groundTransition_tilt_of_stopped sigma h1 h2 hu
      (fun w => k (w u) * Hs w) ((hk.comp (continuous_eval_const u)).mul hHs).measurable
    simp_rw [show ∀ w : Ω, stopContinuousPath u w u = w u from
      fun w => congrArg w (min_self u), show ∀ w : Ω, Hs (stopContinuousPath u w) = Hs w from
      fun w => congrArg H (stopContinuousPath_of_le hsu w)] at he
    exact he
  have hDrift : (∫ w, (∫ u in (s : ℝ)..t, F w u) ∂Q) =
      ∫ w, (∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u) ∂P := by
    rw [hswapQ, hswapP]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
    exact hTest G hG u.toNNReal (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1)]
      exact hu.1) ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans htT)
  have hEndQ (u : ℝ≥0) : Integrable (fun w => f (w u) * Hs w) Q := by
    apply Integrable.of_bound ((hf.continuous.comp (continuous_eval_const u)).mul
      hHs).aestronglyMeasurable (D * B)
    filter_upwards [hsupp] with w hw
    change ‖f (w u) * Hs w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hD _ (hw _)) (hB _) (norm_nonneg _) hD0
  have hEndP (u : ℝ≥0) (hu : u ≤ T) : Integrable (fun w => Z u w * (f (w u) * Hs w)) P := by
    apply Integrable.of_bound ((continuous_wfGroundTransitionWeight rho sigma theta1 theta2 u).mul
      ((hf.continuous.comp (continuous_eval_const u)).mul hHs)).aestronglyMeasurable
      (Real.exp R * (D * B))
    filter_upwards [hP.2.2.1] with w hw
    change ‖Z u w * (f (w u) * Hs w)‖ ≤ _
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hZb w hw u hu)
      (mul_le_mul (hD _ (hw _)) (hB _) (norm_nonneg _) hD0)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hIntQ : Integrable (fun w => ∫ u in (s : ℝ)..t, F w u) Q := by
    apply Integrable.of_bound
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hF (s : ℝ) (t : ℝ)).aestronglyMeasurable (C * B * |(t : ℝ) - s|)
    filter_upwards [hsupp] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb w hw u
  have hIntP : Integrable (fun w => ∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u) P := by
    apply Integrable.of_bound
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hWc (s : ℝ) (t : ℝ)).aestronglyMeasurable
      (Real.exp R * (C * B) * |(t : ℝ) - s|)
    filter_upwards [hP.2.2.1] with w hw
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)]
    intro u hu
    rw [norm_mul]
    exact mul_le_mul (hZb w hw _ ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans htT))
      (hb w hw u) (norm_nonneg _) (Real.exp_pos _).le
  have hrewriteQ (w : Ω) :
      (f (w t) - f (w s) - (∫ u in (s : ℝ)..t, G (w u.toNNReal))) * Hs w =
      f (w t) * Hs w - f (w s) * Hs w - ∫ u in (s : ℝ)..t, F w u := by
    simp only [F, intervalIntegral.integral_mul_const, sub_mul]
  have hrewriteP (w : Ω) :
      (Z t w * f (w t) - Z s w * f (w s) -
        (∫ u in (s : ℝ)..t, Z u.toNNReal w * G (w u.toNNReal))) * Hs w =
      Z t w * (f (w t) * Hs w) - Z s w * (f (w s) * Hs w) -
        ∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u := by
    simp only [F, ← mul_assoc, intervalIntegral.integral_mul_const, sub_mul]
  have hWeighted := hP.groundTransition_dynkin sigma h1 h2 hf s t hst H hH hB
  change (∫ w, (f (w t) - f (w s) - (∫ u in (s : ℝ)..t, G (w u.toNNReal))) * Hs w ∂Q) = 0
  change (∫ w, (Z t w * f (w t) - Z s w * f (w s) -
    (∫ u in (s : ℝ)..t, Z u.toNNReal w * G (w u.toNNReal))) * Hs w ∂P) = 0 at hWeighted
  simp_rw [hrewriteP] at hWeighted
  rw [integral_sub (f := fun w => Z t w * (f (w t) * Hs w) - Z s w * (f (w s) * Hs w))
    (g := fun w => ∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u)
    ((hEndP t htT).sub (hEndP s (hst.trans htT))) hIntP,
    integral_sub (hEndP t htT) (hEndP s (hst.trans htT))] at hWeighted
  simp_rw [hrewriteQ]
  rw [integral_sub (f := fun w => f (w t) * Hs w - f (w s) * Hs w)
    (g := fun w => ∫ u in (s : ℝ)..t, F w u) ((hEndQ t).sub (hEndQ s)) hIntQ,
    integral_sub (hEndQ t) (hEndQ s),
    hTest f hf.continuous t hst htT, hTest f hf.continuous s le_rfl (hst.trans htT), hDrift]
  exact hWeighted

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_tilt_initial_marginal
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    (P.withDensity (fun w =>
      ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 T w))).map
      (fun w => w 0) = μ := by
  let Q (u : ℝ≥0) := P.withDensity (fun w =>
    ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 u w))
  let E : C(ℝ≥0, ℝ) → ℝ := fun w => w 0
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hS := (continuous_stopContinuousPath (0 : ℝ≥0)).measurable
  have hProject : (Q T).map (stopContinuousPath 0) = (Q 0).map (stopContinuousPath 0) :=
    hP.groundTransition_stopped_projective sigma h1 h2 0 T zero_le
  have hStop : E ∘ stopContinuousPath 0 = E := by
    funext w
    change w (min 0 0) = w 0
    rw [min_self]
  have hZero : Q 0 = P := by simp [Q, wfGroundTransitionWeight, withDensity_const]
  have hh := congrArg (Measure.map E) hProject
  simp only [Measure.map_map hE hS, hStop, hZero] at hh
  exact hh.trans hP.2.1

theorem IsWrightFisherSelectionMutationInitialLaw.integral_neutral_groundWeight_tilt_of_stopped
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) {s t : ℝ≥0} (hst : s ≤ t)
    (F : C(ℝ≥0, ℝ) → ℝ) (hF : Measurable F) :
    (∫ w, F (stopContinuousPath s w) ∂P.withDensity
      (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 t w))) =
      ∫ w, wfSelectionGroundWeight sigma theta1 theta2 s w * F (stopContinuousPath s w) ∂P := by
  simpa only [wfGroundTransitionWeight_zero_source] using
    hP.integral_groundTransition_tilt_of_stopped sigma h1 h2 hst F hF

theorem IsWrightFisherSelectionMutationInitialLaw.groundWeight_tilt_martingale_on_window
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) :
    let Q := P.withDensity (fun w =>
      ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 T w))
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t, wfSelectionMutationGenerator sigma theta1 theta2 f
        (w u.toNNReal)) * H (stopContinuousPath s w) ∂Q) = 0 := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.groundTransition_tilt_martingale_on_window sigma h1 h2 hf hst htT H hH hB

theorem IsWrightFisherSelectionMutationInitialLaw.groundWeight_tilt_initial_marginal
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    (P.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 T w))).map
      (fun w => w 0) = μ := by
  simpa only [wfGroundTransitionWeight_zero_source] using
    hP.groundTransition_tilt_initial_marginal sigma h1 h2 T

end Rhone.Diffusion
