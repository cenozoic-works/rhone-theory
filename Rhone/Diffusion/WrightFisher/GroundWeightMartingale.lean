/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.AdaptedIntegralFactor
public import Rhone.Diffusion.WrightFisher.StoppedPathDynkin
public import Rhone.Diffusion.WrightFisher.GroundTransition

/-! # Weighted Dynkin identities for the Wright–Fisher ground-state factor -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Function Rhone.Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_dynkin
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) :
    (∫ w, (wfGroundTransitionWeight rho sigma theta1 theta2 t w * f (w t) -
      wfGroundTransitionWeight rho sigma theta1 theta2 s w * f (w s) -
      ∫ u in (s : ℝ)..t, wfGroundTransitionWeight rho sigma theta1 theta2 u.toNNReal w *
        wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f (w u.toNNReal)) *
      H (stopContinuousPath s w) ∂P) = 0 := by
  let : IsProbabilityMeasure P := hP.1
  let Ω := C(ℝ≥0, ℝ)
  let V := wfGroundTransitionPotential rho sigma theta1 theta2
  let K := sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 + |rho * sigma| / 4
  have hK : 0 ≤ K := by
    have : 0 ≤ max theta1 theta2 := h1.trans (le_max_left ..)
    dsimp only [K]
    positivity
  have hBc : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let X (w : Ω) (u : ℝ) := clampUnit (w u.toNNReal)
  let g (x : ℝ) := Real.exp (sigma * x) * f x
  let G := wfSelectionMutationGenerator rho theta1 theta2 g
  let J (w : Ω) (u : ℝ) := ∫ v in 0..u, V (X w v)
  let A (w : Ω) (u : ℝ) := H (stopContinuousPath s w) *
    Real.exp (-sigma * X w 0 - J w u)
  let a (w : Ω) (u : ℝ) := -V (X w u) * A w u
  let Y (w : Ω) (u : ℝ) := g (X w u)
  let L (w : Ω) (u : ℝ) := G (X w u)
  have hX : Continuous (uncurry X) := continuous_clampUnit.comp
    (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hV : Continuous V := by
    unfold V wfGroundTransitionPotential wfSelectionGroundPotential
    fun_prop
  have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
  have hG : Continuous G := by
    have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have := hgd.continuous_deriv_one
    have := hgd.continuous
    change Continuous (fun x => wfSelectionMutationGenerator rho theta1 theta2 g x)
    simp only [wfSelectionMutationGenerator, wfGenerator]
    fun_prop
  have hJ : Continuous (uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0)
      (f := fun (wu : Ω × ℝ) v => V (X wu.1 v))
      (hV.comp (hX.comp (continuous_fst.fst.prodMk continuous_snd))) continuous_snd
  have hA : Continuous (uncurry A) := by
    have hHc := hH.comp (continuous_stopContinuousPath s)
    have hX0 : Continuous (fun w : Ω => X w 0) :=
      hX.comp (continuous_id.prodMk continuous_const)
    change Continuous (fun p : Ω × ℝ => H (stopContinuousPath s p.1) *
      Real.exp (-sigma * X p.1 0 - J p.1 p.2))
    exact (hHc.comp continuous_fst).mul (Real.continuous_exp.comp
      ((continuous_const.mul (hX0.comp continuous_fst)).sub hJ))
  have ha : Continuous (uncurry a) := (hV.comp hX).neg.mul hA
  have hAd (w : Ω) (u : ℝ) : HasDerivAt (A w) (a w u) u := by
    have hw : Continuous (fun v => V (X w v)) :=
      hV.comp (hX.comp (continuous_const.prodMk continuous_id))
    have hj : HasDerivAt (J w) (V (X w u)) u := (hw.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hd := (((hasDerivAt_const u (-sigma * X w 0)).sub hj).exp).const_mul
      (H (stopContinuousPath s w))
    apply hd.congr_deriv
    simp only [a, A, Pi.sub_apply, zero_sub]
    ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  have hAb (w : Ω) (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      ‖A w u‖ ≤ B * Real.exp (|sigma| + K * (t : ℝ)) := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    have hJb : |J w u| ≤ K * u := by
      simpa only [J, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
          (f := fun v => V (X w v)) (C := K) (fun v _ => by
            rw [Real.norm_eq_abs]
            exact wfGroundTransitionPotential_abs_le rho sigma h1 h2 (clampUnit_mem _)))
    have hLin : -sigma * X w 0 - J w u ≤ |sigma| + K * (t : ℝ) := by
      have hx := clampUnit_mem (w (0 : ℝ).toNNReal)
      have hp : |-sigma * X w 0| ≤ |sigma| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hx.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hx.2
      linarith [le_abs_self (-sigma * X w 0), neg_le_abs (J w u),
        mul_le_mul_of_nonneg_left hu.2 hK]
    rw [show ‖A w u‖ = ‖H (stopContinuousPath s w)‖ *
      Real.exp (-sigma * X w 0 - J w u) by
        simp only [A, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
    exact mul_le_mul (hB _) (Real.exp_le_exp.mpr hLin) (Real.exp_pos _).le hBc
  have hab (w : Ω) (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      ‖a w u‖ ≤ K * (B * Real.exp (|sigma| + K * (t : ℝ))) := by
    rw [show ‖a w u‖ = |V (X w u)| * ‖A w u‖ by simp [a, Real.norm_eq_abs]]
    exact mul_le_mul (wfGroundTransitionPotential_abs_le rho sigma h1 h2 (clampUnit_mem _))
      (hAb w u hu) (norm_nonneg _) hK
  have hstop (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) (w : Ω) :
      A (stopContinuousPath u.toNNReal w) u = A w u ∧
        a (stopContinuousPath u.toNNReal w) u = a w u := by
    have hs0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
      exact hu.1
    have hcut (v : ℝ) (hv : v ≤ u) : X (stopContinuousPath u.toNNReal w) v = X w v :=
      congrArg clampUnit (congrArg w (min_eq_left (Real.toNNReal_le_toNNReal hv)))
    have hS : stopContinuousPath s (stopContinuousPath u.toNNReal w) = stopContinuousPath s w := by
      ext v
      exact congrArg w (min_eq_left ((min_le_right v s).trans hsu))
    have hI : J (stopContinuousPath u.toNNReal w) u = J w u := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hs0] at hv
      exact congrArg V (hcut v hv.2)
    have hEq : A (stopContinuousPath u.toNNReal w) u = A w u := by
      simp only [A, hS, hcut 0 hs0, hI]
    exact ⟨hEq, by simp only [a, hEq, hcut u le_rfl]⟩
  have htest (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) (F : Ω → ℝ)
      (hF : Measurable F) (b : ℝ) (hb : ∀ w, |F w| ≤ b)
      (hFstop : ∀ w, F (stopContinuousPath u.toNNReal w) = F w) :
      (∫ w, F w * (Y w t - Y w u - ∫ v in u..(t : ℝ), L w v) ∂P) = 0 := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have h := hP.integral_dynkin_mul_stopped_path hg u.toNNReal t hut F hF b hb
    rw [Real.coe_toNNReal _ hu0] at h
    simp_rw [hFstop] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hP.2.2.1] with w hw
    have hcut (v : ℝ) : X w v = w v.toNNReal := clampUnit_of_mem (hw _)
    simp only [Y, L, G, hcut, Real.toNNReal_coe, mul_comm]
  have hCore := integral_dynkin_mul_integral_factor
    (P := P) (s := (s : ℝ)) (t := (t : ℝ)) (Y := Y) (L := L) (a := a) (A := A)
    (show (s : ℝ) ≤ t from hst)
    (hg.continuous.comp hX) (hG.comp hX) ha
    (hA.comp (continuous_id.prodMk continuous_const)) hAd hD0
    (mul_nonneg hK (mul_nonneg hBc (Real.exp_pos _).le))
    (ae_of_all _ fun w u _ => hC _ (clampUnit_mem _))
    (ae_of_all _ fun w u _ => hD _ (clampUnit_mem _))
    (ae_of_all _ hab)
    (ae_of_all _ fun w => hAb w s ⟨le_rfl, hst⟩)
    (htest s ⟨le_rfl, hst⟩ (fun w => A w s)
      (hA.comp (continuous_id.prodMk continuous_const)).measurable _
      (fun w => by simpa only [Real.norm_eq_abs] using hAb w s ⟨le_rfl, hst⟩)
      (fun w => (hstop s ⟨le_rfl, hst⟩ w).1))
    (fun u hu => htest u hu (fun w => a w u)
      (ha.comp (continuous_id.prodMk continuous_const)).measurable _
      (fun w => by simpa only [Real.norm_eq_abs] using hab w u hu)
      (fun w => (hstop u hu w).2))
  refine (integral_congr_ae ?_).trans hCore
  filter_upwards [hP.2.2.1] with w hw
  have hx (u : ℝ) : X w u = w u.toNNReal := clampUnit_of_mem (hw _)
  have hfactor (u : ℝ) (hu : 0 ≤ u) :
      A w u * Real.exp (sigma * X w u) =
        H (stopContinuousPath s w) *
          wfGroundTransitionWeight rho sigma theta1 theta2 u.toNNReal w := by
    unfold A wfGroundTransitionWeight
    rw [Real.coe_toNNReal _ hu, mul_assoc, ← Real.exp_add]
    simp only [hx, Real.toNNReal_zero]
    rw [show -sigma * w 0 - J w u + sigma * w u.toNNReal =
      sigma * (w u.toNNReal - w 0) - J w u by ring]
    simp only [J, hx, V]
  have hY (u : ℝ) (hu : 0 ≤ u) :
      A w u * Y w u = (H (stopContinuousPath s w) *
        wfGroundTransitionWeight rho sigma theta1 theta2 u.toNNReal w) * f (w u.toNNReal) := by
    rw [show A w u * Y w u = (A w u * Real.exp (sigma * X w u)) * f (X w u) by
      simp only [Y, g, mul_assoc]]
    rw [hfactor u hu, hx]
  have hL (u : ℝ) (hu : 0 ≤ u) :
      a w u * Y w u + A w u * L w u = H (stopContinuousPath s w) *
        (wfGroundTransitionWeight rho sigma theta1 theta2 u.toNNReal w *
          wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f (w u.toNNReal)) := by
    simp only [a, L, G, wfSelectionMutationGenerator_groundTransition_mul rho sigma theta1 theta2
      hf,
      Y, g]
    rw [show (-V (X w u) * A w u) * (Real.exp (sigma * X w u) * f (X w u)) +
        A w u * (Real.exp (sigma * X w u) *
          (wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f (X w u) +
            V (X w u) * f (X w u))) =
        (A w u * Real.exp (sigma * X w u)) *
          wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f (X w u) by ring]
    rw [hfactor u hu, hx, mul_assoc]
  have hi : (∫ u in (s : ℝ)..(t : ℝ), a w u * Y w u + A w u * L w u) =
      H (stopContinuousPath s w) * ∫ u in (s : ℝ)..(t : ℝ),
        wfGroundTransitionWeight rho sigma theta1 theta2 u.toNNReal w *
          wfSelectionMutationGenerator (rho + sigma) theta1 theta2 f (w u.toNNReal) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
    exact hL u (s.coe_nonneg.trans hu.1)
  rw [hY t t.coe_nonneg, hY s s.coe_nonneg, hi]
  simp only [Real.toNNReal_coe]
  ring

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_martingale
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (s t : ℝ≥0) (hst : s ≤ t)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) :
    (∫ w, (wfGroundTransitionWeight rho sigma theta1 theta2 t w -
      wfGroundTransitionWeight rho sigma theta1 theta2 s w) *
        H (stopContinuousPath s w) ∂P) = 0 := by
  simpa [wfSelectionMutationGenerator, wfGenerator] using
    hP.groundTransition_dynkin sigma h1 h2 (f := fun _ => 1) contDiff_const s t hst H hH hB

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_integral_eq_one
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0) :
    (∫ w, wfGroundTransitionWeight rho sigma theta1 theta2 t w ∂P) = 1 := by
  let : IsProbabilityMeasure P := hP.1
  have hb := hP.groundTransition_martingale sigma h1 h2 0 t zero_le
    (fun _ => 1) continuous_const (B := 1) (by simp)
  have hzero (w : C(ℝ≥0, ℝ)) : wfGroundTransitionWeight rho sigma theta1 theta2 0 w = 1 := by
    simp [wfGroundTransitionWeight]
  simp only [hzero, mul_one] at hb
  let radius := |sigma| +
      (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 + |rho * sigma| / 4) * (t : ℝ)
  have hi : Integrable (wfGroundTransitionWeight rho sigma theta1 theta2 t) P := by
    apply Integrable.of_bound
      (continuous_wfGroundTransitionWeight rho sigma theta1 theta2 t).aestronglyMeasurable
      (Real.exp radius)
    filter_upwards [hP.2.2.1] with w hw
    have hW : 0 ≤ wfGroundTransitionWeight rho sigma theta1 theta2 t w := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hW]
    exact (wfGroundTransitionWeight_bounds rho sigma h1 h2 t hw).2
  rw [integral_sub hi (integrable_const 1)] at hb
  apply sub_eq_zero.mp
  simpa using hb

theorem IsWrightFisherSelectionMutationInitialLaw.isProbabilityMeasure_groundTransition_tilt
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0) :
    IsProbabilityMeasure (P.withDensity (fun w =>
      ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 t w))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ENNReal.toReal_eq_one_iff, ← integral_eq_lintegral_of_nonneg_ae
      (f := wfGroundTransitionWeight rho sigma theta1 theta2 t)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (continuous_wfGroundTransitionWeight rho sigma theta1 theta2 t).aestronglyMeasurable]
  exact hP.groundTransition_integral_eq_one sigma h1 h2 t

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_stopped_projective
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (s t : ℝ≥0) (hst : s ≤ t) :
    let Q (u : ℝ≥0) := P.withDensity (fun w =>
      ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 u w))
    (Q t).map (stopContinuousPath s) = (Q s).map (stopContinuousPath s) := by
  intro Q
  let : IsProbabilityMeasure P := hP.1
  let (u : ℝ≥0) : IsProbabilityMeasure (Q u) :=
    hP.isProbabilityMeasure_groundTransition_tilt sigma h1 h2 u
  have hS := continuous_stopContinuousPath s
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro H
  have hTilt (u : ℝ≥0) :
      (∫ w, H w ∂(Q u).map (stopContinuousPath s)) =
        ∫ w, wfGroundTransitionWeight rho sigma theta1 theta2 u w *
          H (stopContinuousPath s w) ∂P := by
    rw [integral_map hS.measurable.aemeasurable H.continuous.aestronglyMeasurable]
    change (∫ w, H (stopContinuousPath s w) ∂P.withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (continuous_wfGroundTransitionWeight rho sigma theta1 theta2 u).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with w
    have hW : 0 ≤ wfGroundTransitionWeight rho sigma theta1 theta2 u w := (Real.exp_pos _).le
    exact congrArg (· * H (stopContinuousPath s w)) (ENNReal.toReal_ofReal hW)
  have hi (u : ℝ≥0) : Integrable
      (fun w => wfGroundTransitionWeight rho sigma theta1 theta2 u w *
        H (stopContinuousPath s w)) P := by
    let radius := |sigma| +
      (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 + |rho * sigma| / 4) * (u : ℝ)
    apply Integrable.of_bound
      ((continuous_wfGroundTransitionWeight rho sigma theta1 theta2 u).mul
        (H.continuous.comp hS)).aestronglyMeasurable (Real.exp radius * ‖H‖)
    filter_upwards [hP.2.2.1] with w hw
    change ‖wfGroundTransitionWeight rho sigma theta1 theta2 u w * H (stopContinuousPath s w)‖ ≤ _
    have hW : 0 ≤ wfGroundTransitionWeight rho sigma theta1 theta2 u w := (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hW]
    exact mul_le_mul (wfGroundTransitionWeight_bounds rho sigma h1 h2 u hw).2
      (H.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
  rw [hTilt t, hTilt s]
  apply sub_eq_zero.mp
  rw [← integral_sub (hi t) (hi s)]
  simp_rw [← sub_mul]
  exact hP.groundTransition_martingale sigma h1 h2 s t hst H H.continuous H.norm_coe_le_norm

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_groundWeight_dynkin
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) :
    (∫ w, (wfSelectionGroundWeight sigma theta1 theta2 t w * f (w t) -
      wfSelectionGroundWeight sigma theta1 theta2 s w * f (w s) -
      ∫ u in (s : ℝ)..t, wfSelectionGroundWeight sigma theta1 theta2 u.toNNReal w *
        wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
      H (stopContinuousPath s w) ∂P) = 0 := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.groundTransition_dynkin sigma h1 h2 hf s t hst H hH hB

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_groundWeight_martingale
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (s t : ℝ≥0) (hst : s ≤ t)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Continuous H) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) :
    (∫ w, (wfSelectionGroundWeight sigma theta1 theta2 t w -
      wfSelectionGroundWeight sigma theta1 theta2 s w) *
        H (stopContinuousPath s w) ∂P) = 0 := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.groundTransition_martingale sigma h1 h2 s t hst H hH hB

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_groundWeight_integral_eq_one
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0) :
    (∫ w, wfSelectionGroundWeight sigma theta1 theta2 t w ∂P) = 1 := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.groundTransition_integral_eq_one sigma h1 h2 t

theorem IsWrightFisherSelectionMutationInitialLaw.isProbabilityMeasure_neutral_groundWeight_tilt
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0) :
    IsProbabilityMeasure (P.withDensity (fun w =>
      ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 t w))) := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.isProbabilityMeasure_groundTransition_tilt sigma h1 h2 t

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_groundWeight_stopped_projective
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (s t : ℝ≥0) (hst : s ≤ t) :
    let Q (u : ℝ≥0) := P.withDensity (fun w =>
      ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 u w))
    (Q t).map (stopContinuousPath s) = (Q s).map (stopContinuousPath s) := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.groundTransition_stopped_projective sigma h1 h2 s t hst

end Rhone.Diffusion
