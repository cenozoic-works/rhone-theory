/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.StationarySerialMean
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.FloorPow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact error and strong convergence of actual stationary continuous-time allele averages. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_time_average_error
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0) :
    let theta : ℝ := theta1 + theta2
    let m : ℝ := theta1 / theta
    let V : ℝ := theta1 * theta2 / (theta ^ 2 * (theta + 1))
    let lam : ℝ := theta / 2
    let A : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun T w =>
      (1 / (T : ℝ)) * ∫ u in (0 : ℝ)..(T : ℝ), w u.toNNReal
    (∀ T : ℝ≥0, 0 < T →
      Integrable (A T) P ∧ (∫ w, A T w ∂P) = m ∧
      Integrable (fun w => (A T w - m) ^ 2) P ∧
      (∫ w, (A T w - m) ^ 2 ∂P) =
        2 * V / (lam * (T : ℝ)) -
          2 * V * (1 - Real.exp (-lam * (T : ℝ))) /
            (lam ^ 2 * (T : ℝ) ^ 2) ∧
      (∫ w, (A T w - m) ^ 2 ∂P) ≤ 2 * V / (lam * (T : ℝ))) ∧
    Filter.Tendsto
      (fun T : ℝ≥0 => (T : ℝ) * (∫ w, (A T w - m) ^ 2 ∂P))
      Filter.atTop (nhds (4 * V / theta)) := by
  intro theta m V lam A
  classical
  have : IsProbabilityMeasure P := hP.1
  have htheta : 0 < theta := add_pos h1 h2
  have hlam : 0 < lam := half_pos htheta
  have hm0 : 0 < m := div_pos h1 htheta
  have hm1 : m < 1 := (div_lt_one htheta).mpr (by dsimp only [theta]; linarith)
  have hV : 0 < V := div_pos (mul_pos h1 h2)
    (mul_pos (pow_pos htheta 2) (by linarith))
  have hMean0 : (∫ w, w 0 ∂P) = m := by
    have h := (hP.mutation_stationary_serial_mean_error h1 h2 hstat
      1 (by norm_num) 1 (by norm_num)).2.1
    simpa only [Fin.sum_univ_one,Fin.val_zero,Nat.cast_zero,zero_mul,
      Nat.cast_one,one_div,inv_one,one_mul] using h
  have hRawMean (t : ℝ≥0) : (∫ w, w t ∂P) = m := by
    have hi (u : ℝ≥0) : (∫ w, w u ∂P) = ∫ z, z ∂mu0 := by
      rw [← hstat u]
      exact (integral_map (f := fun z : ℝ => z)
        (continuous_eval_const u).aemeasurable continuous_id.aestronglyMeasurable).symm
    exact (hi t).trans ((hi 0).symm.trans hMean0)
  let Z : ℝ → C(ℝ≥0,ℝ) → ℝ := fun t w => w t.toNNReal-m
  have hZjoint : Continuous (Function.uncurry Z) := by
    exact (continuous_eval.comp (continuous_snd.prodMk
      (continuous_real_toNNReal.comp continuous_fst))).sub continuous_const
  have hZtime (w : C(ℝ≥0,ℝ)) : Continuous (fun t => Z t w) :=
    (w.continuous.comp continuous_real_toNNReal).sub continuous_const
  have hZcont (t : ℝ) : Continuous (Z t) :=
    (continuous_eval_const t.toNNReal).sub continuous_const
  have hZbound (t : ℝ) : ∀ᵐ w ∂P, ‖Z t w‖ ≤ 1 := by
    filter_upwards [hP.2.2.1] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [Z]; linarith [(hw t.toNNReal).1],
      by dsimp only [Z]; linarith [(hw t.toNNReal).2]⟩
  have hZint (t : ℝ) : Integrable (Z t) P :=
    Integrable.of_bound (hZcont t).aestronglyMeasurable 1 (hZbound t)
  have hZmean (t : ℝ) : (∫ w, Z t w ∂P) = 0 := by
    have hi : Integrable (fun w : C(ℝ≥0,ℝ) => w t.toNNReal) P := by
      apply Integrable.of_bound (continuous_eval_const t.toNNReal).aestronglyMeasurable 1
      filter_upwards [hP.2.2.1] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (hw _).1]
      exact (hw _).2
    dsimp only [Z]
    rw [integral_sub hi (integrable_const m),hRawMean]
    simp
  have hProdInt (s t : ℝ) : Integrable (fun w => Z s w*Z t w) P := by
    apply Integrable.of_bound ((hZcont s).mul (hZcont t)).aestronglyMeasurable 1
    filter_upwards [hZbound s,hZbound t] with w hs ht
    change ‖Z s w*Z t w‖ ≤ 1
    rw [norm_mul]
    nlinarith [norm_nonneg (Z s w),norm_nonneg (Z t w)]
  have hCov (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ w, Z s w*Z t w ∂P) = V*Real.exp (-lam*(t-s)) := by
    have h := hP.mutation_stationary_covariance h1 h2 hstat
      s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst)
    have he : theta1*theta2/((theta1+theta2)^2*(1+theta1+theta2)) = V := by
      dsimp only [V,theta]
      congr 1
      ring_nf
    simp only [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans hst),he] at h
    convert h using 1
    dsimp only [lam,theta]
    congr 2
    ring_nf
  have hFinite (T : ℝ≥0) :
      IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (T : ℝ))) := by
    rw [uIoc_of_le T.coe_nonneg]
    infer_instance
  have hZprod (T : ℝ≥0) : Integrable (Function.uncurry Z)
      ((volume.restrict (uIoc (0 : ℝ) (T : ℝ))).prod P) := by
    let := hFinite T
    apply Integrable.of_bound hZjoint.aestronglyMeasurable 1
    exact (Measure.ae_prod_iff_ae_ae
      (isClosed_le hZjoint.norm continuous_const).measurableSet).2
      (Eventually.of_forall hZbound)
  have hIntCentered (T : ℝ≥0) :
      Integrable (fun w => ∫ t in (0 : ℝ)..(T : ℝ), Z t w) P := by
    simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
    simpa only [uIoc_of_le T.coe_nonneg,Function.uncurry] using
      (hZprod T).integral_prod_right
  have hCenteredMean (T : ℝ≥0) :
      (∫ w, (∫ t in (0 : ℝ)..(T : ℝ), Z t w) ∂P) = 0 := by
    rw [← intervalIntegral_integral_swap (hZprod T)]
    simp only [hZmean,intervalIntegral.integral_zero]
  have hACentered (T : ℝ≥0) (hT : 0 < T) (w : C(ℝ≥0,ℝ)) :
      A T w-m = (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), Z t w) := by
    have ht : (T : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hT
    dsimp only [A,Z]
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => w t.toNNReal)
      (g := fun _ : ℝ => m)
      ((w.continuous.comp continuous_real_toNNReal).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp
  have hArange (T : ℝ≥0) (hT : 0 < T) : ∀ᵐ w ∂P, A T w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hP.2.2.1] with w hw
    have ht : 0 < (T : ℝ) := by exact_mod_cast hT
    have hi0 : 0 ≤ ∫ t in (0 : ℝ)..(T : ℝ), w t.toNNReal :=
      intervalIntegral.integral_nonneg_of_forall T.coe_nonneg (fun t => (hw _).1)
    have hi1 : (∫ t in (0 : ℝ)..(T : ℝ), w t.toNNReal) ≤ (T : ℝ) := by
      have hh := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg
        ((w.continuous.comp continuous_real_toNNReal).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _ => (hw t.toNNReal).2)
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
        Function.comp_def] using hh
    change (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), w t.toNNReal) ∈ Icc (0 : ℝ) 1
    constructor
    · positivity
    · rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_one ht).mpr hi1
  have hAint (T : ℝ≥0) (hT : 0 < T) : Integrable (A T) P := by
    have he : A T = fun w => m+(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), Z t w) := by
      funext w
      linarith [hACentered T hT w]
    rw [he]
    exact (integrable_const m).add ((hIntCentered T).const_mul _)
  have hSInt (T : ℝ≥0) (hT : 0 < T) : Integrable (fun w => (A T w-m)^2) P := by
    apply Integrable.of_bound
      (((hAint T hT).aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) 1
    filter_upwards [hArange T hT] with w hw
    change ‖(A T w-m)^2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have habs : |A T w-m| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) habs (n := 2)
  have hAmean (T : ℝ≥0) (hT : 0 < T) : (∫ w, A T w ∂P) = m := by
    have he : A T = fun w => m+(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), Z t w) := by
      funext w
      linarith [hACentered T hT w]
    rw [he,integral_add (integrable_const m) ((hIntCentered T).const_mul _),
      integral_const_mul,hCenteredMean]
    simp
  have hZpath (w : C(ℝ≥0,ℝ)) (hw : ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1)
      (t : ℝ) : ‖Z t w‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [Z]; linarith [(hw t.toNNReal).1],
      by dsimp only [Z]; linarith [(hw t.toNNReal).2]⟩
  have hSquareFubini (T : ℝ≥0) :
      (∫ w, (∫ s in (0 : ℝ)..(T : ℝ), Z s w)^2 ∂P) =
        ∫ s in (0 : ℝ)..(T : ℝ), ∫ t in (0 : ℝ)..(T : ℝ),
          ∫ w, Z s w*Z t w ∂P := by
    let J : C(ℝ≥0,ℝ) → ℝ := fun w => ∫ t in (0 : ℝ)..(T : ℝ), Z t w
    let := hFinite T
    have hJsm : StronglyMeasurable J := by
      dsimp only [J]
      simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
      have hh : StronglyMeasurable (Function.uncurry
          (fun (w : C(ℝ≥0,ℝ)) (t : ℝ) => Z t w)) :=
        (hZjoint.comp continuous_swap).stronglyMeasurable
      exact hh.integral_prod_right
    have hJbound : ∀ᵐ w ∂P, ‖J w‖ ≤ (T : ℝ) := by
      filter_upwards [hP.2.2.1] with w hw
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (T : ℝ)) (fun t _ => hZpath w hw t)
      simpa only [J,sub_zero,abs_of_nonneg T.coe_nonneg,one_mul] using hh
    let F : ℝ → C(ℝ≥0,ℝ) → ℝ := fun s w => Z s w*J w
    have hFsm : StronglyMeasurable (Function.uncurry F) :=
      hZjoint.stronglyMeasurable.mul (hJsm.comp_measurable measurable_snd)
    have hFprod : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc (0 : ℝ) (T : ℝ))).prod P) := by
      apply Integrable.of_bound hFsm.aestronglyMeasurable (T : ℝ)
      apply (Measure.ae_prod_iff_ae_ae
        (hFsm.norm.measurableSet_le stronglyMeasurable_const)).2
      exact Eventually.of_forall fun s => by
        filter_upwards [hZbound s,hJbound] with w hs hj
        change ‖Z s w*J w‖ ≤ (T : ℝ)
        rw [norm_mul]
        exact (mul_le_mul hs hj (norm_nonneg _) (by norm_num)).trans (by simp)
    have hOuter : (∫ s in (0 : ℝ)..(T : ℝ), ∫ w, F s w ∂P) =
        ∫ w, (∫ s in (0 : ℝ)..(T : ℝ), F s w) ∂P :=
      intervalIntegral_integral_swap hFprod
    have hInner (s : ℝ) :
        (∫ t in (0 : ℝ)..(T : ℝ), ∫ w, Z s w*Z t w ∂P) =
          ∫ w, Z s w*J w ∂P := by
      have hGcont : Continuous (fun z : ℝ × C(ℝ≥0,ℝ) => Z s z.2*Z z.1 z.2) :=
        ((hZcont s).comp continuous_snd).mul hZjoint
      have hGprod : Integrable (fun z : ℝ × C(ℝ≥0,ℝ) => Z s z.2*Z z.1 z.2)
          ((volume.restrict (uIoc (0 : ℝ) (T : ℝ))).prod P) := by
        apply Integrable.of_bound hGcont.aestronglyMeasurable 1
        apply (Measure.ae_prod_iff_ae_ae
          (isClosed_le hGcont.norm continuous_const).measurableSet).2
        exact Eventually.of_forall fun t => by
          filter_upwards [hZbound s,hZbound t] with w hs ht
          rw [norm_mul]
          nlinarith [norm_nonneg (Z s w),norm_nonneg (Z t w)]
      rw [intervalIntegral_integral_swap hGprod]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        dsimp only [J]
        rw [intervalIntegral.integral_const_mul]
    calc
      (∫ w, (∫ s in (0 : ℝ)..(T : ℝ), Z s w)^2 ∂P) =
          ∫ w, (∫ s in (0 : ℝ)..(T : ℝ), F s w) ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by
          dsimp only [F,J]
          rw [intervalIntegral.integral_mul_const,pow_two]
      _ = ∫ s in (0 : ℝ)..(T : ℝ), ∫ w, F s w ∂P := hOuter.symm
      _ = ∫ s in (0 : ℝ)..(T : ℝ), ∫ t in (0 : ℝ)..(T : ℝ),
          ∫ w, Z s w*Z t w ∂P := by
        apply intervalIntegral.integral_congr
        intro s _
        exact (hInner s).symm
  have hExpLin (a b c d : ℝ) (hc : c ≠ 0) :
      (∫ t in a..b, Real.exp (c*t+d)) =
        (Real.exp (c*b+d)-Real.exp (c*a+d))/c := by
    rw [intervalIntegral.integral_comp_mul_add (f := Real.exp) hc d,integral_exp]
    simp only [smul_eq_mul]
    ring_nf
  have hCovAbs (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (∫ w, Z s w*Z t w ∂P) = V*Real.exp (-lam*|t-s|) := by
    by_cases hst : s ≤ t
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hCov s t hs hst
    · have hts : t ≤ s := le_of_not_ge hst
      rw [abs_of_nonpos (sub_nonpos.mpr hts)]
      have he : (∫ w, Z s w*Z t w ∂P) = ∫ w, Z t w*Z s w ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => mul_comm _ _
      rw [he,hCov t s ht hts]
      congr 2
      ring_nf
  have hCovInner (T : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) :
      (∫ t in (0 : ℝ)..(T : ℝ), ∫ w, Z s w*Z t w ∂P) =
        V*((1-Real.exp (-lam*s))/lam+
          (1-Real.exp (-lam*((T : ℝ)-s)))/lam) := by
    have hKernel : Continuous (fun t : ℝ => V*Real.exp (-lam*|t-s|)) := by fun_prop
    have he : (∫ t in (0 : ℝ)..(T : ℝ), ∫ w, Z s w*Z t w ∂P) =
        ∫ t in (0 : ℝ)..(T : ℝ), V*Real.exp (-lam*|t-s|) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le T.coe_nonneg] at ht
      exact hCovAbs s t hs.1 ht.1
    rw [he,← intervalIntegral.integral_add_adjacent_intervals
      (hKernel.intervalIntegrable 0 s) (hKernel.intervalIntegrable s (T : ℝ))]
    have hLeft : (∫ t in (0 : ℝ)..s, V*Real.exp (-lam*|t-s|)) =
        V*((1-Real.exp (-lam*s))/lam) := by
      calc
        _ = ∫ t in (0 : ℝ)..s, V*Real.exp (lam*t+(-lam*s)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hs.1] at ht
          change V*Real.exp (-lam*|t-s|) = V*Real.exp (lam*t+(-lam*s))
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          congr 2
          ring_nf
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,hExpLin _ _ _ _ hlam.ne']
          have he0 : lam*s+(-lam*s) = 0 := by ring_nf
          rw [he0]
          simp only [mul_zero,zero_add,Real.exp_zero]
    have hRight : (∫ t in s..(T : ℝ), V*Real.exp (-lam*|t-s|)) =
        V*((1-Real.exp (-lam*((T : ℝ)-s)))/lam) := by
      calc
        _ = ∫ t in s..(T : ℝ), V*Real.exp ((-lam)*t+lam*s) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hs.2] at ht
          change V*Real.exp (-lam*|t-s|) = V*Real.exp ((-lam)*t+lam*s)
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          congr 2
          ring_nf
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,hExpLin _ _ _ _ (neg_ne_zero.mpr hlam.ne')]
          have he0 : (-lam)*s+lam*s = 0 := by ring_nf
          have heT : (-lam)*(T : ℝ)+lam*s = -lam*((T : ℝ)-s) := by ring_nf
          rw [he0,heT,Real.exp_zero]
          ring_nf
    rw [hLeft,hRight]
    ring_nf
  have hOuter (T : ℝ≥0) :
      (∫ s in (0 : ℝ)..(T : ℝ),
        (1-Real.exp (-lam*s))/lam+
          (1-Real.exp (-lam*((T : ℝ)-s)))/lam) =
        2*(T : ℝ)/lam-2*(1-Real.exp (-lam*(T : ℝ)))/lam^2 := by
    have hExp : (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-lam*s)) =
        (1-Real.exp (-lam*(T : ℝ)))/lam := by
      have hh := hExpLin 0 (T : ℝ) (-lam) 0 (neg_ne_zero.mpr hlam.ne')
      simp only [add_zero,mul_zero,Real.exp_zero] at hh
      rw [hh]
      ring_nf
    have hSecond : (∫ s in (0 : ℝ)..(T : ℝ),
        (1-Real.exp (-lam*((T : ℝ)-s)))/lam) =
          ∫ s in (0 : ℝ)..(T : ℝ), (1-Real.exp (-lam*s))/lam := by
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (f := fun s : ℝ => (1-Real.exp (-lam*s))/lam)
          (a := (0 : ℝ)) (b := (T : ℝ)) (T : ℝ))
    have hCont (s : ℝ) : Continuous (fun t : ℝ => (1-Real.exp (-lam*(s-t)))/lam) := by
      fun_prop
    have hCont' : Continuous (fun t : ℝ => (1-Real.exp (-lam*t))/lam) := by fun_prop
    rw [intervalIntegral.integral_add (hCont'.intervalIntegrable _ _)
      ((hCont (T : ℝ)).intervalIntegrable _ _),hSecond,
      intervalIntegral.integral_div,intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-lam*t))).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    rw [hExp]
    ring_nf
  have hVariance (T : ℝ≥0) (hT : 0 < T) :
      (∫ w, (A T w-m)^2 ∂P) = 2*V/(lam*(T : ℝ))-
        2*V*(1-Real.exp (-lam*(T : ℝ)))/(lam^2*(T : ℝ)^2) := by
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hT
    calc
      _ = (1/(T : ℝ))^2*(∫ w, (∫ s in (0 : ℝ)..(T : ℝ), Z s w)^2 ∂P) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by
          change (A T w-m)^2 = (1/(T : ℝ))^2*(∫ s in (0 : ℝ)..(T : ℝ), Z s w)^2
          rw [hACentered T hT,mul_pow]
      _ = (1/(T : ℝ))^2*
          (V*(2*(T : ℝ)/lam-2*(1-Real.exp (-lam*(T : ℝ)))/lam^2)) := by
        rw [hSquareFubini]
        congr 1
        calc
          _ = ∫ s in (0 : ℝ)..(T : ℝ),
              V*((1-Real.exp (-lam*s))/lam+
                (1-Real.exp (-lam*((T : ℝ)-s)))/lam) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le T.coe_nonneg] at hs
            exact hCovInner T s hs
          _ = _ := by rw [intervalIntegral.integral_const_mul,hOuter]
      _ = _ := by field_simp
  have hExpLe (T : ℝ≥0) : Real.exp (-lam*(T : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      T.coe_nonneg)
  constructor
  · intro T hT
    refine ⟨hAint T hT,hAmean T hT,hSInt T hT,hVariance T hT,?_⟩
    rw [hVariance T hT]
    have hh : 0 ≤ 2*V*(1-Real.exp (-lam*(T : ℝ)))/(lam^2*(T : ℝ)^2) := by
      apply div_nonneg
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hExpLe T))
      · positivity
    linarith
  · have htop : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hi : Tendsto (fun T : ℝ≥0 => 1/(T : ℝ)) atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop htop
    have hSmall : Tendsto
        (fun T : ℝ≥0 => (1-Real.exp (-lam*(T : ℝ)))/(T : ℝ)) atTop (nhds (0 : ℝ)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      · exact Eventually.of_forall fun T =>
          div_nonneg (sub_nonneg.mpr (hExpLe T)) T.coe_nonneg
      · exact Eventually.of_forall fun T =>
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam*(T : ℝ))])
            T.coe_nonneg
    have hLimit : Tendsto (fun T : ℝ≥0 =>
        2*V/lam-(2*V/lam^2)*((1-Real.exp (-lam*(T : ℝ)))/(T : ℝ)))
        atTop (nhds (2*V/lam-(2*V/lam^2)*0)) :=
      tendsto_const_nhds.sub (hSmall.const_mul (2*V/lam^2))
    have hCoeff : 2*V/lam-(2*V/lam^2)*0 = 4*V/theta := by
      dsimp only [lam]
      ring_nf
    rw [hCoeff] at hLimit
    apply hLimit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    rw [hVariance T hT]
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hT
    field_simp

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_time_average_strong_law
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0) :
    ∀ᵐ w ∂P,
      Filter.Tendsto
        (fun T : ℝ≥0 =>
          (1 / (T : ℝ)) * ∫ u in (0 : ℝ)..(T : ℝ), w u.toNNReal)
        Filter.atTop (nhds (theta1 / (theta1 + theta2))) := by
  classical
  have : IsProbabilityMeasure P := hP.1
  let theta : ℝ := theta1+theta2
  let m : ℝ := theta1/theta
  let V : ℝ := theta1*theta2/(theta^2*(theta+1))
  let lam : ℝ := theta/2
  let K : ℝ := 2*V/lam
  let A : ℕ → C(ℝ≥0,ℝ) → ℝ := fun n w =>
    (1/(n : ℝ))*(∫ t in (0 : ℝ)..(n : ℝ), w t.toNNReal)
  let c : ℕ → ℕ := fun k => (k+1)^2
  have htheta : 0 < theta := add_pos h1 h2
  have hV : 0 < V := div_pos (mul_pos h1 h2)
    (mul_pos (pow_pos htheta 2) (by linarith))
  have hlam : 0 < lam := half_pos htheta
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hc (k : ℕ) : 1 ≤ c k := by
    dsimp only [c]
    have h : 0 < (k+1)^2 := by positivity
    omega
  have hcR (k : ℕ) : 0 < (c k : ℝ) := by dsimp only [c]; positivity
  have hE := (hP.mutation_stationary_time_average_error h1 h2 hstat).1
  have hInt (n : ℕ) (hn : 1 ≤ n) : Integrable (fun w => (A n w-m)^2) P := by
    have hn0 : 0 < (n : ℝ≥0) := by exact_mod_cast (by omega : 0 < n)
    exact (hE n hn0).2.2.1
  have hBound (n : ℕ) (hn : 1 ≤ n) : (∫ w, (A n w-m)^2 ∂P) ≤ K/(n : ℝ) := by
    have hn0 : 0 < (n : ℝ≥0) := by exact_mod_cast (by omega : 0 < n)
    have h := (hE n hn0).2.2.2.2
    have he : K/(n : ℝ) = 2*V/(lam*(n : ℝ)) := by
      dsimp only [K]
      ring_nf
    rw [he]
    simpa only [A,m,theta,V,lam,NNReal.coe_natCast] using h
  have hBC (eps : ℝ) (heps : 0 < eps) :
      ∀ᵐ w ∂P, ∀ᶠ k : ℕ in atTop, (A (c k) w-m)^2 < eps := by
    let event : ℕ → Set C(ℝ≥0,ℝ) := fun k => {w | eps ≤ (A (c k) w-m)^2}
    have hProb (k : ℕ) :
        P (event k) ≤ ENNReal.ofReal ((K/eps)*(1/((k : ℝ)+1)^2)) := by
      have hm := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun w => sq_nonneg (A (c k) w-m)) (hInt (c k) (hc k)) eps
      change eps*P.real (event k) ≤ ∫ w, (A (c k) w-m)^2 ∂P at hm
      have hb := hBound (c k) (hc k)
      have hReal : P.real (event k) ≤ (K/eps)*(1/((k : ℝ)+1)^2) := by
        calc
          _ ≤ (K/(c k : ℝ))/eps := (le_div_iff₀ heps).mpr (by nlinarith)
          _ = _ := by simp only [c,Nat.cast_pow,Nat.cast_add,Nat.cast_one]; ring_nf
      rw [← ofReal_measureReal (μ := P) (s := event k)]
      exact ENNReal.ofReal_le_ofReal hReal
    have hs0 : Summable (fun k : ℕ => 1/((k : ℝ)+1)^2) := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    have hs : Summable (fun k : ℕ => (K/eps)*(1/((k : ℝ)+1)^2)) := hs0.mul_left (K/eps)
    have hsum : (∑' k, P (event k)) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hProb)
    have h := ae_eventually_notMem hsum
    filter_upwards [h] with w hw
    exact hw.mono fun k hk => lt_of_not_ge hk
  have hAll : ∀ᵐ w ∂P, ∀ j : ℕ,
      ∀ᶠ k : ℕ in atTop, (A (c k) w-m)^2 < 1/((j : ℝ)+1) :=
    ae_all_iff.mpr (fun j => hBC _ (by positivity))
  have hctop : Tendsto c atTop atTop := by
    simpa only [c,Function.comp_def] using
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0) :
        Tendsto (fun k : ℕ => k^2) atTop atTop).comp (tendsto_add_atTop_nat 1)
  have hRatio : Tendsto (fun k : ℕ => (c (k+1) : ℝ)/(c k : ℝ)) atTop (nhds (1 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.pow 2
    simp only [add_zero,one_pow] at h
    apply h.congr'
    exact Eventually.of_forall fun k => by
      simp only [c,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      field_simp [(by positivity : (k : ℝ)+1 ≠ 0)]
  have hGrowth (a : ℝ) (ha : 1 < a) :
      ∀ᶠ k : ℕ in atTop, (c (k+1) : ℝ) ≤ a*(c k : ℝ) := by
    filter_upwards [hRatio.eventually (gt_mem_nhds ha)] with k hk
    exact ((div_lt_iff₀ (hcR k)).mp hk).le
  filter_upwards [hAll,hP.2.2.1] with w hw hmem
  have hSq : Tendsto (fun k : ℕ => (A (c k) w-m)^2) atTop (nhds (0 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨j,hj⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds heps)).exists
    filter_upwards [hw j] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact hk.trans hj
  have hSubseq : Tendsto (fun k : ℕ => A (c k) w) atTop (nhds m) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  let J : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, w t.toNNReal
  let S : ℕ → ℝ := fun n => J (n : ℝ)
  have hAeq (n : ℕ) : A n w = S n/(n : ℝ) := by
    dsimp only [A,S,J]
    ring_nf
  have hJMono : MonotoneOn J (Ici (0 : ℝ)) := by
    intro a ha b _ hab
    apply intervalIntegral.integral_mono_interval le_rfl ha hab
      (Eventually.of_forall fun t => (hmem t.toNNReal).1)
    exact (w.continuous.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hMono : Monotone S := by
    intro n k hnk
    exact hJMono (Nat.cast_nonneg n) (Nat.cast_nonneg k) (by exact_mod_cast hnk)
  have hFull : Tendsto (fun n : ℕ => S n/(n : ℝ)) atTop (nhds m) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div S m hMono
    intro a ha
    refine ⟨c,hGrowth a ha,hctop,?_⟩
    exact hSubseq.congr' (Eventually.of_forall fun k => hAeq (c k))
  have htop : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hFloorTop : Tendsto (fun T : ℝ≥0 => ⌊(T : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp htop
  have hCeilTop : Tendsto (fun T : ℝ≥0 => ⌈(T : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp htop
  have hFloorRatio : Tendsto (fun T : ℝ≥0 => (⌊(T : ℝ)⌋₊ : ℝ)/(T : ℝ))
      atTop (nhds (1 : ℝ)) := tendsto_nat_floor_div_atTop.comp htop
  have hCeilRatio : Tendsto (fun T : ℝ≥0 => (⌈(T : ℝ)⌉₊ : ℝ)/(T : ℝ))
      atTop (nhds (1 : ℝ)) := tendsto_nat_ceil_div_atTop.comp htop
  have hAlgebra (n : ℕ) (T : ℝ) :
      (S n/(n : ℝ))*((n : ℝ)/T) = S n/T := by
    by_cases hn : n = 0
    · simp [hn,S,J]
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp
  have hLow : Tendsto (fun T : ℝ≥0 => S ⌊(T : ℝ)⌋₊/(T : ℝ))
      atTop (nhds m) := by
    have h := (hFull.comp hFloorTop).mul hFloorRatio
    simp only [mul_one] at h
    exact h.congr' (Eventually.of_forall fun T => hAlgebra _ _)
  have hHigh : Tendsto (fun T : ℝ≥0 => S ⌈(T : ℝ)⌉₊/(T : ℝ))
      atTop (nhds m) := by
    have h := (hFull.comp hCeilTop).mul hCeilRatio
    simp only [mul_one] at h
    exact h.congr' (Eventually.of_forall fun T => hAlgebra _ _)
  have hReal : Tendsto (fun T : ℝ≥0 => J (T : ℝ)/(T : ℝ)) atTop (nhds m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
    · exact Eventually.of_forall fun T => div_le_div_of_nonneg_right
        (hJMono (Nat.cast_nonneg _) T.coe_nonneg (Nat.floor_le T.coe_nonneg)) T.coe_nonneg
    · exact Eventually.of_forall fun T => div_le_div_of_nonneg_right
        (hJMono T.coe_nonneg (Nat.cast_nonneg _) (Nat.le_ceil (T : ℝ))) T.coe_nonneg
  apply hReal.congr'
  exact Eventually.of_forall fun T => by dsimp only [J]; ring_nf

end Rhone.Diffusion
