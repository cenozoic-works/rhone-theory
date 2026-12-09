/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.L2Mixing
public import Rhone.Diffusion.WrightFisher.StationaryTimeAverage
public import Rhone.Diffusion.WrightFisher.Mutation.Ergodicity

/-! # Actual monomial and simultaneous continuous-observable time averages. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set ProbabilityTheory Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_monomial_time_average
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0) (n : ℕ) :
    let theta : ℝ := theta1 + theta2
    let m : ℝ := ∫ z, z ^ n ∂ProbabilityTheory.betaMeasure theta1 theta2
    let V : ℝ := ∫ z, (z ^ n - m) ^ 2 ∂ProbabilityTheory.betaMeasure theta1 theta2
    let A : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun T w =>
      (1 / (T : ℝ)) * ∫ u in (0 : ℝ)..(T : ℝ), (w u.toNNReal) ^ n
    (∀ T : ℝ≥0, 0 < T →
      Integrable (A T) P ∧ (∫ w, A T w ∂P) = m ∧
      Integrable (fun w => (A T w - m) ^ 2) P ∧
      (∫ w, (A T w - m) ^ 2 ∂P) ≤ 4 * V / (theta * (T : ℝ))) ∧
    ∀ᵐ w ∂P, Filter.Tendsto (fun T : ℝ≥0 => A T w) Filter.atTop (nhds m) := by
  intro theta m V A
  classical
  have : IsProbabilityMeasure P := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let beta := ProbabilityTheory.betaMeasure theta1 theta2
  have htheta : 0 < theta := add_pos h1 h2
  let lam : ℝ := theta/2
  have hlam : 0 < lam := half_pos htheta
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hiB (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  let Q : ℝ≥0 → ProbabilityMeasure ℝ := fun t =>
    ProbabilityMeasure.map (⟨P,hP.1⟩ : ProbabilityMeasure C(ℝ≥0,ℝ)) (fun w => w t)
  have hQ (t : ℝ≥0) : Q t = Q 0 := by
    apply Subtype.ext
    change P.map (fun w => w t) = P.map (fun w => w 0)
    rw [hstat t,hstat 0]
  have hlim := hP.mutation_marginalLaw_tendsto_beta h1 h2
  have hlim' : Tendsto (fun _ : ℝ≥0 => Q 0) atTop
      (nhds (⟨beta,ProbabilityTheory.isProbabilityMeasureBeta h1 h2⟩ : ProbabilityMeasure ℝ)) :=
    hlim.congr' (Eventually.of_forall hQ)
  have hEq : Q 0 = (⟨beta,ProbabilityTheory.isProbabilityMeasureBeta h1 h2⟩ :
      ProbabilityMeasure ℝ) := tendsto_nhds_unique tendsto_const_nhds hlim'
  have hMapBeta (t : ℝ≥0) : P.map (fun w => w t) = beta := by
    have he := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) hEq
    change P.map (fun w => w 0) = beta at he
    exact (hstat t).trans ((hstat 0).symm.trans he)
  have hPull (t : ℝ≥0) : MeasurePreserving (fun w : C(ℝ≥0,ℝ) => w t) P beta :=
    ⟨(continuous_eval_const t).measurable,hMapBeta t⟩
  have hRawMean (t : ℝ≥0) : (∫ w, (w t)^n ∂P) = m := by
    have he := integral_map (μ := P) (φ := fun w : C(ℝ≥0,ℝ) => w t)
      (f := fun z : ℝ => z^n)
      (continuous_eval_const t).aemeasurable (continuous_id.pow n).aestronglyMeasurable
    rw [hMapBeta t] at he
    exact he.symm
  have hm0 : 0 ≤ m := by
    apply integral_nonneg_of_ae
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2)] with z hz
    exact pow_nonneg hz.1 n
  have hm1 : m ≤ 1 := by
    have he := integral_mono_ae (hiB _ (continuous_id.pow n)) (integrable_const (1 : ℝ))
      (by
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2)] with z hz
        exact pow_le_one₀ hz.1 hz.2 (n := n))
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,Pi.pow_apply,id_eq] using he
  have hV : 0 ≤ V := integral_nonneg fun z => sq_nonneg _
  let Z : ℝ → C(ℝ≥0,ℝ) → ℝ := fun t w => (w t.toNNReal)^n-m
  have hZjoint : Continuous (Function.uncurry Z) := by
    dsimp only [Z,Function.uncurry]
    fun_prop
  have hZtime (w : C(ℝ≥0,ℝ)) : Continuous (fun t => Z t w) :=
    ((w.continuous.comp continuous_real_toNNReal).pow n).sub continuous_const
  have hZcont (t : ℝ) : Continuous (Z t) :=
    ((continuous_eval_const t.toNNReal).pow n).sub continuous_const
  have hZbound (t : ℝ) : ∀ᵐ w ∂P, ‖Z t w‖ ≤ 1 := by
    filter_upwards [hP.2.2.1] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [Z]; linarith [(pow_nonneg (hw t.toNNReal).1 n)],
      by dsimp only [Z]; linarith [(pow_le_one₀ (hw t.toNNReal).1 (hw t.toNNReal).2 (n := n))]⟩
  have hZint (t : ℝ) : Integrable (Z t) P :=
    Integrable.of_bound (hZcont t).aestronglyMeasurable 1 (hZbound t)
  have hZmean (t : ℝ) : (∫ w, Z t w ∂P) = 0 := by
    have hi : Integrable (fun w : C(ℝ≥0,ℝ) => (w t.toNNReal)^n) P := by
      apply Integrable.of_bound ((continuous_eval_const t.toNNReal).pow n).aestronglyMeasurable 1
      filter_upwards [hP.2.2.1] with w hw
      change ‖(w t.toNNReal)^n‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hw t.toNNReal).1 n)]
      exact pow_le_one₀ (hw t.toNNReal).1 (hw t.toNNReal).2 (n := n)
    dsimp only [Z]
    rw [integral_sub hi (integrable_const m),hRawMean]
    simp
  have hProdInt (s t : ℝ) : Integrable (fun w => Z s w*Z t w) P := by
    apply Integrable.of_bound ((hZcont s).mul (hZcont t)).aestronglyMeasurable 1
    filter_upwards [hZbound s,hZbound t] with w hs ht
    change ‖Z s w*Z t w‖ ≤ 1
    rw [norm_mul]
    nlinarith [norm_nonneg (Z s w),norm_nonneg (Z t w)]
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
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => (w t.toNNReal)^n)
      (g := fun _ : ℝ => m)
      (((w.continuous.comp continuous_real_toNNReal).pow n).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp
  have hArange (T : ℝ≥0) (hT : 0 < T) : ∀ᵐ w ∂P, A T w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hP.2.2.1] with w hw
    have ht : 0 < (T : ℝ) := by exact_mod_cast hT
    have hi0 : 0 ≤ ∫ t in (0 : ℝ)..(T : ℝ), (w t.toNNReal)^n :=
      intervalIntegral.integral_nonneg_of_forall T.coe_nonneg
        (fun t => pow_nonneg (hw t.toNNReal).1 n)
    have hi1 : (∫ t in (0 : ℝ)..(T : ℝ), (w t.toNNReal)^n) ≤ (T : ℝ) := by
      have hh := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg
        (((w.continuous.comp continuous_real_toNNReal).pow n).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
        (fun t _ => pow_le_one₀ (hw t.toNNReal).1 (hw t.toNNReal).2 (n := n))
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
        Function.comp_def,Pi.pow_apply] using hh
    change (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), (w t.toNNReal)^n) ∈ Icc (0 : ℝ) 1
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
    exact abs_le.mpr ⟨by dsimp only [Z]; linarith [(pow_nonneg (hw t.toNNReal).1 n)],
      by dsimp only [Z]; linarith [(pow_le_one₀ (hw t.toNNReal).1 (hw t.toNNReal).2 (n := n))]⟩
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
  have hPowVariance (t : ℝ≥0) : (∫ w, ((w t)^n-m)^2 ∂P) = V := by
    have he := integral_map (μ := P) (φ := fun w : C(ℝ≥0,ℝ) => w t)
      (f := fun z : ℝ => (z^n-m)^2) (continuous_eval_const t).aemeasurable
      (by fun_prop : Continuous (fun z : ℝ => (z^n-m)^2)).aestronglyMeasurable
    rw [hMapBeta t] at he
    exact he.symm
  have hCovNN (s t : ℝ≥0) (hst : s ≤ t) :
      |∫ w, ((w s)^n-m)*((w t)^n-m) ∂P| ≤
        V*Real.exp (-lam*((t : ℝ)-(s : ℝ))) := by
    let h : (Fin 1 → ℝ) →ᵇ ℝ := clampProd (fun _ => n)
    let H : C(ℝ≥0,ℝ) → ℝ := fun w => h (fun _ => w s)
    have hH : H =ᵐ[P] (fun w => (w s)^n) := by
      filter_upwards [hP.2.2.1] with w hw
      change (∏ j : Fin 1, clampUnit (w s)^n) = (w s)^n
      rw [Fin.prod_univ_one,clampUnit_of_mem (hw s)]
    have hMean : (∫ w, H w ∂P) = m :=
      (integral_congr_ae hH).trans (hRawMean s)
    have hVar : (∫ w, (H w-(∫ v, H v ∂P))^2 ∂P) = V := by
      rw [hMean,← hPowVariance s]
      apply integral_congr_ae
      filter_upwards [hH] with w hw
      rw [hw]
    have hc := hP.mutation_stationary_polynomial_L2_mixing h1 h2 hMapBeta
      (Polynomial.X^n) s (t-s) 1 (fun _ => s) (fun _ => le_rfl) h
    simp only [Polynomial.eval_pow,Polynomial.eval_X,add_tsub_cancel_of_le hst] at hc
    change |∫ w, ((w t)^n-m)*(H w-(∫ v, H v ∂P)) ∂P| ≤
      Real.exp (-(theta1+theta2)*(t-s : ℝ≥0)/2)*Real.sqrt V*
        Real.sqrt (∫ w, (H w-(∫ v, H v ∂P))^2 ∂P) at hc
    rw [hVar,hMean,mul_assoc,Real.mul_self_sqrt hV] at hc
    have he : (∫ w, ((w s)^n-m)*((w t)^n-m) ∂P) =
        ∫ w, ((w t)^n-m)*(H w-m) ∂P := by
      apply integral_congr_ae
      filter_upwards [hH] with w hw
      rw [hw,mul_comm]
    rw [he]
    convert hc using 1
    rw [NNReal.coe_sub hst]
    dsimp only [lam,theta]
    ring_nf
  have hCovAbs (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      |∫ w, Z s w*Z t w ∂P| ≤ V*Real.exp (-lam*|t-s|) := by
    by_cases hst : s ≤ t
    · have he := hCovNN s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst)
      rw [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ ht] at he
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact he
    · have hts : t ≤ s := le_of_not_ge hst
      have he := hCovNN t.toNNReal s.toNNReal (Real.toNNReal_le_toNNReal hts)
      rw [Real.coe_toNNReal _ ht,Real.coe_toNNReal _ hs] at he
      have hswap : (∫ w, Z s w*Z t w ∂P) = ∫ w, Z t w*Z s w ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => mul_comm _ _
      rw [hswap,abs_of_nonpos (sub_nonpos.mpr hts)]
      convert he using 1
      congr 2
      ring_nf
  have hExpLin (a b c d : ℝ) (hc : c ≠ 0) :
      (∫ t in a..b, Real.exp (c*t+d)) =
        (Real.exp (c*b+d)-Real.exp (c*a+d))/c := by
    rw [intervalIntegral.integral_comp_mul_add (f := Real.exp) hc d,integral_exp]
    simp only [smul_eq_mul]
    ring_nf
  have hKernelInner (T : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) :
      (∫ t in (0 : ℝ)..(T : ℝ), V*Real.exp (-lam*|t-s|)) =
        V*((1-Real.exp (-lam*s))/lam+
          (1-Real.exp (-lam*((T : ℝ)-s)))/lam) := by
    have hKernel : Continuous (fun t : ℝ => V*Real.exp (-lam*|t-s|)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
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
  let C : ℝ → ℝ → ℝ := fun s t => ∫ w, Z s w*Z t w ∂P
  have hProdBound (s t : ℝ) : ∀ᵐ w ∂P, ‖Z s w*Z t w‖ ≤ 1 := by
    filter_upwards [hZbound s,hZbound t] with w hs ht
    rw [norm_mul]
    nlinarith [norm_nonneg (Z s w),norm_nonneg (Z t w)]
  have hCcont : Continuous (Function.uncurry C) := by
    apply continuous_of_dominated
      (F := fun (st : ℝ × ℝ) (w : C(ℝ≥0,ℝ)) => Z st.1 w*Z st.2 w)
      (bound := fun _ => (1 : ℝ)) (μ := P)
      (fun st => ((hZcont st.1).mul (hZcont st.2)).aestronglyMeasurable)
      (fun st => hProdBound st.1 st.2) (integrable_const (1 : ℝ))
    exact Eventually.of_forall fun w =>
      ((hZtime w).comp continuous_fst).mul ((hZtime w).comp continuous_snd)
  have hCbound (s t : ℝ) : ‖C s t‖ ≤ 1 := by
    have he := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (hProdBound s t)
    simpa only [C,probReal_univ,mul_one] using he
  have hCtime (s : ℝ) : Continuous (C s) :=
    hCcont.comp (continuous_const.prodMk continuous_id)
  have hCInnerCont (T : ℝ≥0) :
      Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..(T : ℝ), C s t) := by
    let := hFinite T
    simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
    apply continuous_of_dominated (F := fun (s t : ℝ) => C s t)
      (bound := fun _ => (1 : ℝ)) (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
      (fun s => (hCtime s).aestronglyMeasurable)
      (fun s => Eventually.of_forall fun t => hCbound s t) (integrable_const (1 : ℝ))
    exact Eventually.of_forall fun t => hCcont.comp (continuous_id.prodMk continuous_const)
  have hInnerLe (T : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) :
      (∫ t in (0 : ℝ)..(T : ℝ), C s t) ≤
        V*((1-Real.exp (-lam*s))/lam+
          (1-Real.exp (-lam*((T : ℝ)-s)))/lam) := by
    rw [← hKernelInner T s hs]
    apply intervalIntegral.integral_mono_on T.coe_nonneg ((hCtime s).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => V*Real.exp (-lam*|t-s|))).intervalIntegrable _ _)
    intro t ht
    exact (le_abs_self (C s t)).trans (hCovAbs s t hs.1 ht.1)
  have hDoubleLe (T : ℝ≥0) :
      (∫ s in (0 : ℝ)..(T : ℝ), ∫ t in (0 : ℝ)..(T : ℝ), C s t) ≤
        V*(2*(T : ℝ)/lam-2*(1-Real.exp (-lam*(T : ℝ)))/lam^2) := by
    rw [← hOuter T,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on T.coe_nonneg
      ((hCInnerCont T).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ =>
        V*((1-Real.exp (-lam*s))/lam+
          (1-Real.exp (-lam*((T : ℝ)-s)))/lam))).intervalIntegrable _ _)
    exact hInnerLe T
  have hBound (T : ℝ≥0) (hT : 0 < T) :
      (∫ w, (A T w-m)^2 ∂P) ≤ 4*V/(theta*(T : ℝ)) := by
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hT
    have hRep : (∫ w, (A T w-m)^2 ∂P) =
        (1/(T : ℝ))^2*(∫ s in (0 : ℝ)..(T : ℝ),
          ∫ t in (0 : ℝ)..(T : ℝ), C s t) := by
      rw [← hSquareFubini,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        change (A T w-m)^2 = (1/(T : ℝ))^2*(∫ s in (0 : ℝ)..(T : ℝ), Z s w)^2
        rw [hACentered T hT,mul_pow]
    have hExpLe : Real.exp (-lam*(T : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
        T.coe_nonneg)
    have hCorrection : 0 ≤ 2*(1-Real.exp (-lam*(T : ℝ)))/lam^2 :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hExpLe)) (sq_nonneg _)
    rw [hRep]
    calc
      _ ≤ (1/(T : ℝ))^2*(V*(2*(T : ℝ)/lam-
          2*(1-Real.exp (-lam*(T : ℝ)))/lam^2)) :=
        mul_le_mul_of_nonneg_left (hDoubleLe T) (sq_nonneg _)
      _ ≤ (1/(T : ℝ))^2*(V*(2*(T : ℝ)/lam)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self _ hCorrection) hV)
          (sq_nonneg _)
      _ = _ := by dsimp only [lam]; field_simp; norm_num
  have hFiniteConclusion (T : ℝ≥0) (hT : 0 < T) :
      Integrable (A T) P ∧ (∫ w, A T w ∂P) = m ∧
      Integrable (fun w => (A T w-m)^2) P ∧
      (∫ w, (A T w-m)^2 ∂P) ≤ 4*V/(theta*(T : ℝ)) :=
    ⟨hAint T hT,hAmean T hT,hSInt T hT,hBound T hT⟩
  constructor
  · exact hFiniteConclusion
  · let K : ℝ := 4*V/theta
    let B : ℕ → C(ℝ≥0,ℝ) → ℝ := fun N w =>
      (1/(N : ℝ))*(∫ t in (0 : ℝ)..(N : ℝ), (w t.toNNReal)^n)
    let c : ℕ → ℕ := fun k => (k+1)^2
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hc (k : ℕ) : 1 ≤ c k := by
      dsimp only [c]
      have h : 0 < (k+1)^2 := by positivity
      omega
    have hcR (k : ℕ) : 0 < (c k : ℝ) := by dsimp only [c]; positivity
    have hE := hFiniteConclusion
    have hInt (N : ℕ) (hn : 1 ≤ N) : Integrable (fun w => (B N w-m)^2) P := by
      have hn0 : 0 < (N : ℝ≥0) := by exact_mod_cast (by omega : 0 < N)
      simpa only [B,A,NNReal.coe_natCast] using (hE N hn0).2.2.1
    have hBound (N : ℕ) (hn : 1 ≤ N) : (∫ w, (B N w-m)^2 ∂P) ≤ K/(N : ℝ) := by
      have hn0 : 0 < (N : ℝ≥0) := by exact_mod_cast (by omega : 0 < N)
      have h := (hE N hn0).2.2.2
      have he : K/(N : ℝ) = 4*V/(theta*(N : ℝ)) := by
        dsimp only [K]
        ring_nf
      rw [he]
      simpa only [B,A,NNReal.coe_natCast] using h
    have hBC (eps : ℝ) (heps : 0 < eps) :
        ∀ᵐ w ∂P, ∀ᶠ k : ℕ in atTop, (B (c k) w-m)^2 < eps := by
      let event : ℕ → Set C(ℝ≥0,ℝ) := fun k => {w | eps ≤ (B (c k) w-m)^2}
      have hProb (k : ℕ) :
          P (event k) ≤ ENNReal.ofReal ((K/eps)*(1/((k : ℝ)+1)^2)) := by
        have hm := mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun w => sq_nonneg (B (c k) w-m)) (hInt (c k) (hc k)) eps
        change eps*P.real (event k) ≤ ∫ w, (B (c k) w-m)^2 ∂P at hm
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
        ∀ᶠ k : ℕ in atTop, (B (c k) w-m)^2 < 1/((j : ℝ)+1) :=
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
    have hSq : Tendsto (fun k : ℕ => (B (c k) w-m)^2) atTop (nhds (0 : ℝ)) := by
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      obtain ⟨j,hj⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds heps)).exists
      filter_upwards [hw j] with k hk
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
      exact hk.trans hj
    have hSubseq : Tendsto (fun k : ℕ => B (c k) w) atTop (nhds m) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    let J : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, (w t.toNNReal)^n
    let S : ℕ → ℝ := fun N => J (N : ℝ)
    have hAeq (N : ℕ) : B N w = S N/(N : ℝ) := by
      dsimp only [B,S,J]
      ring_nf
    have hJMono : MonotoneOn J (Ici (0 : ℝ)) := by
      intro a ha b _ hab
      apply intervalIntegral.integral_mono_interval le_rfl ha hab
        (Eventually.of_forall fun t => pow_nonneg (hmem t.toNNReal).1 n)
      exact ((w.continuous.comp continuous_real_toNNReal).pow n).intervalIntegrable _ _
    have hMono : Monotone S := by
      intro N k hnk
      exact hJMono (Nat.cast_nonneg N) (Nat.cast_nonneg k) (by exact_mod_cast hnk)
    have hFull : Tendsto (fun N : ℕ => S N/(N : ℝ)) atTop (nhds m) := by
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
    have hAlgebra (N : ℕ) (T : ℝ) :
        (S N/(N : ℝ))*((N : ℝ)/T) = S N/T := by
      by_cases hn : N = 0
      · simp [hn,S,J]
      · have hnR : (N : ℝ) ≠ 0 := by exact_mod_cast hn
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
    exact Eventually.of_forall fun T => by dsimp only [A,J]; ring_nf

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_continuous_time_averages
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0) :
    ∀ᵐ w ∂P, ∀ f : ℝ → ℝ, Continuous f →
      Filter.Tendsto
        (fun T : ℝ≥0 => (1 / (T : ℝ)) *
          ∫ u in (0 : ℝ)..(T : ℝ), f (w u.toNNReal))
        Filter.atTop
        (nhds (∫ z, f z ∂ProbabilityTheory.betaMeasure theta1 theta2)) := by
  classical
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let beta := ProbabilityTheory.betaMeasure theta1 theta2
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hiB (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hAll : ∀ᵐ w ∂P, ∀ n : ℕ,
      Tendsto (fun T : ℝ≥0 => (1/(T : ℝ))*
        (∫ t in (0 : ℝ)..(T : ℝ), (w t.toNNReal)^n)) atTop
          (nhds (∫ z, z^n ∂beta)) :=
    ae_all_iff.mpr fun n => (hP.mutation_stationary_monomial_time_average h1 h2 hstat n).2
  filter_upwards [hAll,hP.2.2.1] with w hw hmem
  have hPoly (p : ℝ[X]) :
      Tendsto (fun T : ℝ≥0 => (1/(T : ℝ))*
        (∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal))) atTop
          (nhds (∫ z, p.eval z ∂beta)) := by
    have hB : (∫ z, p.eval z ∂beta) =
        ∑ i ∈ p.support, p.coeff i*(∫ z, z^i ∂beta) := by
      simp only [Polynomial.eval_eq_sum,Polynomial.sum]
      rw [integral_finsetSum (f := fun (i : ℕ) (z : ℝ) => p.coeff i*z^i)
        p.support (fun i _ => (hiB (fun z : ℝ => z^i) (by fun_prop)).const_mul _)]
      simp_rw [integral_const_mul]
    have hT (T : ℝ≥0) :
        (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal)) =
          ∑ i ∈ p.support, p.coeff i*((1/(T : ℝ))*
            (∫ t in (0 : ℝ)..(T : ℝ), (w t.toNNReal)^i)) := by
      simp only [Polynomial.eval_eq_sum,Polynomial.sum]
      rw [intervalIntegral.integral_finsetSum (s := p.support)
        (f := fun (i : ℕ) (t : ℝ) => p.coeff i*(w t.toNNReal)^i)
        (fun i _ => (by fun_prop : Continuous
          (fun t : ℝ => p.coeff i*(w t.toNNReal)^i)).intervalIntegrable _ _)]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring_nf
    rw [hB]
    have hh := tendsto_finsetSum p.support (fun i _ => (hw i).const_mul (p.coeff i))
    exact hh.congr' (Eventually.of_forall fun T => (hT T).symm)
  intro f hf
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (eps/3) (by positivity)
  have hCloseT (T : ℝ≥0) (hT : 0 < T) :
      |(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), f (w t.toNNReal))-
        (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal))| ≤ eps/3 := by
    have ht : 0 < (T : ℝ) := by exact_mod_cast hT
    have hNorm : |∫ t in (0 : ℝ)..(T : ℝ),
        f (w t.toNNReal)-p.eval (w t.toNNReal)| ≤ (eps/3)*(T : ℝ) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (T : ℝ)) (C := eps/3) (fun t _ => by
          rw [Real.norm_eq_abs,abs_sub_comm]
          exact (hp _ (hmem t.toNNReal)).le)
      simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.coe_nonneg] using hh
    have hRep :
        (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), f (w t.toNNReal))-
          (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal)) =
        (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ),
          f (w t.toNNReal)-p.eval (w t.toNNReal)) := by
      rw [intervalIntegral.integral_sub (f := fun t : ℝ => f (w t.toNNReal))
        (g := fun t : ℝ => p.eval (w t.toNNReal))
        ((hf.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
        ((p.continuous.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)]
      ring_nf
    rw [hRep,abs_mul,abs_of_nonneg (one_div_nonneg.mpr T.coe_nonneg)]
    calc
      _ ≤ (1/(T : ℝ))*((eps/3)*(T : ℝ)) :=
        mul_le_mul_of_nonneg_left hNorm (one_div_nonneg.mpr T.coe_nonneg)
      _ = _ := by field_simp
  have hCloseB : |(∫ z, f z ∂beta)-(∫ z, p.eval z ∂beta)| ≤ eps/3 := by
    rw [← integral_sub (hiB f hf) (hiB _ p.continuous)]
    have hh := norm_integral_le_of_norm_le_const (μ := beta) (C := eps/3)
      (f := fun z : ℝ => f z-p.eval z) (by
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2)] with z hz
        rw [Real.norm_eq_abs,abs_sub_comm]
        exact (hp z hz).le)
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hh
  have hNear := (Metric.tendsto_nhds.mp (hPoly p)) (eps/3) (by positivity)
  filter_upwards [hNear,eventually_gt_atTop (0 : ℝ≥0)] with T hNearT hT
  rw [Real.dist_eq] at hNearT ⊢
  have hReverse : |(∫ z, p.eval z ∂beta)-(∫ z, f z ∂beta)| ≤ eps/3 := by
    rw [abs_sub_comm]
    exact hCloseB
  calc
    _ ≤ |(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), f (w t.toNNReal))-
          (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal))|+
        |(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal))-
          (∫ z, f z ∂beta)| := abs_sub_le _ _ _
    _ ≤ |(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), f (w t.toNNReal))-
          (1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal))|+
        (|(1/(T : ℝ))*(∫ t in (0 : ℝ)..(T : ℝ), p.eval (w t.toNNReal))-
            (∫ z, p.eval z ∂beta)|+
          |(∫ z, p.eval z ∂beta)-(∫ z, f z ∂beta)|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ < eps := by linarith [hCloseT T hT]

end Rhone.Diffusion
