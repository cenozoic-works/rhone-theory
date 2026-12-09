/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.OneWayBoundaryAbsorption
public import Rhone.Diffusion.Boundary.BoundaryTimeOccupation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Uniform single-boundary mean hitting times with one-way mutation -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Rhone.Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.oneWayMutation_lower_mean_hit_bound
    {sigma theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 theta2 x P)
    (h2 : 0 < theta2) :
    let tau : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w =>
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t = 0})
    (∫⁻ w, tau w ∂P) ≤
      ENNReal.ofReal (4*Real.exp (2*|sigma|)/min (1/2 : ℝ) theta2) := by
  intro tau
  classical
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let k : ℝ := 2*|sigma|
  let d : ℝ := min (1/2 : ℝ) theta2
  let c : ℝ := Real.exp (-k)*d/4
  have hk : 0 ≤ k := mul_nonneg (by norm_num) (abs_nonneg _)
  have hd : 0 < d := lt_min (by norm_num) h2
  have hc : 0 < c := div_pos (mul_pos (Real.exp_pos _) hd) (by norm_num)
  let A := wfSelectionMutationGenerator sigma 0 theta2
  have hbarrier (eps : ℝ) (heps : 0 < eps) : ∃ f : ℝ → ℝ,
      ContDiff ℝ 2 f ∧ f 0 = 0 ∧
      (∀ z ∈ Icc (0 : ℝ) 1, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, A f z =
        -(Real.exp (-k*z)*(z+eps)^(-(1/2 : ℝ))/2)*
          (z*(1-z)/(4*(z+eps))+(|sigma|-sigma)*z*(1-z)+theta2*z/2)) := by
    let gamma : ℝ → ℝ := fun z =>
      eps/4+(z+eps-eps/4)*Real.smoothTransition (4*(z+eps)/eps-1)
    have hgampos (z : ℝ) : 0 < gamma z := by
      by_cases hz : eps/4 ≤ z+eps
      · exact add_pos_of_pos_of_nonneg (by linarith only [heps])
          (mul_nonneg (sub_nonneg.mpr hz) (Real.smoothTransition.nonneg _))
      · have hh : 4*(z+eps)/eps-1 ≤ 0 := by
          have hs : 4*(z+eps)/eps ≤ (1:ℝ) :=
            (div_le_iff₀ heps).mpr (by linarith only [hz])
          linarith only [hs]
        simp only [gamma, Real.smoothTransition.zero_of_nonpos hh, mul_zero, add_zero]
        linarith only [heps]
    have hgameq (z : ℝ) (hz : eps/2 ≤ z+eps) : gamma z = z+eps := by
      have hh : 1 ≤ 4*(z+eps)/eps-1 := by
        have hs := (le_div_iff₀ heps).mpr
          (show 2*eps ≤ 4*(z+eps) by linarith only [hz])
        linarith only [hs]
      simp only [gamma, Real.smoothTransition.one_of_one_le hh, mul_one]
      ring
    have hgamC : ContDiff ℝ 1 gamma := by
      apply ContDiff.add contDiff_const
      apply ContDiff.mul ((contDiff_id.add contDiff_const).sub contDiff_const)
      exact Real.smoothTransition.contDiff.comp (by fun_prop)
    let G : ℝ → ℝ := fun z => Real.exp (-k*z)*(gamma z)^(-(1/2 : ℝ))/2
    have hGC : ContDiff ℝ 1 G := by
      apply ContDiff.div_const
      apply ContDiff.mul (by fun_prop)
      exact hgamC.rpow_const_of_ne (fun z => (hgampos z).ne')
    have hGpos (z : ℝ) : 0 < G z :=
      div_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hgampos z) _))
        (by norm_num)
    let f : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, G y
    have hfd (z : ℝ) : HasDerivAt f (G z) z :=
      (hGC.continuous.integral_hasStrictDerivAt 0 z).hasDerivAt
    have hderiv : deriv f = G := funext fun z => (hfd z).deriv
    have hfC : ContDiff ℝ 2 f := by
      apply (contDiff_succ_iff_deriv (n := 1)).mpr
      refine ⟨fun z => (hfd z).differentiableAt, ?_, ?_⟩
      · norm_num
      · rw [hderiv]
        exact hGC
    have hGeq (z : ℝ) (hz : eps/2 ≤ z+eps) :
        G z = Real.exp (-k*z)*(z+eps)^(-(1/2 : ℝ))/2 := by
      dsimp only [G]
      rw [hgameq z hz]
    refine ⟨f, hfC, ?_, ?_, ?_⟩
    · simp only [f, intervalIntegral.integral_same]
    · intro z hz
      constructor
      · exact intervalIntegral.integral_nonneg hz.1 (fun y _ => (hGpos y).le)
      · have hhi (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) z) :
            G y ≤ (1/2 : ℝ)*y^((1/2 : ℝ)-1) := by
          rw [hGeq y (by linarith only [heps, hy.1])]
          have he : Real.exp (-k*y) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hy.1.le)
          have hp : (y+eps)^(-(1/2 : ℝ)) ≤ y^(-(1/2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hy.1 (by linarith only [heps]) (by norm_num)
          have hm := mul_le_mul he hp (Real.rpow_nonneg (by linarith only [hy.1, heps]) _)
            zero_le_one
          calc
            _ ≤ 1*y^(-(1/2 : ℝ))/2 := div_le_div_of_nonneg_right hm (by norm_num)
            _ = _ := by norm_num; ring
        have hh := intervalIntegral.integral_mono_on_of_le_Ioo hz.1
          (hGC.continuous.intervalIntegrable 0 z)
          ((intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : -1 < (1/2 : ℝ)-1)).const_mul (1/2 : ℝ)) hhi
        have hp : (∫ y in (0 : ℝ)..z, (1/2 : ℝ)*y^((1/2 : ℝ)-1)) =
            z^(1/2 : ℝ) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by norm_num : -1 < (1/2 : ℝ)-1))]
          norm_num
          ring
        rw [hp] at hh
        exact hh.trans (Real.rpow_le_one hz.1 hz.2 (by norm_num))
    · intro z hz
      have hz0 : 0 < z+eps := add_pos_of_nonneg_of_pos hz.1 heps
      have hEq : G =ᶠ[𝓝 z] (fun y =>
          Real.exp (-k*y)*(y+eps)^(-(1/2 : ℝ))/2) := by
        filter_upwards [eventually_gt_nhds
          (show -eps/2 < z by linarith only [heps, hz.1])] with y hy
        exact hGeq y (by linarith only [hy])
      have hOrig : HasDerivAt
          (fun y : ℝ => Real.exp (-k*y)*(y+eps)^(-(1/2 : ℝ))/2)
          ((Real.exp (-k*z)*(z+eps)^(-(1/2 : ℝ))/2)*
            (-k-1/(2*(z+eps)))) z := by
        have hdg := ((hasDerivAt_id z).add_const eps).rpow_const
          (Or.inl hz0.ne') (p := -(1/2 : ℝ))
        have hdg' := (((hasDerivAt_id z).const_mul (-k)).exp.mul hdg).div_const 2
        convert hdg' using 1
        · rfl
        · have hp : (z+eps)^(-(1/2 : ℝ)-1) =
              (z+eps)^(-(1/2 : ℝ))/(z+eps) := by
            rw [Real.rpow_sub hz0, Real.rpow_one]
          simp only [id_eq, one_mul] at *
          rw [hp]
          field_simp [hz0.ne']
          ring
      have hdd : deriv (deriv f) z = G z*(-k-1/(2*(z+eps))) := by
        rw [hderiv, hEq.deriv_eq, hOrig.deriv, hGeq z (by linarith only [heps, hz.1])]
      dsimp only [A, wfSelectionMutationGenerator, wfGenerator]
      rw [hdd, hderiv, hGeq z (by linarith only [heps, hz.1])]
      dsimp only [k]
      field_simp [hz0.ne']
      ring
  let eps : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  choose f hfC hf0 hfUnit hfGen using fun n => hbarrier (eps n) (heps n)
  have hAc (n : ℕ) : Continuous (A (f n)) := by
    have h1 : Continuous (deriv (f n)) := ((hfC n).deriv' (n := 1)).continuous
    have h2 := continuous_deriv_deriv_of_contDiff_two (hfC n)
    change Continuous (fun z => z*(1-z)/2*deriv (deriv (f n)) z +
      (sigma*z*(1-z)+(0*(1-z)-theta2*z)/2)*deriv (f n) z)
    fun_prop
  have hnon (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ -A (f n) z := by
    rw [hfGen n z hz, neg_mul, neg_neg]
    have hs : 0 ≤ |sigma|-sigma := sub_nonneg.mpr (le_abs_self _)
    have he : 0 ≤ z+eps n := add_nonneg hz.1 (heps n).le
    have hz0 := hz.1
    have hz1 : 0 ≤ 1-z := sub_nonneg.mpr hz.2
    positivity
  have hclamp (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      min (-A (f n) z) c ∈ Icc (0 : ℝ) c :=
    ⟨le_min (hnon n z hz) hc.le, min_le_right _ _⟩
  have hlimit (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => min (-A (f n) z) c) atTop
        (𝓝 (c*(Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z)) := by
    by_cases hz0 : z = 0
    · subst z
      have hh (n : ℕ) : A (f n) 0 = 0 := by rw [hfGen n 0 hz]; ring
      have hnot : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
      simp only [hh, neg_zero, min_eq_left hc.le, Set.indicator_of_notMem hnot, mul_zero]
      exact tendsto_const_nhds
    · have hzpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
      have hpow : Tendsto (fun n => (z+eps n)^(-(1/2 : ℝ))) atTop
          (𝓝 (z^(-(1/2 : ℝ)))) := by
        apply Filter.Tendsto.rpow_const _ (Or.inl hz0)
        simpa only [eps, add_zero] using
          (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hdiv : Tendsto (fun n => z*(1-z)/(4*(z+eps n))) atTop
          (𝓝 (z*(1-z)/(4*z))) := by
        apply tendsto_const_nhds.div _ (by positivity : 4*z ≠ 0)
        simpa only [eps, add_zero] using
          ((tendsto_const_nhds (x := z)).add
            tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 4
      let L : ℝ := (Real.exp (-k*z)*z^(-(1/2 : ℝ))/2)*
        (z*(1-z)/(4*z)+(|sigma|-sigma)*z*(1-z)+theta2*z/2)
      have hLlim : Tendsto (fun n => -A (f n) z) atTop (𝓝 L) := by
        simp_rw [hfGen _ z hz, neg_mul, neg_neg]
        simpa only [L, neg_mul] using ((hpow.const_mul (Real.exp (-k*z))).div_const 2).mul
          ((hdiv.add_const ((|sigma|-sigma)*z*(1-z))).add_const (theta2*z/2))
      have he : Real.exp (-k) ≤ Real.exp (-k*z) := Real.exp_le_exp.mpr
        (by nlinarith only [mul_nonneg hk (sub_nonneg.mpr hz.2)])
      have hp : 1 ≤ z^(-(1/2 : ℝ)) := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos hzpos hz.2 (by norm_num : -(1/2 : ℝ) ≤ 0)
      have hg : Real.exp (-k)/2 ≤ Real.exp (-k*z)*z^(-(1/2 : ℝ))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa only [mul_one] using mul_le_mul he hp zero_le_one (Real.exp_pos _).le
      have hcoef : d/2 ≤ z*(1-z)/(4*z)+(|sigma|-sigma)*z*(1-z)+theta2*z/2 := by
        have heq : z*(1-z)/(4*z) = (1-z)/4 := by field_simp
        rw [heq]
        have hd1 : d ≤ (1/2 : ℝ) := min_le_left _ _
        have hd2 : d ≤ theta2 := min_le_right _ _
        have ha := mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hz.2)
        have hb := mul_nonneg (sub_nonneg.mpr hd2) hz.1
        have hs := mul_nonneg (mul_nonneg
          (sub_nonneg.mpr (le_abs_self sigma)) hz.1) (sub_nonneg.mpr hz.2)
        nlinarith only [ha, hb, hs]
      have hLc : c ≤ L := by
        have hh := mul_le_mul hg hcoef (by positivity : 0 ≤ d/2)
          (by positivity : 0 ≤ Real.exp (-k*z)*z^(-(1/2 : ℝ))/2)
        have heq : Real.exp (-k)/2*(d/2) = c := by dsimp only [c]; ring
        rw [heq] at hh
        exact hh
      have hi : (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z = 1 :=
        Set.indicator_of_mem hzpos _
      simpa only [hi, mul_one, min_eq_right hLc] using hLlim.min (tendsto_const_nhds (x := c))
  let half : C(ℝ, ℝ) := ⟨fun z => z/2, continuous_id.div_const 2⟩
  let Half : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun w => half.comp w
  have hHalfc : Continuous Half := half.continuous_postcomp
  let O (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
    ∫ u in (0 : ℝ)..(T : ℝ), (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)
  have hOmean (T : ℝ≥0) : Integrable (O T) P ∧ (∫ w, O T w ∂P) ≤ 1/c := by
    let J (n : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ :=
      ∫ u in (0 : ℝ)..(T : ℝ), A (f n) (w u.toNNReal)
    let K (n : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ :=
      ∫ u in (0 : ℝ)..(T : ℝ), min (-A (f n) (w u.toNNReal)) c
    have hGc (n : ℕ) : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ =>
        A (f n) (p.1 p.2.toNNReal)) :=
      (hAc n).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hJc (n : ℕ) : Continuous (J n) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hGc n) _ _
    have hKc (n : ℕ) : Continuous (K n) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hGc n).neg.min continuous_const) _ _
    have hFi (n : ℕ) (v : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) => f n (w v)) P := by
      apply Integrable.of_bound ((hfC n).continuous.comp
        (continuous_eval_const v)).aestronglyMeasurable 1
      filter_upwards [hP.mem] with w hw
      change ‖f n (w v)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hfUnit n _ (hw v)).1]
      exact (hfUnit n _ (hw v)).2
    have hJi (n : ℕ) : Integrable (J n) P := by
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hAc n).continuousOn
      apply Integrable.of_bound (hJc n).aestronglyMeasurable (|D| * T)
      filter_upwards [hP.mem] with w hw
      simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (T : ℝ)) (C := |D|)
          (fun u _ => (hD _ (hw _)).trans (le_abs_self D)))
    have hKb (n : ℕ) : ∀ᵐ w ∂P, ‖K n w‖ ≤ c*T := by
      filter_upwards [hP.mem] with w hw
      simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (T : ℝ)) (C := c) (fun u _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hclamp n _ (hw _)).1]
            exact (hclamp n _ (hw _)).2))
    have hKi (n : ℕ) : Integrable (K n) P :=
      Integrable.of_bound (hKc n).aestronglyMeasurable (c*T) (hKb n)
    have hJmean (n : ℕ) : (∫ w, J n w ∂P) =
        (∫ w, f n (w T) ∂P) - ∫ w, f n (w 0) ∂P := by
      have hh := hP.martingale_contDiff (hfC n) 0 T zero_le 0 Fin.elim0
        (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
      simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] at hh
      change (∫ w, f n (w T)-f n (w 0)-J n w ∂P) = 0 at hh
      have hsub : Integrable (fun w : C(ℝ≥0, ℝ) => f n (w T)-f n (w 0)) P := by
        exact ((hFi n T).sub (hFi n 0)).congr
          (ae_of_all _ fun w => by simp only [Pi.sub_apply])
      rw [integral_sub hsub (hJi n), integral_sub (hFi n T) (hFi n 0)] at hh
      linarith only [hh]
    have hKmean (n : ℕ) : (∫ w, K n w ∂P) ≤ 1 := by
      have hcmp : (∫ w, K n w ∂P) ≤ ∫ w, -J n w ∂P := by
        apply integral_mono_ae (hKi n) (hJi n).neg
        filter_upwards [hP.mem] with w hw
        change K n w ≤ -J n w
        rw [show -J n w = ∫ u in (0 : ℝ)..(T : ℝ), -A (f n) (w u.toNNReal) from
          (intervalIntegral.integral_neg).symm]
        apply intervalIntegral.integral_mono_on T.coe_nonneg
          (((hAc n).comp (w.continuous.comp continuous_real_toNNReal)).neg.min
            continuous_const |>.intervalIntegrable _ _)
          (((hAc n).comp (w.continuous.comp continuous_real_toNNReal)).neg.intervalIntegrable _ _)
        intro u hu
        exact min_le_left _ _
      rw [integral_neg, hJmean] at hcmp
      have hterm : 0 ≤ ∫ w, f n (w T) ∂P :=
        integral_nonneg_of_ae (hP.mem.mono fun w hw => (hfUnit n _ (hw T)).1)
      have hinit : (∫ w, f n (w 0) ∂P) ≤ 1 := by
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono_ae (hFi n 0) (integrable_const (1 : ℝ))
            (hP.mem.mono fun w hw => (hfUnit n _ (hw 0)).2)
      linarith only [hcmp, hterm, hinit]
    have hKlim : ∀ᵐ w ∂P, Tendsto (fun n => K n w) atTop (𝓝 (c*O T w)) := by
      filter_upwards [hP.mem] with w hw
      have hh : Tendsto (fun n => K n w) atTop
          (𝓝 (∫ u in (0 : ℝ)..(T : ℝ),
            c*(Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal))) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ => c)
        · exact Eventually.of_forall fun n =>
            (((hAc n).comp (w.continuous.comp continuous_real_toNNReal)).neg.min
              continuous_const).aestronglyMeasurable
        · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hclamp n _ (hw _)).1]
            exact (hclamp n _ (hw _)).2
        · exact intervalIntegrable_const
        · exact ae_of_all _ fun u _ => hlimit _ (hw _)
      simpa only [O, intervalIntegral.integral_const_mul] using hh
    have hOm : AEStronglyMeasurable (O T) P := by
      have hh := (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (hKc n).aestronglyMeasurable) hKlim).const_mul c⁻¹
      convert hh using 1
      funext w
      field_simp [hc.ne']
    have hOb (w : C(ℝ≥0, ℝ)) : ‖O T w‖ ≤ (T : ℝ) := by
      simpa only [one_mul, sub_zero, abs_of_nonneg T.coe_nonneg] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ)) (fun u _ => by
            by_cases hz : w u.toNNReal ∈ Ioi (0 : ℝ) <;> simp [hz]))
    have hOi : Integrable (O T) P := Integrable.of_bound hOm T (ae_of_all _ hOb)
    have hlim := tendsto_integral_of_dominated_convergence (fun _ => c*T)
      (fun n => (hKc n).aestronglyMeasurable) (integrable_const _) hKb hKlim
    have hh := le_of_tendsto hlim (Eventually.of_forall hKmean)
    rw [integral_const_mul] at hh
    exact ⟨hOi, (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh)⟩
  let rho : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w => wfFirstBoundaryTime (Half w)
  have hrhom : Measurable rho := measurable_wfFirstBoundaryTime.comp hHalfc.measurable
  have hrhoeq : rho =ᵐ[P] tau := by
    filter_upwards [hP.mem] with w hw
    have hs : {t : ℝ≥0 | (Half w) t = 0 ∨ (Half w) t = 1} =
        {t : ℝ≥0 | w t = 0} := by
      ext t
      change w t/2 = 0 ∨ w t/2 = 1 ↔ w t = 0
      constructor
      · rintro (hh | hh)
        · linarith only [hh]
        · linarith only [hh, (hw t).2]
      · intro hh
        exact Or.inl (by rw [hh]; ring)
    change sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t : ℝ≥0 | (Half w) t = 0 ∨ (Half w) t = 1}) = _
    rw [hs]
  have hOeq (T : ℝ≥0) : O T =ᵐ[P] fun w => wfInteriorOccupation T (Half w) := by
    filter_upwards [hP.mem] with w hw
    apply intervalIntegral.integral_congr
    intro u hu
    change (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal) =
      (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (w u.toNNReal/2)
    by_cases hz : 0 < w u.toNNReal
    · have hh : w u.toNNReal/2 ∈ Ioo (0 : ℝ) 1 := by
        constructor <;> linarith only [hz, (hw u.toNNReal).2]
      rw [Set.indicator_of_mem (s := Ioi (0 : ℝ)) hz, Set.indicator_of_mem hh]
    · have hh : w u.toNNReal/2 ∉ Ioo (0 : ℝ) 1 := by
        intro hh
        linarith only [hh.1, hz]
      rw [Set.indicator_of_notMem (s := Ioi (0 : ℝ)) hz, Set.indicator_of_notMem hh]
  have hOT (T : ℝ≥0) : (fun w => ENNReal.ofReal (O T w)) =ᵐ[P]
      fun w => min (T : ℝ≥0∞) (rho w) := by
    filter_upwards [hP.mem, hP.lower_boundary_absorbing_ae h2.le, hOeq T] with w hw ha ho
    have hhalfmem : ∀ t : ℝ≥0, (Half w) t ∈ Icc (0 : ℝ) 1 := by
      intro t
      change w t/2 ∈ Icc (0 : ℝ) 1
      constructor <;> linarith only [(hw t).1, (hw t).2]
    have hhalfabs : (∀ s t : ℝ≥0, s ≤ t → (Half w) s = 0 → (Half w) t = 0) ∧
        (∀ s t : ℝ≥0, s ≤ t → (Half w) s = 1 → (Half w) t = 1) := by
      constructor
      · intro s t hst hs
        have hs0 : w s = 0 := by change w s/2 = 0 at hs; linarith only [hs]
        change w t/2 = 0
        rw [ha s t hst hs0]
        ring
      · intro s t hst hs
        change w s/2 = 1 at hs
        linarith only [hs, (hw s).2]
    rw [ho]
    exact wfInteriorOccupation_eq_min_firstBoundaryTime (Half w) hhalfmem hhalfabs T
  let F : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞ := fun n w => min (n : ℝ≥0∞) (rho w)
  have hFm (n : ℕ) : Measurable (F n) := measurable_const.min hrhom
  have hFfinite (n : ℕ) (w : C(ℝ≥0, ℝ)) : F n w ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (min_le_left _ _)
  have hFi (n : ℕ) : Integrable (fun w => (F n w).toReal) P := by
    apply Integrable.of_bound (hFm n).ennreal_toReal.aestronglyMeasurable (n : ℝ)
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      simpa only [ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (by simp : (n : ℝ≥0∞) ≠ ∞) (min_le_left _ (rho w))
  have hFK (n : ℕ) : (∫⁻ w, F n w ∂P) ≤ ENNReal.ofReal (1/c) := by
    have hOpos (w : C(ℝ≥0, ℝ)) : 0 ≤ O (n : ℝ≥0) w :=
      intervalIntegral.integral_nonneg_of_forall (by positivity)
        (fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have heq : (fun w => (F n w).toReal) =ᵐ[P] O (n : ℝ≥0) := by
      filter_upwards [hOT (n : ℝ≥0)] with w hw
      have hh := congrArg ENNReal.toReal hw
      simpa only [ENNReal.toReal_ofReal (hOpos w), ENNReal.coe_natCast, F] using hh.symm
    calc
      _ = ∫⁻ w, ENNReal.ofReal ((F n w).toReal) ∂P :=
        lintegral_congr_ae (ae_of_all _ fun w => (ENNReal.ofReal_toReal (hFfinite n w)).symm)
      _ = ENNReal.ofReal (∫ w, (F n w).toReal ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hFi n)
          (ae_of_all _ fun w => ENNReal.toReal_nonneg)).symm
      _ = ENNReal.ofReal (∫ w, O (n : ℝ≥0) w ∂P) :=
        congrArg ENNReal.ofReal (integral_congr_ae heq)
      _ ≤ ENNReal.ofReal (1/c) := ENNReal.ofReal_le_ofReal (hOmean (n : ℝ≥0)).2
  have hmono : Monotone F := by
    intro i j hij w
    exact min_le_min_right _ (by exact_mod_cast hij)
  have hsup (w : C(ℝ≥0, ℝ)) : (⨆ n, F n w) = rho w := by
    change (⨆ n : ℕ, (n : ℝ≥0∞) ⊓ rho w) = _
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  have hmean : (∫⁻ w, rho w ∂P) ≤ ENNReal.ofReal (1/c) := by
    calc
      _ = ∫⁻ w, ⨆ n, F n w ∂P :=
        lintegral_congr_ae (ae_of_all _ fun w => (hsup w).symm)
      _ = ⨆ n, ∫⁻ w, F n w ∂P := lintegral_iSup hFm hmono
      _ ≤ ENNReal.ofReal (1/c) := iSup_le hFK
  have hconstant : 1/c = 4*Real.exp (2*|sigma|)/min (1/2 : ℝ) theta2 := by
    dsimp only [c, d, k]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero, hd.ne']
  rw [hconstant] at hmean
  exact (lintegral_congr_ae hrhoeq).symm.le.trans hmean

theorem IsWrightFisherSelectionMutationDiffusionLaw.oneWayMutation_upper_mean_hit_bound
    {sigma theta1 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 0 x P)
    (h1 : 0 < theta1) :
    let tau : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w =>
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t = 1})
    (∫⁻ w, tau w ∂P) ≤
      ENNReal.ofReal (4*Real.exp (2*|sigma|)/min (1/2 : ℝ) theta1) := by
  intro tau
  let e : C(ℝ≥0, ℝ) ≃ᵐ C(ℝ≥0, ℝ) :=
    { toFun := wfSMReflectPath
      invFun := wfSMReflectPath
      left_inv := wfSMReflectPath_involutive
      right_inv := wfSMReflectPath_involutive
      measurable_toFun := continuous_wfSMReflectPath.measurable
      measurable_invFun := continuous_wfSMReflectPath.measurable }
  let tau0 : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w =>
    sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t = 0})
  have hh := hP.reflect.oneWayMutation_lower_mean_hit_bound h1
  change (∫⁻ w, tau0 w ∂P.map e) ≤ _ at hh
  rw [e.measurableEmbedding.lintegral_map] at hh
  have heq (w : C(ℝ≥0, ℝ)) : tau0 (e w) = tau w := by
    have hs : {t : ℝ≥0 | (e w) t = 0} = {t : ℝ≥0 | w t = 1} := by
      ext t
      change 1-w t = 0 ↔ w t = 1
      constructor <;> intro ht <;> linarith only [ht]
    change sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | (e w) t = 0}) = _
    rw [hs]
  simpa only [heq, abs_neg] using hh

end Rhone.Diffusion
