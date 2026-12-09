/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.FirstExitDynkin
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Actual subcritical mutation boundary accessibility

Source: durrett2008, Thm 7.18, p. 293; durrett2008, Thm 7.19, p. 294. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_boundary_accessible
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h1lt : theta1 < 1) (h2 : 0 ≤ theta2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T : ℝ≥0, 0 < P (wfHitsBy 0 T) := by
  classical
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  have hx0 : 0 < x := hx.1
  let b : ℝ := (x+1)/2
  let r : ℝ := (1-theta1)/2
  let k : ℝ := 2*|sigma|
  have hxb : x < b := by dsimp only [b]; linarith only [hx.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith only [hx.2]
  have hb0 : 0 < b := hx.1.trans hxb
  have hr0 : 0 < r := by dsimp only [r]; linarith only [h1lt]
  have hr1 : r ≤ 1/2 := by dsimp only [r]; linarith only [h1]
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let m : ℝ := r*Real.exp (-k*b)*b^(r-1)
  let c : ℝ := r*(1-b)/2*m
  let K : ℝ := x^r
  let d : ℝ := (b-x)*m
  have hm0 : 0 < m := mul_pos (mul_pos hr0 (Real.exp_pos _)) (Real.rpow_pos_of_pos hb0 _)
  have hc0 : 0 < c := mul_pos (div_pos (mul_pos hr0 (sub_pos.mpr hb1))
    (by norm_num)) hm0
  have hK0 : 0 < K := Real.rpow_pos_of_pos hx.1 _
  have hd0 : 0 < d := mul_pos (sub_pos.mpr hxb) hm0
  have hTests (eps : ℝ) (heps : 0 < eps) (hepsx : eps < x) :
      ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f eps = 0 ∧
        (∀ z ∈ Icc eps b, 0 ≤ f z) ∧ f x ≤ K ∧ d ≤ f b-f x ∧
        (∀ z ∈ Icc eps b, wfSelectionMutationGenerator sigma theta1 theta2 f z ≤ -c) := by
    let gamma : ℝ → ℝ := fun z => eps/4+(z-eps/4)*Real.smoothTransition (4*z/eps-1)
    have hgampos (z : ℝ) : 0 < gamma z := by
      by_cases hz : eps/4 ≤ z
      · exact add_pos_of_pos_of_nonneg (by linarith only [heps])
          (mul_nonneg (sub_nonneg.mpr hz) (Real.smoothTransition.nonneg _))
      · have hh : 4*z/eps-1 ≤ 0 := by
          have hs : 4*z/eps ≤ (1:ℝ) := (div_le_iff₀ heps).mpr (by linarith only [hz])
          linarith only [hs]
        simp only [gamma, Real.smoothTransition.zero_of_nonpos hh, mul_zero, add_zero]
        linarith only [heps]
    have hgameq (z : ℝ) (hz : eps/2 ≤ z) : gamma z = z := by
      have hh : 1 ≤ 4*z/eps-1 := by
        have hs := (le_div_iff₀ heps).mpr (show 2*eps ≤ 4*z by linarith only [hz])
        linarith only [hs]
      simp only [gamma, Real.smoothTransition.one_of_one_le hh, mul_one]
      ring
    have hgamC : ContDiff ℝ 1 gamma := by
      apply ContDiff.add contDiff_const
      apply ContDiff.mul (contDiff_id.sub contDiff_const)
      exact Real.smoothTransition.contDiff.comp (by fun_prop)
    let G : ℝ → ℝ := fun z => r*Real.exp (-k*gamma z)*(gamma z)^(r-1)
    have hGC : ContDiff ℝ 1 G := by
      apply ContDiff.mul
      · exact contDiff_const.mul ((contDiff_const.mul hgamC).exp)
      · exact hgamC.rpow_const_of_ne (fun z => (hgampos z).ne')
    have hGpos (z : ℝ) : 0 < G z :=
      mul_pos (mul_pos hr0 (Real.exp_pos _)) (Real.rpow_pos_of_pos (hgampos z) _)
    let f : ℝ → ℝ := fun z => ∫ y in eps..z, G y
    have hfd (z : ℝ) : HasDerivAt f (G z) z :=
      (hGC.continuous.integral_hasStrictDerivAt eps z).hasDerivAt
    have hderiv : deriv f = G := funext fun z => (hfd z).deriv
    have hfC : ContDiff ℝ 2 f := by
      apply (contDiff_succ_iff_deriv (n := 1)).mpr
      refine ⟨fun z => (hfd z).differentiableAt, ?_, ?_⟩
      · norm_num
      · rw [hderiv]
        exact hGC
    have hGeq (z : ℝ) (hz : eps/2 ≤ z) : G z = r*Real.exp (-k*z)*z^(r-1) := by
      dsimp only [G]
      rw [hgameq z hz]
    have hGlo (z : ℝ) (hz : z ∈ Icc eps b) : m ≤ G z := by
      have hz0 : 0 < z := heps.trans_le hz.1
      rw [hGeq z (by linarith only [heps, hz.1])]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith only [mul_nonneg hk (sub_nonneg.mpr hz.2)])) hr0.le
      · exact Real.rpow_le_rpow_of_nonpos hz0 hz.2 (by linarith only [hr1])
      · exact Real.rpow_nonneg hb0.le _
      · exact mul_nonneg hr0.le (Real.exp_pos _).le
    have hGhi (z : ℝ) (hz : z ∈ Icc eps b) : G z ≤ r*z^(r-1) := by
      rw [hGeq z (by linarith only [heps, hz.1])]
      have he : Real.exp (-k*z) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (heps.le.trans hz.1))
      calc
        _ = (r*z^(r-1))*Real.exp (-k*z) := by ring
        _ ≤ (r*z^(r-1))*1 := mul_le_mul_of_nonneg_left he
          (mul_nonneg hr0.le (Real.rpow_nonneg (heps.le.trans hz.1) _))
        _ = _ := mul_one _
    refine ⟨f, hfC, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [f, intervalIntegral.integral_same]
    · intro z hz
      exact intervalIntegral.integral_nonneg hz.1 (fun y _ => (hGpos y).le)
    · have hh := intervalIntegral.integral_mono_on hepsx.le
        (hGC.continuous.intervalIntegrable eps x)
        ((intervalIntegral.intervalIntegrable_rpow'
          (by linarith only [hr0] : -1 < r-1)).const_mul r)
        (fun z hz => hGhi z ⟨hz.1, hz.2.trans hxb.le⟩)
      have hp : (∫ z in eps..x, r*z^(r-1)) = x^r-eps^r := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith only [hr0] : -1 < r-1))]
        rw [show r-1+1=r by ring]
        field_simp [hr0.ne']
      rw [hp] at hh
      exact hh.trans (sub_le_self _ (Real.rpow_nonneg heps.le _))
    · have hh := intervalIntegral.integral_mono_on hxb.le
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => m) volume x b)
        (hGC.continuous.intervalIntegrable x b)
        (fun z hz => hGlo z ⟨hepsx.le.trans hz.1, hz.2⟩)
      have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hGC.continuous.intervalIntegrable eps x) (hGC.continuous.intervalIntegrable x b)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
      change (b-x)*m ≤ (∫ y in eps..b, G y)-(∫ y in eps..x, G y)
      linarith only [hh, hs]
    · intro z hz
      have hz0 : 0 < z := heps.trans_le hz.1
      have hEq : G =ᶠ[𝓝 z] (fun y => r*Real.exp (-k*y)*y^(r-1)) := by
        filter_upwards [eventually_gt_nhds (show eps/2 < z by linarith only [heps, hz.1])] with y hy
        exact hGeq y hy.le
      have hOrig : HasDerivAt (fun y : ℝ => r*Real.exp (-k*y)*y^(r-1))
          ((r*Real.exp (-k*z)*z^(r-1))*(-k+(r-1)/z)) z := by
        have hd := (((hasDerivAt_id z).const_mul (-k)).exp.const_mul r).mul
          ((hasDerivAt_id z).rpow_const (Or.inl hz0.ne') (p := r-1))
        convert hd using 1
        · rfl
        · have hp : z^(r-1-1) = z^(r-1)/z := by rw [Real.rpow_sub hz0, Real.rpow_one]
          simp only [id_eq, one_mul] at *
          rw [hp]
          ring
      have hdd : deriv (deriv f) z = G z*(-k+(r-1)/z) := by
        rw [hderiv, hEq.deriv_eq, hOrig.deriv, hGeq z (by linarith only [heps, hz.1])]
      have hcoef : z*(1-z)/2*(-k+(r-1)/z) +
          (sigma*z*(1-z)+(theta1*(1-z)-theta2*z)/2) =
          -r*(1-z)/2+(sigma-|sigma|)*z*(1-z)-theta2*z/2 := by
        dsimp only [r, k]
        field_simp [hz0.ne']
        ring
      have hform : wfSelectionMutationGenerator sigma theta1 theta2 f z =
          G z*(-r*(1-z)/2+(sigma-|sigma|)*z*(1-z)-theta2*z/2) := by
        rw [wfSelectionMutationGenerator, wfGenerator, hdd, hderiv]
        calc
          _ = G z*(z*(1-z)/2*(-k+(r-1)/z) +
            (sigma*z*(1-z)+(theta1*(1-z)-theta2*z)/2)) := by ring
          _ = _ := by rw [hcoef]
      have hz1 : z ≤ 1 := hz.2.trans hb1.le
      have hsel : (sigma-|sigma|)*z*(1-z) ≤ 0 := by
        have hh := mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_abs_self sigma)) (mul_nonneg hz0.le (sub_nonneg.mpr hz1))
        simpa only [mul_assoc] using hh
      have hmut : 0 ≤ theta2*z/2 := div_nonneg (mul_nonneg h2 hz0.le) (by norm_num)
      have hfac : r*(1-b)/2 ≤ r*(1-z)/2 := by
        nlinarith only [mul_nonneg hr0.le (sub_nonneg.mpr hz.2)]
      have hp := mul_le_mul hfac (hGlo z hz) hm0.le
        (div_nonneg (mul_nonneg hr0.le (sub_nonneg.mpr hz1)) (by norm_num))
      rw [hform]
      have hh := mul_le_mul_of_nonneg_left
        (show -r*(1-z)/2+(sigma-|sigma|)*z*(1-z)-theta2*z/2 ≤ -r*(1-z)/2 by
          linarith only [hsel, hmut]) (hGpos z).le
      dsimp only [c]
      nlinarith only [hp, hh]
  let q : ℝ := 1-K/(K+d)
  have hq0 : 0 < q := by
    have hh : K/(K+d) < 1 := (div_lt_one (add_pos hK0 hd0)).mpr (by linarith only [hd0])
    dsimp only [q]
    linarith only [hh]
  obtain ⟨N, hN⟩ := exists_nat_gt (2*K/(c*q))
  let T : ℝ≥0 := (N:ℝ≥0)+1
  have hT0 : 0 < (T:ℝ) := by dsimp only [T]; positivity
  have hsmall : K/(c*(T:ℝ)) < q/2 := by
    have hh := (div_lt_iff₀ (mul_pos hc0 hq0)).mp hN
    apply (div_lt_iff₀ (mul_pos hc0 hT0)).mpr
    have ht : (T:ℝ) = (N:ℝ)+1 := by simp only [T, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one]
    rw [ht]
    nlinarith only [hh, mul_pos hc0 hq0]
  have hExit (eps : ℝ) (hepsx : eps < x) :
      let tau : E → ℝ≥0 := fun w =>
        (min (wfFirstBoundaryTime
          (⟨fun t : ℝ≥0 => (w t-eps)/(b-eps), by fun_prop⟩ : C(ℝ≥0, ℝ)))
          (T:ℝ≥0∞)).toNNReal
      Measurable tau ∧ (∀ w, tau w ≤ T) ∧
        ∀ w, w 0 = x → (∀ s : ℝ≥0, s ≤ tau w → w s ∈ Icc eps b) ∧
          (tau w < T → w (tau w) = eps ∨ w (tau w) = b) := by
    intro tau
    let affine : C(ℝ, ℝ) := ⟨fun z => (z-eps)/(b-eps), by fun_prop⟩
    let A : E → C(ℝ≥0, ℝ) := fun w => affine.comp w
    let theta : E → ℝ≥0∞ := fun w => wfFirstBoundaryTime (A w)
    have hden : 0 < b-eps := sub_pos.mpr (hepsx.trans hxb)
    have hcap (w : E) : tau w = (min (theta w) (T:ℝ≥0∞)).toNNReal := rfl
    have htheta : Measurable theta := measurable_wfFirstBoundaryTime.comp
      (ContinuousMap.continuous_postcomp affine).measurable
    have htm : Measurable tau := (htheta.min measurable_const).ennreal_toNNReal
    have hle (w : E) : tau w ≤ T := by
      apply ENNReal.coe_le_coe.mp
      have hnf : min (theta w) (T:ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
      rw [hcap, ENNReal.coe_toNNReal hnf]
      exact min_le_right _ _
    have hHitLe (w : E) (v : ℝ≥0) (hv : w v = eps ∨ w v = b) : tau w ≤ v := by
      have hh : theta w ≤ (v:ℝ≥0∞) := by
        apply (wfFirstBoundaryTime_le_iff (A w) v).2
        rcases hv with hv | hv
        · left
          refine ⟨v, le_rfl, ?_⟩
          simp only [A, affine, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv,
            sub_self, zero_div]
        · right
          refine ⟨v, le_rfl, ?_⟩
          simp only [A, affine, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv,
            div_self hden.ne']
      apply ENNReal.coe_le_coe.mp
      have hnf : min (theta w) (T:ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
      rw [hcap, ENNReal.coe_toNNReal hnf]
      exact (min_le_left _ _).trans hh
    refine ⟨htm, hle, ?_⟩
    intro w hw
    constructor
    · intro s hs
      constructor
      · by_contra hh
        have hbad : w s < eps := lt_of_not_ge hh
        obtain ⟨v, hv, he⟩ := intermediate_value_Icc' (zero_le : (0:ℝ≥0) ≤ s)
          w.continuous.continuousOn (show eps ∈ Icc (w s) (w 0) from
            ⟨hbad.le, by rw [hw]; exact hepsx.le⟩)
        have hne : v ≠ s := by
          intro hvs
          have hh' : w s = eps := hvs ▸ he
          linarith only [hbad, hh']
        have hlt : v < s := lt_of_le_of_ne hv.2 hne
        exact (not_le_of_gt hlt) (hs.trans (hHitLe w v (Or.inl he)))
      · by_contra hh
        have hbad : b < w s := lt_of_not_ge hh
        obtain ⟨v, hv, he⟩ := intermediate_value_Icc (zero_le : (0:ℝ≥0) ≤ s)
          w.continuous.continuousOn (show b ∈ Icc (w 0) (w s) from
            ⟨by rw [hw]; exact hxb.le, hbad.le⟩)
        have hne : v ≠ s := by
          intro hvs
          have hh' : w s = b := hvs ▸ he
          linarith only [hbad, hh']
        have hlt : v < s := lt_of_le_of_ne hv.2 hne
        exact (not_le_of_gt hlt) (hs.trans (hHitLe w v (Or.inr he)))
    · intro ht
      have hthetaT : theta w ≤ (T:ℝ≥0∞) := by
        by_contra hh
        have hh' : (T:ℝ≥0∞) ≤ theta w := (lt_of_not_ge hh).le
        have he : tau w = T := by rw [hcap, min_eq_right hh', ENNReal.toNNReal_coe]
        exact (ne_of_lt ht) he
      have hnf : theta w ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hthetaT
      have hcoe : (tau w:ℝ≥0∞) = theta w := by
        rw [hcap, min_eq_left hthetaT, ENNReal.coe_toNNReal hnf]
      have hh := (wfFirstBoundaryTime_le_iff (A w) (tau w)).1 hcoe.ge
      have hit : ∃ v : ℝ≥0, v ≤ tau w ∧ (w v = eps ∨ w v = b) := by
        rcases hh with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
        · refine ⟨v, hv, Or.inl ?_⟩
          change (w v-eps)/(b-eps) = 0 at he
          have hz := (div_eq_iff hden.ne').mp he
          linarith only [hz]
        · refine ⟨v, hv, Or.inr ?_⟩
          change (w v-eps)/(b-eps) = 1 at he
          have hz := (div_eq_iff hden.ne').mp he
          linarith only [hz]
      obtain ⟨v, hv, he⟩ := hit
      have heq : v = tau w := le_antisymm hv (hHitLe w v he)
      simpa only [heq] using he
  have hHitBound (eps : ℝ) (heps : 0 < eps) (hepsx : eps < x) :
      q/2 ≤ P.real (wfHitsBy eps T) := by
    obtain ⟨f, hf, hfzero, hfnonneg, hfx, hgap, hgen⟩ := hTests eps heps hepsx
    let tau : E → ℝ≥0 := fun w =>
      (min (wfFirstBoundaryTime
        (⟨fun t : ℝ≥0 => (w t-eps)/(b-eps), by fun_prop⟩ : C(ℝ≥0, ℝ)))
        (T:ℝ≥0∞)).toNNReal
    have hgeo := hExit eps hepsx
    change Measurable tau ∧ (∀ w, tau w ≤ T) ∧
      ∀ w, w 0 = x → (∀ s : ℝ≥0, s ≤ tau w → w s ∈ Icc eps b) ∧
        (tau w < T → w (tau w) = eps ∨ w (tau w) = b) at hgeo
    obtain ⟨htm, htLe, hstate⟩ := hgeo
    have hti : Integrable (fun w : E => (tau w:ℝ)) P := by
      refine Integrable.of_bound
        (((show Continuous (fun t : ℝ≥0 => (t:ℝ)) from continuous_subtype_val).measurable.comp
          htm).aestronglyMeasurable) (T:ℝ) ?_
      exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (tau w).coe_nonneg]
        exact_mod_cast htLe w
    let G : ℝ → ℝ := wfSelectionMutationGenerator sigma theta1 theta2 f
    let F : E → ℝ := fun w => f (w (tau w))
    let J : E → ℝ := fun w => ∫ v in (0:ℝ)..(tau w:ℝ), G (w v.toNNReal)
    have hD := hP.integral_bounded_firstExit_dynkin eps b heps.le hb1.le
      (show x ∈ Ioo eps b from ⟨hepsx, hxb⟩) f hf T
    change Integrable F P ∧ Integrable J P ∧ (∫ w, F w ∂P) = f x+∫ w, J w ∂P at hD
    obtain ⟨hFi, hJi, hDynkin⟩ := hD
    have hfc1 : Continuous (deriv f) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp
        (show ContDiff ℝ (1+1) f from hf)).2.2.continuous
    have hfg := continuous_wfGenerator hf
    have hGc : Continuous G := by
      change Continuous (fun z => wfGenerator f z+
        (sigma*z*(1-z)+(theta1*(1-z)-theta2*z)/2)*deriv f z)
      fun_prop
    have hJle : ∀ᵐ w ∂P, J w ≤ -c*(tau w:ℝ) := by
      filter_upwards [hP.start] with w hw
      change w 0 = x at hw
      have htime : Continuous (fun v : ℝ => G (w v.toNNReal)) :=
        hGc.comp (w.continuous.comp continuous_real_toNNReal)
      have hh := intervalIntegral.integral_mono_on (tau w).coe_nonneg
        (htime.intervalIntegrable (0:ℝ) (tau w:ℝ))
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -c) volume 0 (tau w:ℝ))
        (fun v hv => hgen _ ((hstate w hw).1 v.toNNReal (by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hv.2)))
      simpa only [J, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg,
        neg_mul, mul_comm] using hh
    have hF0 : ∀ᵐ w ∂P, 0 ≤ F w := by
      filter_upwards [hP.start] with w hw
      change w 0 = x at hw
      exact hfnonneg _ ((hstate w hw).1 _ le_rfl)
    have hEf0 : 0 ≤ ∫ w, F w ∂P := integral_nonneg_of_ae hF0
    have hEt0 : 0 ≤ ∫ w : E, (tau w:ℝ) ∂P := integral_nonneg fun w => (tau w).coe_nonneg
    have hEJ := integral_mono_ae hJi (hti.const_mul (-c)) hJle
    rw [integral_const_mul] at hEJ
    have hEf : (∫ w, F w ∂P) ≤ f x := by nlinarith only [hEJ, hDynkin, mul_nonneg hc0.le hEt0]
    have hEt : (∫ w : E, (tau w:ℝ) ∂P) ≤ f x/c := by
      apply (le_div_iff₀ hc0).mpr
      nlinarith only [hEJ, hDynkin, hEf0]
    have hfx0 : 0 ≤ f x := hfnonneg x ⟨hepsx.le, hxb.le⟩
    have hfb0 : 0 < f b := by linarith only [hgap, hfx0, hd0]
    have hRatio : f x/f b ≤ K/(K+d) := by
      apply (div_le_div_iff₀ hfb0 (add_pos hK0 hd0)).mpr
      calc
        f x*(K+d) = K*f x+d*f x := by
          rw [mul_add, mul_comm (f x) K, mul_comm (f x) d]
        _ ≤ K*f x+d*K := add_le_add le_rfl (mul_le_mul_of_nonneg_left hfx hd0.le)
        _ = K*(f x+d) := by rw [mul_add, mul_comm K d]
        _ ≤ K*f b := mul_le_mul_of_nonneg_left (by linarith only [hgap]) hK0.le
    let H : Set E := wfHitsBy eps T
    have hHm : MeasurableSet H := (isClosed_wfHitsBy eps T).measurableSet
    have hHi : Integrable (H.indicator (fun _ : E => (1:ℝ))) P :=
      (integrable_const 1).indicator hHm
    have hpoint : ∀ᵐ w ∂P,
        1 ≤ H.indicator (fun _ : E => (1:ℝ)) w+F w/f b+(tau w:ℝ)/(T:ℝ) := by
      filter_upwards [hP.start] with w hw
      change w 0 = x at hw
      have hFn : 0 ≤ F w/f b := div_nonneg (hfnonneg _ ((hstate w hw).1 _ le_rfl)) hfb0.le
      have htn : 0 ≤ (tau w:ℝ)/(T:ℝ) := div_nonneg (tau w).coe_nonneg hT0.le
      by_cases hhit : w ∈ H
      · simp only [Set.indicator_of_mem hhit]
        linarith only [hFn, htn]
      · simp only [Set.indicator_of_notMem hhit, zero_add]
        by_cases ht : tau w < T
        · have he := (hstate w hw).2 ht
          have he' : w (tau w) = b := by
            rcases he with he | he
            · exact (hhit ⟨tau w, htLe w, he⟩).elim
            · exact he
          have heF : F w/f b = 1 := by simp only [F, he', div_self hfb0.ne']
          rw [heF]
          linarith only [htn]
        · have he : tau w = T := le_antisymm (htLe w) (le_of_not_gt ht)
          rw [he, div_self hT0.ne']
          linarith only [hFn]
    have hI := integral_mono_ae (integrable_const (1:ℝ))
      ((hHi.add (hFi.div_const (f b))).add (hti.div_const (T:ℝ))) hpoint
    simp only [Pi.add_apply] at hI
    rw [integral_add (f := fun w : E => H.indicator (fun _ : E => (1:ℝ)) w+F w/f b)
      (g := fun w : E => (tau w:ℝ)/(T:ℝ))
        (hHi.add (hFi.div_const (f b))) (hti.div_const (T:ℝ)),
      integral_add (f := H.indicator (fun _ : E => (1:ℝ)))
        (g := fun w : E => F w/f b) hHi (hFi.div_const (f b)),
      integral_indicator_const (μ := P) (1:ℝ) hHm,
      integral_div (f b) _, integral_div (T:ℝ) _] at hI
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hI
    have hEF : (∫ w, F w ∂P)/f b ≤ K/(K+d) :=
      (div_le_div_of_nonneg_right hEf hfb0.le).trans hRatio
    have hET : (∫ w : E, (tau w:ℝ) ∂P)/(T:ℝ) ≤ K/(c*(T:ℝ)) := by
      have hh := div_le_div_of_nonneg_right
        (hEt.trans (div_le_div_of_nonneg_right hfx hc0.le)) hT0.le
      convert hh using 1; field_simp
    change q/2 ≤ P.real H
    have hqid : q = 1-K/(K+d) := rfl
    linarith only [hI, hEF, hET, hsmall, hqid]
  let eps : ℕ → ℝ := fun n => (x/2)*(1/((n:ℝ)+1))
  have heps0 (n : ℕ) : 0 < eps n := by dsimp only [eps]; positivity
  have hepsx (n : ℕ) : eps n < x := by
    have hh : 1/((n:ℝ)+1) ≤ 1 :=
      (div_le_one (show 0 < (n:ℝ)+1 by positivity)).mpr
        (by linarith only [show (0:ℝ) ≤ n from Nat.cast_nonneg n])
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ x/2 from div_nonneg hx0.le (by norm_num))
    dsimp only [eps]
    nlinarith only [hh', hx0]
  have hepslim : Tendsto eps atTop (𝓝 0) := by
    simpa only [eps, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x/2)
  let H : ℕ → E → ℝ := fun n => (wfHitsBy (eps n) T).indicator (fun _ : E => (1:ℝ))
  let H0 : E → ℝ := (wfHitsBy 0 T).indicator (fun _ : E => (1:ℝ))
  have hHi (n : ℕ) : Integrable (H n) P :=
    (integrable_const 1).indicator (isClosed_wfHitsBy (eps n) T).measurableSet
  have hHb (n : ℕ) : ∀ᵐ w ∂P, ‖H n w‖ ≤ 1 := by
    exact Eventually.of_forall fun w => by
      by_cases hh : w ∈ wfHitsBy (eps n) T
      · simp only [H, Set.indicator_of_mem hh, norm_one, le_refl]
      · simp only [H, Set.indicator_of_notMem hh, norm_zero, zero_le_one]
  have hHlim : ∀ᵐ w ∂P, Tendsto (fun n => H n w) atTop (𝓝 (H0 w)) := by
    filter_upwards [hP.start, hP.mem] with w hw hunit
    change w 0 = x at hw
    by_cases hhit : w ∈ wfHitsBy 0 T
    · have hh (n : ℕ) : w ∈ wfHitsBy (eps n) T := by
        obtain ⟨s, hs, he⟩ := hhit
        obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc' (zero_le : (0:ℝ≥0) ≤ s)
          w.continuous.continuousOn (show eps n ∈ Icc (w s) (w 0) from by
            rw [he, hw]
            exact ⟨(heps0 n).le, (hepsx n).le⟩)
        exact ⟨v, hv.2.trans hs, hvw⟩
      have he (n : ℕ) : H n w = 1 := Set.indicator_of_mem (hh n) _
      have hz : H0 w = 1 := Set.indicator_of_mem hhit _
      simp only [he, hz]
      exact tendsto_const_nhds
    · obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
        (show (Icc (0:ℝ≥0) T).Nonempty from ⟨0, zero_le, zero_le⟩) w.continuous.continuousOn
      have hz0 : 0 < w z := lt_of_le_of_ne (hunit z).1 (Ne.symm (by
        intro he
        exact hhit ⟨z, hz.2, he⟩))
      have he : ∀ᶠ n : ℕ in atTop, eps n < w z := (tendsto_order.1 hepslim).2 _ hz0
      have hh : ∀ᶠ n : ℕ in atTop, H n w = 0 := by
        filter_upwards [he] with n hn
        have hno : w ∉ wfHitsBy (eps n) T := by
          rintro ⟨v, hv, hvw⟩
          have hh : w z ≤ w v := hmin ⟨zero_le, hv⟩
          rw [hvw] at hh
          exact (not_le_of_gt hn) hh
        exact Set.indicator_of_notMem hno _
      have hz : H0 w = 0 := Set.indicator_of_notMem hhit _
      rw [hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [hh] with n hn using hn.symm
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : E => (1:ℝ))
    (fun n => (hHi n).aestronglyMeasurable) (integrable_const _) hHb hHlim
  have hmass (n : ℕ) : (∫ w, H n w ∂P) = P.real (wfHitsBy (eps n) T) := by
    simpa only [smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := P) (1:ℝ) (isClosed_wfHitsBy (eps n) T).measurableSet)
  have hmass0 : (∫ w, H0 w ∂P) = P.real (wfHitsBy 0 T) := by
    simpa only [smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := P) (1:ℝ) (isClosed_wfHitsBy 0 T).measurableSet)
  have hmasslim : Tendsto (fun n => P.real (wfHitsBy (eps n) T)) atTop
      (𝓝 (P.real (wfHitsBy 0 T))) := by
    rw [← hmass0]
    exact hlim.congr' (Eventually.of_forall hmass)
  have hbound : q/2 ≤ P.real (wfHitsBy 0 T) :=
    ge_of_tendsto hmasslim (Eventually.of_forall fun n => hHitBound (eps n) (heps0 n) (hepsx n))
  refine ⟨T, ?_⟩
  have hpos : 0 < P.real (wfHitsBy 0 T) := (half_pos hq0).trans_le hbound
  by_contra hh
  have hz : P (wfHitsBy 0 T) = 0 := le_antisymm (le_of_not_gt hh) zero_le
  have hz' : P.real (wfHitsBy 0 T) = 0 := by rw [measureReal_def, hz, ENNReal.toReal_zero]
  linarith

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.upper_boundary_accessible
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (h2lt : theta2 < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T : ℝ≥0, 0 < P (wfHitsBy 1 T) := by
  have href := hP.reflect
  have hx' : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨T, hT⟩ := href.lower_boundary_accessible h2 h2lt h1 hx'
  change 0 < (P.map wfSMReflectPath) (wfHitsBy 0 T) at hT
  rw [Measure.map_apply continuous_wfSMReflectPath.measurable
    (isClosed_wfHitsBy 0 T).measurableSet] at hT
  have he : wfSMReflectPath ⁻¹' wfHitsBy 0 T = wfHitsBy 1 T := by
    ext w
    constructor
    · rintro ⟨t, ht, hw⟩
      refine ⟨t, ht, ?_⟩
      change 1-w t = 0 at hw
      linarith
    · rintro ⟨t, ht, hw⟩
      refine ⟨t, ht, ?_⟩
      change 1-w t = 0
      rw [hw, sub_self]
  rw [he] at hT
  exact ⟨T, hT⟩

end Rhone.Diffusion
