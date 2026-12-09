/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.KimuraScaleFactor
public import Rhone.Diffusion.KimuraScaleGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A successful-sweep cost potential -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem kimura_successful_cost_potential_exists
    (a : ℝ) (ha : 1 ≤ a)
    (d : ℝ → ℝ) (hd : ContDiff ℝ 2 d)
    (hfactor : ∀ y : ℝ, y * d y = kimuraFixationFn (a / 2) y) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ v 0 = 0 ∧ v 1 = 0 ∧
      (∀ y : ℝ, deriv (deriv v) y + a * deriv v y = -d y) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ v y ∧
        v y ≤ (1 / 2 : ℝ) * kimuraFixationFn (a / 2) y * (1 - y) ∧
        2 * v y ≤ (4 * (1 + Real.log a) / a) *
          kimuraFixationFn (a / 2) y) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hane : a ≠ 0 := ne_of_gt ha0
  let h := kimuraFixationFn (a / 2)
  let c := 1 - Real.exp (-a)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha0))
  have hcne : c ≠ 0 := ne_of_gt hc
  have hform (y : ℝ) : h y = (1 - Real.exp (-(a * y))) / c := by
    have hs : a / 2 ≠ 0 := div_ne_zero hane (by norm_num)
    dsimp only [h]
    rw [kimuraFixationFn_of_ne hs]
    simp only [kimuraFixation]
    congr 2 <;> congr 1 <;> ring
  have hh : ContDiff ℝ 2 h := (kimuraFixationFn_geometry (a / 2)).1
  have hh0 : h 0 = 0 := kimuraFixationFn_zero _
  have hh1 : h 1 = 1 := kimuraFixationFn_one _
  have hdiff (y : ℝ) : HasDerivAt h (a * Real.exp (-(a * y)) / c) y := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(a * u)))
        (Real.exp (-(a * y)) * (-a)) y := by
      simpa only [Function.comp_def, mul_one] using!
        (Real.hasDerivAt_exp (-(a * y))).comp y (((hasDerivAt_id y).const_mul a).neg)
    have hf : h = fun u => (1 - Real.exp (-(a * u))) / c := funext hform
    rw [hf]
    convert ((hasDerivAt_const y (1 : ℝ)).sub he).div_const c using 1
    ring
  have hprime : deriv h = fun y => a * Real.exp (-(a * y)) / c :=
    funext fun y => (hdiff y).deriv
  have hsecond (y : ℝ) : deriv (deriv h) y = -a * deriv h y := by
    rw [hprime]
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(a * u)))
        (Real.exp (-(a * y)) * (-a)) y := by
      simpa only [Function.comp_def, mul_one] using!
        (Real.hasDerivAt_exp (-(a * y))).comp y (((hasDerivAt_id y).const_mul a).neg)
    rw [((he.const_mul a).div_const c).deriv]
    dsimp only
    ring
  have hd0 : d 0 = deriv h 0 := by
    have he : (fun y : ℝ => y * d y) = h := funext hfactor
    have hx : HasDerivAt (fun y : ℝ => y * d y) (d 0) 0 := by
      simpa only [id_eq, one_mul, zero_mul, add_zero] using!
        (hasDerivAt_id (0 : ℝ)).mul ((hd.differentiable (by norm_num)) 0).hasDerivAt
    rw [he] at hx
    exact hx.deriv.symm
  have hhnn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ h y := by
    rw [hform]
    apply div_nonneg _ hc.le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.1]))
  have hdnn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ d y := by
    by_cases hy0 : y = 0
    · rw [hy0, hd0, hprime]
      positivity
    · have hyp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have he := hfactor y
      have hh' := hhnn y hy
      have heq : d y = h y / y := (eq_div_iff (ne_of_gt hyp)).mpr (by
        simpa only [mul_comm] using he)
      rw [heq]
      exact div_nonneg hh' hyp.le
  have hprimitive (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 2 (fun y => ∫ u in (0 : ℝ)..y, g u) := by
    apply (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mpr
    refine ⟨fun y => (hg.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.differentiableAt,
      ?_, ?_⟩
    · norm_num
    · have he : deriv (fun y => ∫ u in (0 : ℝ)..y, g u) = g :=
        funext fun y => hg.continuous.deriv_integral g 0 y
      rwa [he]
  have hdirichlet (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
      (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1)
      (hwL : ∀ y ∈ Icc (0 : ℝ) 1,
        deriv (deriv w) y + a * deriv w y ≤ 0) :
      ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ w y := by
    let E : ℝ → ℝ := fun y => Real.exp (a * y) * deriv w y
    have hEc : Continuous E :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hw.continuous_deriv (by norm_num))
    have hEd (y : ℝ) : HasDerivAt E
        (Real.exp (a * y) * (deriv (deriv w) y + a * deriv w y)) y := by
      have he : HasDerivAt E
          (Real.exp (a * y) * a * deriv w y + Real.exp (a * y) * deriv (deriv w) y) y := by
        simpa only [E, Function.comp_def, mul_one] using!
          (((Real.hasDerivAt_exp (a * y)).comp y
            ((hasDerivAt_id y).const_mul a)).mul (hw.differentiable_deriv_two y).hasDerivAt)
      convert he using 1
      ring
    have hEm : AntitoneOn E (Icc (0 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hEc.continuousOn
        (fun y _ => (hEd y).differentiableAt.differentiableWithinAt)
      intro y hy
      rw [(hEd y).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      exact hwL y (interior_subset hy)
    intro y hy
    by_contra hn
    have hwy : w y < 0 := lt_of_not_ge hn
    have hy0 : 0 < y := by
      by_contra he
      have hz : y = 0 := by linarith [hy.1]
      rw [hz] at hwy
      linarith
    have hy1 : y < 1 := by
      by_contra he
      have hz : y = 1 := by linarith [hy.2]
      rw [hz] at hwy
      linarith
    obtain ⟨u, hu, heu⟩ := exists_deriv_eq_slope w hy0 hw.continuous.continuousOn
      (hw.differentiable (by norm_num)).differentiableOn
    obtain ⟨v, hv, hev⟩ := exists_deriv_eq_slope w hy1 hw.continuous.continuousOn
      (hw.differentiable (by norm_num)).differentiableOn
    have hdu : deriv w u < 0 := by
      rw [heu]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith [hu.1])
    have hdv : 0 < deriv w v := by
      rw [hev]
      exact div_pos (by linarith) (by linarith [hy1])
    have he := hEm (show u ∈ Icc (0 : ℝ) 1 from ⟨hu.1.le, (hu.2.trans hy1).le⟩)
      (show v ∈ Icc (0 : ℝ) 1 from ⟨(hy0.trans hv.1).le, hv.2.le⟩)
      (hu.2.trans hv.1).le
    have heu' : E u < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hdu
    have hev' : 0 < E v := mul_pos (Real.exp_pos _) hdv
    linarith
  let F0 : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, d u
  let F1 : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, Real.exp (a * u) * d u
  have hgc : ContDiff ℝ 1 (fun u : ℝ => Real.exp (a * u) * d u) := by
    have he : ContDiff ℝ 1 (fun u : ℝ => Real.exp (a * u)) := by fun_prop
    simpa only using! he.mul (hd.of_le (by norm_num))
  have hF0 : ContDiff ℝ 2 F0 := hprimitive d (hd.of_le (by norm_num))
  have hF1 : ContDiff ℝ 2 F1 := hprimitive _ hgc
  have hF0d (y : ℝ) : HasDerivAt F0 (d y) y :=
    (hd.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hF1d (y : ℝ) : HasDerivAt F1 (Real.exp (a * y) * d y) y :=
    (hgc.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hExpNeg (y : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(a * u)))
      (Real.exp (-(a * y)) * (-a)) y := by
    simpa only [Function.comp_def, mul_one] using!
      (Real.hasDerivAt_exp (-(a * y))).comp y (((hasDerivAt_id y).const_mul a).neg)
  have hcancel (y : ℝ) : Real.exp (-(a * y)) * Real.exp (a * y) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let J : ℝ → ℝ := fun y => (F0 y - Real.exp (-(a * y)) * F1 y) / a
  have hJ : ContDiff ℝ 2 J := by dsimp only [J]; fun_prop
  have hJd (y : ℝ) : HasDerivAt J (Real.exp (-(a * y)) * F1 y) y := by
    have he : HasDerivAt J
        ((d y - (Real.exp (-(a * y)) * (-a) * F1 y +
          Real.exp (-(a * y)) * (Real.exp (a * y) * d y))) / a) y := by
      simpa only [J] using!
        ((hF0d y).sub ((hExpNeg y).mul (hF1d y))).div_const a
    convert he using 1
    have hec : Real.exp (-(a * y)) * (Real.exp (a * y) * d y) = d y := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hec]
    field_simp
    ring
  have hJprime : deriv J = fun y => Real.exp (-(a * y)) * F1 y :=
    funext fun y => (hJd y).deriv
  have hJsecond (y : ℝ) : deriv (deriv J) y = d y - a * deriv J y := by
    rw [hJprime]
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(a * u)) * F1 u)
        (Real.exp (-(a * y)) * (-a) * F1 y +
          Real.exp (-(a * y)) * (Real.exp (a * y) * d y)) y := by
      simpa only using! (hExpNeg y).mul (hF1d y)
    rw [he.deriv]
    have hec : Real.exp (-(a * y)) * (Real.exp (a * y) * d y) = d y := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hec]
    dsimp only
    ring
  have hJ0 : J 0 = 0 := by simp [J, F0, F1]
  have hF1nn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ F1 y := by
    apply intervalIntegral.integral_nonneg hy.1
    intro u hu
    exact mul_nonneg (Real.exp_pos _).le (hdnn u ⟨hu.1, hu.2.trans hy.2⟩)
  have hJnn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ J y := by
    have hm : MonotoneOn J (Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hJ.continuous.continuousOn
        (hJ.differentiable (by norm_num)).differentiableOn
      intro u hu
      rw [hJprime]
      exact mul_nonneg (Real.exp_pos _).le (hF1nn u (interior_subset hu))
    have he := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hy hy.1
    rwa [hJ0] at he
  let A := J 1
  let v : ℝ → ℝ := fun y => A * h y - J y
  have hv : ContDiff ℝ 2 v := by dsimp only [v]; fun_prop
  have hv0 : v 0 = 0 := by simp only [v, hh0, hJ0, mul_zero, sub_self]
  have hv1 : v 1 = 0 := by simp only [v, hh1, A, mul_one, sub_self]
  have hvprime : deriv v = fun y => A * deriv h y - deriv J y := by
    funext y
    have he : HasDerivAt v (A * deriv h y - deriv J y) y := by
      simpa only [v] using! (((hh.differentiable (by norm_num)) y).hasDerivAt.const_mul A).sub
        (((hJ.differentiable (by norm_num)) y).hasDerivAt)
    exact he.deriv
  have hvsecond (y : ℝ) : deriv (deriv v) y =
      A * deriv (deriv h) y - deriv (deriv J) y := by
    rw [hvprime]
    have he : HasDerivAt (fun y => A * deriv h y - deriv J y)
        (A * deriv (deriv h) y - deriv (deriv J) y) y := by
      simpa only using! ((hh.differentiable_deriv_two y).hasDerivAt.const_mul A).sub
        (hJ.differentiable_deriv_two y).hasDerivAt
    exact he.deriv
  have hvode (y : ℝ) : deriv (deriv v) y + a * deriv v y = -d y := by
    rw [hvsecond, hvprime, hsecond, hJsecond]
    ring
  have hvnn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ v y :=
    hdirichlet v hv hv0.ge hv1.ge
      (fun u hu => by rw [hvode]; exact neg_nonpos.mpr (hdnn u hu)) y hy
  let q : ℝ → ℝ := fun y => (1 / 2 : ℝ) * h y * (1 - y)
  have hq : ContDiff ℝ 2 q := by dsimp only [q]; fun_prop
  have hqprime : deriv q = fun y => (1 / 2 : ℝ) * deriv h y * (1 - y) - (1 / 2 : ℝ) * h y := by
    funext y
    have he : HasDerivAt q
        (((1 / 2 : ℝ) * deriv h y) * (1 - y) + ((1 / 2 : ℝ) * h y) * (-1)) y := by
      simpa only [q, zero_sub] using!
        ((((hh.differentiable (by norm_num)) y).hasDerivAt.const_mul (1 / 2 : ℝ)).mul
          ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)))
    rw [he.deriv]
    ring
  have hqsecond (y : ℝ) : deriv (deriv q) y =
      (1 / 2 : ℝ) * deriv (deriv h) y * (1 - y) - deriv h y := by
    rw [hqprime]
    have he : HasDerivAt
        (fun y => (1 / 2 : ℝ) * deriv h y * (1 - y) - (1 / 2 : ℝ) * h y)
        (((1 / 2 : ℝ) * deriv (deriv h) y) * (1 - y) +
          ((1 / 2 : ℝ) * deriv h y) * (-1) - (1 / 2 : ℝ) * deriv h y) y := by
      simpa only [zero_sub] using!
        ((((hh.differentiable_deriv_two y).hasDerivAt.const_mul (1 / 2 : ℝ)).mul
          ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))).sub
            (((hh.differentiable (by norm_num)) y).hasDerivAt.const_mul (1 / 2 : ℝ)))
    rw [he.deriv]
    ring
  have hqode (y : ℝ) : deriv (deriv q) y + a * deriv q y =
      -deriv h y - (a / 2) * h y := by
    rw [hqsecond, hqprime, hsecond]
    ring
  have hcomp (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      d y ≤ deriv h y + (a / 2) * h y := by
    by_cases hy0 : y = 0
    · rw [hy0, hh0, hd0, mul_zero, add_zero]
    · have hyp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have he := kimuraFixationFn_selection_comparison (a / 2) y hy
      have hf := hfactor y
      change 0 ≤ (a / 2) * y * h y + y * deriv h y - h y at he
      have hm : y * d y ≤ y * (deriv h y + (a / 2) * h y) := by
        nlinarith only [he, hf]
      exact le_of_mul_le_mul_left hm hyp
  have hvupper (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : v y ≤ q y := by
    have hwprime : deriv (fun y => q y - v y) = fun y => deriv q y - deriv v y := by
      funext u
      have he : HasDerivAt (fun y => q y - v y) (deriv q u - deriv v u) u := by
        simpa only using! (((hq.differentiable (by norm_num)) u).hasDerivAt.sub
          ((hv.differentiable (by norm_num)) u).hasDerivAt)
      exact he.deriv
    have hwL (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        deriv (deriv (fun y => q y - v y)) u +
          a * deriv (fun y => q y - v y) u ≤ 0 := by
      rw [hwprime]
      have he : HasDerivAt (fun y => deriv q y - deriv v y)
          (deriv (deriv q) u - deriv (deriv v) u) u := by
        simpa only using! (hq.differentiable_deriv_two u).hasDerivAt.sub
          (hv.differentiable_deriv_two u).hasDerivAt
      rw [he.deriv]
      have hqu := hqode u
      have hvu := hvode u
      have hc := hcomp u hu
      nlinarith
    have he := hdirichlet (fun y => q y - v y) (hq.sub hv)
      (by simp [q, hh0, hv0]) (by simp [q, hv1]) hwL y hy
    linarith
  have hcost :
      (∫ u in (0 : ℝ)..1, d u) ≤ 2 * (1 + Real.log a) := by
    have hd : Continuous d := hd.continuous
    have hf := hfactor
    have hap : 0 < a := by linarith
    have hane : a ≠ 0 := hap.ne'
    have hexpa : (2 : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hexpneg : Real.exp (-a) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply (div_le_iff₀ (Real.exp_pos a)).mpr
      linarith
    let D := 1 - Real.exp (-a)
    have hD : (1 / 2 : ℝ) ≤ D := by dsimp [D]; linarith
    have hDp : 0 < D := by linarith
    have hquot (u : ℝ) (hu : 0 < u) :
        d u = (1 - Real.exp (-(a * u))) / (D * u) := by
      have hf' := hf u
      rw [kimuraFixationFn_of_ne (show a / 2 ≠ 0 by positivity)] at hf'
      unfold kimuraFixation at hf'
      have htwo : 2 * (a / 2) = a := by ring
      rw [htwo] at hf'
      apply (eq_div_iff (mul_pos hDp hu).ne').mpr
      have hh := (eq_div_iff hDp.ne').mp hf'
      dsimp [D] at *
      nlinarith only [hh]
    have hlow (u : ℝ) (hu : 0 < u) : d u ≤ 2 * a := by
      rw [hquot u hu]
      apply (div_le_iff₀ (mul_pos hDp hu)).mpr
      have hn : 1 - Real.exp (-(a * u)) ≤ a * u := by
        linarith [Real.add_one_le_exp (-(a * u))]
      have hm := mul_nonneg (mul_nonneg hap.le hu.le) (show 0 ≤ 2 * D - 1 by linarith)
      nlinarith only [hn, hm]
    have hhigh (u : ℝ) (hu : 0 < u) : d u ≤ 2 / u := by
      rw [hquot u hu]
      apply (div_le_iff₀ (mul_pos hDp hu)).mpr
      have he : (2 / u) * (D * u) = 2 * D := by field_simp
      rw [he]
      linarith [Real.exp_pos (-(a * u))]
    have hcutpos : 0 < 1 / a := by positivity
    have hcutle : 1 / a ≤ (1 : ℝ) := (div_le_one hap).mpr ha
    have hdi0 : IntervalIntegrable d volume 0 (1 / a) := hd.intervalIntegrable _ _
    have hdi1 : IntervalIntegrable d volume (1 / a) 1 := hd.intervalIntegrable _ _
    have hbound0 : (∫ u in (0 : ℝ)..(1 / a), d u) ≤ 2 := by
      have hh := intervalIntegral.integral_mono_on_of_le_Ioo hcutpos.le hdi0
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 2 * a) volume 0 (1 / a))
        (fun u hu => hlow u hu.1)
      have he : (∫ _u in (0 : ℝ)..(1 / a), 2 * a) = 2 := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp
      exact hh.trans_eq he
    have hcont : ContinuousOn (fun u : ℝ => 2 / u) (Icc (1 / a) 1) :=
      continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (hcutpos.trans_le hu.1))
    have hbound1 : (∫ u in (1 / a)..(1 : ℝ), d u) ≤ 2 * Real.log a := by
      have hh := intervalIntegral.integral_mono_on hcutle hdi1
        (hcont.intervalIntegrable_of_Icc hcutle) (fun u hu => hhigh u (hcutpos.trans_le hu.1))
      have he : (∫ u in (1 / a)..(1 : ℝ), 2 / u) = 2 * Real.log a := by
        simp only [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by positivity) (by norm_num)]
        simp
      exact hh.trans_eq he
    rw [← intervalIntegral.integral_add_adjacent_intervals hdi0 hdi1]
    linarith
  have hAbound : A ≤ 2 * (1 + Real.log a) / a := by
    calc
      A ≤ F0 1 / a := by
        dsimp only [A, J]
        apply div_le_div_of_nonneg_right _ ha0.le
        exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le
          (hF1nn 1 ⟨zero_le_one, le_rfl⟩))
      _ ≤ 2 * (1 + Real.log a) / a := div_le_div_of_nonneg_right hcost ha0.le
  have hvquant (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      2 * v y ≤ (4 * (1 + Real.log a) / a) * h y := by
    have he : v y ≤ A * h y := sub_le_self _ (hJnn y hy)
    calc
      2 * v y ≤ 2 * (A * h y) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ ≤ 2 * ((2 * (1 + Real.log a) / a) * h y) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hAbound (hhnn y hy)) (by norm_num)
      _ = (4 * (1 + Real.log a) / a) * h y := by ring
  exact ⟨v, hv, hv0, hv1, hvode, fun y hy => ⟨hvnn y hy, hvupper y hy, hvquant y hy⟩⟩

end Rhone.Diffusion
