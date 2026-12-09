/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighFiniteScaledArea

/-! # Quantitative logarithmic error of the scaled recombination kernel. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set

theorem maynardSmithHaigh_scaled_kernel_log_error_le
    (p u : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hu : 0 ≤ u) :
    |(∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) (u / Real.log (1 / p))) -
      Real.exp (-u)| ≤ 2 * u / Real.log (1 / p) := by
  let L : ℝ := Real.log (1/p)
  let den : ℝ → ℝ := fun t => p+(1-p)*t
  let base : ℝ → ℝ := fun t => p*(1-t)/den t
  let F : ℝ → ℝ := fun t => Real.rpow (base t) (u/L)
  let G : ℝ → ℝ := fun t => (u/L)*(-Real.log t-Real.log (1-t))
  have hp1 : p < 1 := by linarith [hp.2]
  have hL : 0 < L := Real.log_pos ((one_lt_div hp.1).mpr hp1)
  have hScale : 0 ≤ u/L := div_nonneg hu hL.le
  have hBase (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      0 < base t ∧ base t ≤ 1 := by
    have hd : 0 < den t := add_pos hp.1 (mul_pos (sub_pos.mpr hp1) ht.1)
    refine ⟨div_pos (mul_pos hp.1 (sub_pos.mpr ht.2)) hd,?_⟩
    apply (div_le_one hd).mpr
    dsimp only [den]
    nlinarith [ht.1]
  have hFm : Measurable F := by
    dsimp only [F,base,den]
    simp_rw [Real.rpow_eq_pow]
    fun_prop
  have hFi : IntervalIntegrable F volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    apply (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hb := hBase t ht
    change ‖Real.rpow (base t) (u/L)‖ ≤ 1
    rw [Real.rpow_eq_pow,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hb.1.le _)]
    exact Real.rpow_le_one hb.1.le hb.2 hScale
  have hOrdered (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) (hab : a ≤ b) :
      Real.exp b-Real.exp a ≤ b-a := by
    have hc : 1-Real.exp (a-b) ≤ b-a := by linarith [Real.add_one_le_exp (a-b)]
    have he : Real.exp b-Real.exp a = Real.exp b*(1-Real.exp (a-b)) := by
      rw [mul_sub,mul_one,← Real.exp_add]
      congr 1
      ring_nf
    rw [he]
    calc
      _ ≤ Real.exp b*(b-a) := mul_le_mul_of_nonneg_left hc (Real.exp_pos b).le
      _ ≤ 1*(b-a) := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr hb) (sub_nonneg.mpr hab)
      _ = b-a := one_mul _
  have hExp (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) :
      |Real.exp a-Real.exp b| ≤ |a-b| := by
    by_cases hab : a ≤ b
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
        abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith [hOrdered a b ha hb hab]
    · have hba : b ≤ a := le_of_not_ge hab
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hOrdered b a hb ha hba
  have hPoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      |F t-Real.exp (-u)| ≤ G t := by
    have hb := hBase t ht
    have hd : 0 < den t := add_pos hp.1 (mul_pos (sub_pos.mpr hp1) ht.1)
    have hdt : t ≤ den t := by
      dsimp only [den]
      nlinarith [mul_nonneg hp.1.le (sub_pos.mpr ht.2).le]
    have hd1 : den t ≤ 1 := by dsimp only [den]; nlinarith [ht.2]
    have hlt : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
    have hl1t : Real.log (1-t) ≤ 0 :=
      Real.log_nonpos (sub_pos.mpr ht.2).le (by linarith [ht.1])
    have hld : Real.log (den t) ≤ 0 := Real.log_nonpos hd.le hd1
    have hldlow : Real.log t ≤ Real.log (den t) := Real.log_le_log ht.1 hdt
    have hLogp : Real.log p = -L := by
      dsimp only [L]
      rw [one_div,Real.log_inv,neg_neg]
    have hLog : Real.log (base t) = -L+Real.log (1-t)-Real.log (den t) := by
      dsimp only [base]
      rw [Real.log_div (mul_pos hp.1 (sub_pos.mpr ht.2)).ne' hd.ne',
        Real.log_mul hp.1.ne' (sub_pos.mpr ht.2).ne',hLogp]
    have hExponent : Real.log (base t)*(u/L)-(-u) =
        (u/L)*(Real.log (1-t)-Real.log (den t)) := by
      rw [hLog]
      field_simp [hL.ne']
      ring_nf
    have hLogBound : |Real.log (1-t)-Real.log (den t)| ≤
        -Real.log t-Real.log (1-t) := by
      have hh := abs_sub (Real.log (1-t)) (Real.log (den t))
      rw [abs_of_nonpos hl1t,abs_of_nonpos hld] at hh
      linarith
    change |Real.rpow (base t) (u/L)-Real.exp (-u)| ≤ _
    rw [Real.rpow_eq_pow,Real.rpow_def_of_pos hb.1]
    calc
      _ ≤ |Real.log (base t)*(u/L)-(-u)| :=
        hExp _ _ (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hb.1.le hb.2) hScale)
          (neg_nonpos.mpr hu)
      _ = (u/L)*|Real.log (1-t)-Real.log (den t)| := by
        rw [hExponent,abs_mul,abs_of_nonneg hScale]
      _ ≤ G t := mul_le_mul_of_nonneg_left hLogBound hScale
  have hLogInt : IntervalIntegrable Real.log volume (0 : ℝ) 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hRefInt : IntervalIntegrable (fun t : ℝ => Real.log (1-t)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (hLogInt.comp_sub_left 1).symm
  have hGi : IntervalIntegrable G volume 0 1 := by
    convert (hLogInt.neg.sub hRefInt).const_mul (u/L) using 1
  have hLogValue : (∫ t in (0 : ℝ)..1, Real.log t) = -1 := by simp [integral_log]
  have hRefValue : (∫ t in (0 : ℝ)..1, Real.log (1-t)) = -1 := by
    rw [intervalIntegral.integral_comp_sub_left]
    simpa only [sub_self,sub_zero] using hLogValue
  have hNegInt : IntervalIntegrable (fun t : ℝ => -Real.log t) volume 0 1 := by
    convert hLogInt.neg using 1
  have hGValue : (∫ t in (0 : ℝ)..1, G t) = 2*u/L := by
    dsimp only [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hNegInt hRefInt,
      intervalIntegral.integral_neg,hLogValue,hRefValue]
    ring_nf
  change |(∫ t in (0 : ℝ)..1, F t)-Real.exp (-u)| ≤ 2*u/L
  have hEq : (∫ t in (0 : ℝ)..1, F t)-Real.exp (-u) =
      ∫ t in (0 : ℝ)..1, (F t-Real.exp (-u)) := by
    rw [intervalIntegral.integral_sub hFi intervalIntegrable_const]
    simp
  rw [hEq]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, |F t-Real.exp (-u)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, G t :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (hFi.sub intervalIntegrable_const).abs hGi hPoint
    _ = 2*u/L := hGValue

end Rhone.Diffusion
