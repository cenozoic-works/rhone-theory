/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Rhone.Statistics.VariableSizeSfsReduction

/-! # A four-sample genic Poisson random field spectrum contrast -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped Interval NNReal

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
noncomputable def genicPrfBin (a : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) *
    (if a = 0 then 1 - x else (1 - Real.exp (-a * (1 - x))) / (1 - Real.exp (-a)))

private theorem integral_end_exp (a : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, Real.exp (-a * (1 - x))) = (1 - Real.exp (-a)) / a := by
  have h :
      (fun x : ℝ => Real.exp (-a * (1 - x))) = fun x => Real.exp (a * x + -a) := by
    funext x
    congr 1
    ring
  rw [h, intervalIntegral.integral_comp_mul_add Real.exp ha.ne',
    integral_exp]
  simp [div_eq_mul_inv, mul_comm]

private theorem genicPrfBoundaryBound (a : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, (4 * x ^ 2 - 6 * x * (1 - x)) *
      Real.exp (-a * (1 - x))) ≤ 4 / a := by
  have hleft : IntervalIntegrable (fun x : ℝ => (4 * x ^ 2 - 6 * x * (1 - x)) *
      Real.exp (-a * (1 - x))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hright : IntervalIntegrable (fun x : ℝ => 4 * Real.exp (-a * (1 - x)))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, 4 * Real.exp (-a * (1 - x)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hleft hright
      intro x hx
      have h0 : 0 ≤ x := hx.1
      have h1 : x ≤ 1 := hx.2
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ h0 h1
      have hprod : 0 ≤ x * (1 - x) := mul_nonneg h0 (sub_nonneg.mpr h1)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    _ = 4 * ((1 - Real.exp (-a)) / a) := by
      rw [intervalIntegral.integral_const_mul, integral_end_exp a ha]
    _ ≤ 4 / a := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right ha).mpr (by linarith [Real.exp_pos (-a)])

/-- Source: sawyer_hartl1992, eq. (11). -/
theorem genicPrf_four_contrast_lower (a : ℝ) (ha : 0 < a) :
    (1 : ℝ) / 3 - 4 / a ≤
      (1 - Real.exp (-a)) * (genicPrfBin a 4 3 - genicPrfBin a 4 2) := by
  have hd : 1 - Real.exp (-a) ≠ 0 := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
    linarith
  let f : ℝ → ℝ := fun x => 4 * x ^ 2 - 6 * x * (1 - x)
  let e : ℝ → ℝ := fun x => Real.exp (-a * (1 - x))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : Continuous e := by dsimp [e]; fun_prop
  have hpoly : (∫ x in (0 : ℝ)..1, f x) = 1 / 3 := by
    have h : f = fun x => 10 * x ^ 2 - 6 * x := by
      funext x
      dsimp [f]
      ring
    have h₁ : IntervalIntegrable (fun x : ℝ => 10 * x ^ 2) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    have h₂ : IntervalIntegrable (fun x : ℝ => 6 * x) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [h, intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  have hbin3 : (1 - Real.exp (-a)) * genicPrfBin a 4 3 =
      ∫ x in (0 : ℝ)..1, (4 * x ^ 2) * (1 - e x) := by
    unfold genicPrfBin
    norm_num [ha.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [e]
    field_simp
  have hbin2 : (1 - Real.exp (-a)) * genicPrfBin a 4 2 =
      ∫ x in (0 : ℝ)..1, (6 * x * (1 - x)) * (1 - e x) := by
    unfold genicPrfBin
    norm_num [ha.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [e]
    field_simp
  have hdecomp :
      (fun x => (4 * x ^ 2) * (1 - e x) - (6 * x * (1 - x)) * (1 - e x)) =
        fun x => f x - f x * e x := by
    funext x
    dsimp [f]
    ring
  have hfi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have hfei : IntervalIntegrable (fun x => f x * e x) volume 0 1 :=
    (hf.mul he).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x : ℝ => (4 * x ^ 2) * (1 - e x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [e]
    fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => (6 * x * (1 - x)) * (1 - e x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [e]
    fun_prop
  rw [mul_sub, hbin3, hbin2, ← intervalIntegral.integral_sub hi3 hi2,
    hdecomp, intervalIntegral.integral_sub hfi hfei, hpoly]
  exact sub_le_sub_left (genicPrfBoundaryBound a ha) _

/-- Source: sawyer_hartl1992, eq. (11). -/
theorem genicPrf_four_bin_two_lt_three {a : ℝ} (ha : 12 < a) :
    genicPrfBin a 4 2 < genicPrfBin a 4 3 := by
  have ha0 : 0 < a := by linarith
  have hfour : 4 / a < 1 / 3 := (div_lt_iff₀ ha0).2 (by linarith)
  have h := genicPrf_four_contrast_lower a ha0
  have hd : 0 ≤ 1 - Real.exp (-a) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha0.le))
  have hpos : 0 < (1 - Real.exp (-a)) * (genicPrfBin a 4 3 - genicPrfBin a 4 2) :=
    (sub_pos.mpr hfour).trans_le h
  by_contra! hc
  exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hc))

/-- Source: wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_four_bin_contrast {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 ν θ) -
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 ν θ) =
      (θ : ℝ) / 2 * ∫ t in Set.Ioi 0, lineageLaw 4 (cumIntensity ν t) 3 := by
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hint (i := 2) (by decide) (by decide),
    variableSizeMarkedLaw_sfs_mean_clockLaplace hν hint (i := 3) (by decide) (by decide),
    (integral_lineageLaw_cumIntensity hν hint 4 (k := 3) (by decide)).2]
  let τ : ℕ → ℝ := fun k => ∑ j ∈ Icc k 4, lineageCoeff 4 k j * clockLaplace ν (coalRate j)
  change (θ : ℝ) / 2 *
      (∑ k ∈ Icc (2 : ℕ) 4, (k : ℝ) * ((subtendProb 4 k 2 : ℚ) : ℝ) * τ k) -
      (θ : ℝ) / 2 *
        (∑ k ∈ Icc (2 : ℕ) 4, (k : ℝ) * ((subtendProb 4 k 3 : ℚ) : ℝ) * τ k) =
      (θ : ℝ) / 2 * τ 3
  have hset : Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  have hsum (i : ℕ) :
      (∑ k ∈ Icc (2 : ℕ) 4, (k : ℝ) * ((subtendProb 4 k i : ℚ) : ℝ) * τ k) =
        2 * ((subtendProb 4 2 i : ℚ) : ℝ) * τ 2 +
          (3 * ((subtendProb 4 3 i : ℚ) : ℝ) * τ 3 +
            4 * ((subtendProb 4 4 i : ℚ) : ℝ) * τ 4) := by
    rw [hset, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  rw [hsum, hsum]
  norm_num [subtendProb, Nat.choose]
  ring

/-- Source: wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_four_bin_three_le_two {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 ν θ) ≤
      (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 ν θ) := by
  apply sub_nonneg.mp
  rw [variableSizeMarkedLaw_four_bin_contrast hν hint θ]
  apply mul_nonneg (by positivity)
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    lineageLaw_cumIntensity_nonneg hν (by decide) (by decide) (le_of_lt ht)

/-- Source: sawyer_hartl1992, eq. (11); wakeley2009, sec. 3.2.
-/
theorem genicPrf_four_separates_variableSizeMarkedLaw {a : ℝ} (ha : 12 < a)
    {θs : ℝ} (hθs : 0 < θs) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    ¬ ((∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 ν θ) =
        θs * genicPrfBin a 4 2 ∧
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 ν θ) =
        θs * genicPrfBin a 4 3) := by
  rintro ⟨h2, h3⟩
  have hneutral := variableSizeMarkedLaw_four_bin_three_le_two hν hint θ
  rw [h2, h3] at hneutral
  exact (not_lt_of_ge hneutral) (mul_lt_mul_of_pos_left (genicPrf_four_bin_two_lt_three ha) hθs)

end Rhone.Statistics.Identifiability
