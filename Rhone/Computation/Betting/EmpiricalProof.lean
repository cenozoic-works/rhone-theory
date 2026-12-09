/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.ProductProof
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Finite empirical-variance identities and the quarter-unit log inequality -/

@[expose] public section
open Finset
namespace Rhone.Computation.Betting

noncomputable def empiricalMean (samples : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, samples i) / n

noncomputable def empiricalSS (samples : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (samples i - empiricalMean samples n) ^ 2

theorem log_lower_quarter {x : ℝ} (hx : |x| ≤ 1 / 4) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have hab : |(-x)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hab 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
  norm_num at h
  have hd : 0 < 1 - |x| := by linarith
  have hr : |x| ^ 3 / (1 - |x|) ≤ 1 / 2 * x ^ 2 := by
    apply (div_le_iff₀ hd).mpr
    have hs : |x| ^ 2 = x ^ 2 := sq_abs x
    have hp := mul_le_mul_of_nonneg_left hx (sq_nonneg |x|)
    nlinarith [abs_nonneg x]
  have hl := (abs_le.mp h).1
  linarith

theorem empiricalMean_mul (samples : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) * empiricalMean samples n = ∑ i ∈ range n, samples i := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    unfold empiricalMean
    field_simp

theorem centered_sum (samples : ℕ → ℝ) (n : ℕ) (mean : ℝ) :
    (∑ i ∈ range n, (samples i - mean)) =
      (n : ℝ) * (empiricalMean samples n - mean) := by
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [mul_sub, empiricalMean_mul]

theorem empirical_residual_sum (samples : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (samples i - empiricalMean samples n)) = 0 := by
  rw [centered_sum, sub_self, mul_zero]

theorem empirical_variance_decomposition (samples : ℕ → ℝ) (n : ℕ) (mean : ℝ) :
    (∑ i ∈ range n, (samples i - mean) ^ 2) =
      empiricalSS samples n + (n : ℝ) * (empiricalMean samples n - mean) ^ 2 := by
  have hid : (∑ i ∈ range n, (samples i - mean) ^ 2) =
      (∑ i ∈ range n, (samples i - empiricalMean samples n) ^ 2) +
      2 * (empiricalMean samples n - mean) *
        (∑ i ∈ range n, (samples i - empiricalMean samples n)) +
      (∑ _i ∈ range n, (empiricalMean samples n - mean) ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hid, empirical_residual_sum]
  simp only [mul_zero, add_zero, sum_const, card_range, nsmul_eq_mul]
  rfl

theorem empiricalSS_nonneg (samples : ℕ → ℝ) (n : ℕ) :
    0 ≤ empiricalSS samples n := by
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem empiricalMean_unit (samples : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hx : ∀ i < n, 0 ≤ samples i ∧ samples i ≤ 1) :
    0 ≤ empiricalMean samples n ∧ empiricalMean samples n ≤ 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : 0 ≤ ∑ i ∈ range n, samples i :=
    sum_nonneg fun i hi => (hx i (mem_range.mp hi)).1
  have hhi : (∑ i ∈ range n, samples i) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i hi => (hx i (mem_range.mp hi)).2
      _ = _ := by simp
  exact ⟨div_nonneg hlo hnr.le, (div_le_one hnr).mpr hhi⟩

theorem empiricalSS_le_quarter (samples : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hx : ∀ i < n, 0 ≤ samples i ∧ samples i ≤ 1) :
    empiricalSS samples n ≤ (n : ℝ) / 4 := by
  have hm := empiricalMean_unit samples hn hx
  have hs : (∑ i ∈ range n, samples i ^ 2) ≤ ∑ i ∈ range n, samples i := by
    apply sum_le_sum
    intro i hi
    have hxi := hx i (mem_range.mp hi)
    nlinarith
  have hv := empirical_variance_decomposition samples n 0
  simp only [sub_zero] at hv
  rw [← empiricalMean_mul samples n] at hs
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hnr (sq_nonneg (empiricalMean samples n - 1/2))]

theorem unit_difference_abs {mean observation : ℝ}
    (hm : 0 ≤ mean ∧ mean ≤ 1) (hx : 0 ≤ observation ∧ observation ≤ 1) :
    |observation - mean| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

theorem factor_pos_quarter {stake mean observation : ℝ}
    (hs : |stake| ≤ 1 / 4) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : 0 ≤ observation ∧ observation ≤ 1) :
    0 < factor stake mean observation := by
  have hp : |stake * (observation - mean)| ≤ 1 / 4 := by
    calc
      _ = |stake| * |observation - mean| := abs_mul _ _
      _ ≤ (1 / 4) * 1 :=
        mul_le_mul hs (unit_difference_abs hm hx) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hlo := (abs_le.mp hp).1
  unfold factor
  linarith

theorem log_factor_lower_quarter {stake mean observation : ℝ}
    (hs : |stake| ≤ 1 / 4) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : 0 ≤ observation ∧ observation ≤ 1) :
    stake * (observation - mean) - stake ^ 2 * (observation - mean) ^ 2 ≤
      Real.log (factor stake mean observation) := by
  have hp : |stake * (observation - mean)| ≤ 1 / 4 := by
    calc
      _ = |stake| * |observation - mean| := abs_mul _ _
      _ ≤ (1 / 4) * 1 :=
        mul_le_mul hs (unit_difference_abs hm hx) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  simpa only [factor, mul_pow] using log_lower_quarter hp

theorem wealth_pos_quarter {Ω : Type*} (observations : ℕ → Ω → ℝ)
    {stake mean : ℝ} (hs : |stake| ≤ 1 / 4) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (n : ℕ) (ω : Ω) (hx : ∀ i < n, 0 ≤ observations i ω ∧ observations i ω ≤ 1) :
    0 < wealth observations stake mean n ω := by
  exact prod_pos fun i hi => factor_pos_quarter hs hm (hx i (mem_range.mp hi))

theorem log_wealth_empirical_lower {Ω : Type*} (observations : ℕ → Ω → ℝ)
    {stake mean : ℝ} (hs : |stake| ≤ 1 / 4) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (n : ℕ) (ω : Ω) (hx : ∀ i < n, 0 ≤ observations i ω ∧ observations i ω ≤ 1) :
    stake * n * (empiricalMean (fun i => observations i ω) n - mean) -
      stake ^ 2 * (empiricalSS (fun i => observations i ω) n +
        n * (empiricalMean (fun i => observations i ω) n - mean) ^ 2) ≤
      Real.log (wealth observations stake mean n ω) := by
  have hlog : Real.log (wealth observations stake mean n ω) =
      ∑ i ∈ range n, Real.log (factor stake mean (observations i ω)) := by
    exact Real.log_prod fun i hi =>
      ne_of_gt (factor_pos_quarter hs hm (hx i (mem_range.mp hi)))
  have hsum := sum_le_sum fun i (hi : i ∈ range n) =>
    log_factor_lower_quarter hs hm (hx i (mem_range.mp hi))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  rw [centered_sum, empirical_variance_decomposition] at hsum
  rw [hlog]
  convert hsum using 1
  ring

theorem empirical_deviation_algebra {n : ℕ} (hn : 0 < n)
    {stake deviation variance level : ℝ} (hs : 0 < stake ∧ stake ≤ 1 / 4)
    (hd : 0 ≤ deviation ∧ deviation ≤ 1)
    (hscore : stake * n * deviation - stake ^ 2 * (variance + n * deviation ^ 2) < level) :
    deviation < (level + stake ^ 2 * variance) / (n * stake * (1 - stake)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hdenom : (0 : ℝ) < n * stake * (1 - stake) := by
    apply mul_pos (mul_pos hnr hs.1)
    linarith [hs.2]
  have hsquare : deviation ^ 2 ≤ deviation := by nlinarith [hd.1, hd.2]
  have hmul := mul_le_mul_of_nonneg_left hsquare
    (mul_nonneg hnr.le (sq_nonneg stake))
  have hlower : n * stake * (1 - stake) * deviation - stake ^ 2 * variance ≤
      stake * n * deviation - stake ^ 2 * (variance + n * deviation ^ 2) := by
    nlinarith only [hmul]
  apply (lt_div_iff₀ hdenom).mpr
  have hbound := hlower.trans_lt hscore
  nlinarith only [hbound]

noncomputable def empiricalRadius (threshold stake : ℝ) (samples : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.log threshold + stake ^ 2 * empiricalSS samples n) / (n * stake * (1 - stake))

theorem abs_empirical_deviation_from_wealth {Ω : Type*} (observations : ℕ → Ω → ℝ)
    {stake mean threshold : ℝ} (hs : 0 < stake ∧ stake ≤ 1 / 4)
    (hm : 0 ≤ mean ∧ mean ≤ 1) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hx : ∀ i < n, 0 ≤ observations i ω ∧ observations i ω ≤ 1)
    (hplus : wealth observations stake mean n ω < threshold)
    (hminus : wealth observations (-stake) mean n ω < threshold) :
    |empiricalMean (fun i => observations i ω) n - mean| <
      empiricalRadius threshold stake (fun i => observations i ω) n := by
  have hsmall : |stake| ≤ 1 / 4 := by simpa only [abs_of_pos hs.1] using hs.2
  have hnegative : |-stake| ≤ 1 / 4 := by simpa only [abs_neg] using hsmall
  have hmean := empiricalMean_unit (fun i => observations i ω) hn hx
  let d := empiricalMean (fun i => observations i ω) n - mean
  change |d| < _
  by_cases hd : 0 ≤ d
  · have hd1 : d ≤ 1 := by dsimp [d]; linarith [hmean.2, hm.1]
    have hscore := (log_wealth_empirical_lower observations hsmall hm n ω hx).trans_lt
      (Real.log_lt_log (wealth_pos_quarter observations hsmall hm n ω hx) hplus)
    have hbound := empirical_deviation_algebra hn hs ⟨hd, hd1⟩ hscore
    rw [abs_of_nonneg hd]
    exact hbound
  · have hd0 : 0 ≤ -d := by linarith
    have hd1 : -d ≤ 1 := by dsimp [d]; linarith [hmean.1, hm.2]
    have hscore := (log_wealth_empirical_lower observations hnegative hm n ω hx).trans_lt
      (Real.log_lt_log (wealth_pos_quarter observations hnegative hm n ω hx) hminus)
    have hscore' : stake * n * (-d) - stake ^ 2 *
        (empiricalSS (fun i => observations i ω) n + n * (-d) ^ 2) < Real.log threshold := by
      convert hscore using 1
      dsimp [d]
      ring
    have hbound := empirical_deviation_algebra hn hs ⟨hd0, hd1⟩ hscore'
    rw [abs_of_neg (lt_of_not_ge hd)]
    exact hbound

end Rhone.Computation.Betting
