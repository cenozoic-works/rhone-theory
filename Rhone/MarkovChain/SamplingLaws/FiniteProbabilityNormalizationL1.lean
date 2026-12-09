/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw

/-! # A finite ℓ¹ bound for normalized positive matrix steps -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {A : Type*} [Fintype A]

def finiteArrayL1 (p q : A → ℝ) : ℝ := ∑ i, |p i - q i|

theorem finiteArrayL1_self (p : A → ℝ) : finiteArrayL1 p p = 0 := by
  simp [finiteArrayL1]

theorem finiteArrayL1_triangle (p q r : A → ℝ) :
    finiteArrayL1 p r ≤ finiteArrayL1 p q + finiteArrayL1 q r := by
  unfold finiteArrayL1
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show p i - r i = (p i - q i) + (q i - r i) by ring]
  exact abs_add_le _ _

private theorem normalizationL1_le (p q : A → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : 0 < ∑ i, p i) (hqpos : 0 < ∑ i, q i) :
    finiteArrayL1 (fun i => p i / ∑ j, p j) (fun i => q i / ∑ j, q j) ≤
      2 * finiteArrayL1 p q / (∑ i, p i) := by
  let m := ∑ i, p i
  let n := ∑ i, q i
  have hm : 0 < m := hp
  have hn : 0 < n := hqpos
  have h (i : A) : |p i / m - q i / n| ≤ |p i - q i| / m + (q i / n) * (|n - m| / m) := by
    rw [show p i / m - q i / n = (p i - q i) / m + (q i / n) * ((n - m) / m) by
      field_simp [hm.ne', hn.ne']
      ring]
    apply (abs_add_le _ _).trans_eq
    rw [abs_mul, abs_div, abs_div, abs_div, abs_of_pos hm,
      abs_of_pos hn, abs_of_nonneg (hq i)]
  have hmn : |n - m| ≤ finiteArrayL1 p q := by
    change |(∑ i, q i) - ∑ i, p i| ≤ _
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i, |q i - p i| := abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl fun i _ => abs_sub_comm _ _
  change (∑ i, |p i / m - q i / n|) ≤ _
  calc
    _ ≤ ∑ i, (|p i - q i| / m + (q i / n) * (|n - m| / m)) :=
      sum_le_sum fun i _ => h i
    _ = finiteArrayL1 p q / m + |n - m| / m := by
      rw [sum_add_distrib, ← sum_div, ← sum_mul, ← sum_div]
      change _ / m + (n / n) * _ = _
      rw [div_self hn.ne', one_mul]
      rfl
    _ ≤ finiteArrayL1 p q / m + finiteArrayL1 p q / m :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hmn hm.le)
    _ = _ := by ring

theorem normalizedMatrixStep_l1_le (G : Matrix A A ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (b : ℝ) (hb : 0 < b) (hrow : ∀ i, b ≤ ∑ j, G i j) (hrow₁ : ∀ i, ∑ j, G i j ≤ 1)
    (p q : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    finiteArrayL1 (normalizedPositiveMatrixStep G p) (normalizedPositiveMatrixStep G q) ≤
      (2 / b) * finiteArrayL1 p q := by
  let x (j : A) := ∑ i, p i * G i j
  let y (j : A) := ∑ i, q i * G i j
  have hmass (w : A → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
      b ≤ ∑ j, ∑ i, w i * G i j := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      b = ∑ i, w i * b := by rw [← sum_mul, hw, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw₀ i)
  have hxp : b ≤ ∑ j, x j := hmass p hp hpsum
  have hyp : b ≤ ∑ j, y j := hmass q hq hqsum
  have hy (j : A) : 0 ≤ y j := sum_nonneg fun i _ => mul_nonneg (hq i) (hG i j)
  have hraw : finiteArrayL1 x y ≤ finiteArrayL1 p q := by
    unfold finiteArrayL1
    have hdiff (j : A) : x j - y j = ∑ i, (p i - q i) * G i j := by
      simp only [x, y, sub_mul, sum_sub_distrib]
    simp_rw [hdiff]
    calc
      _ ≤ ∑ j, ∑ i, |p i - q i| * G i j := sum_le_sum fun j _ => by
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hG i j)]
      _ = ∑ i, |p i - q i| * ∑ j, G i j := by
        simp_rw [mul_sum]
        exact sum_comm
      _ ≤ _ := sum_le_sum fun i _ => mul_le_of_le_one_right (abs_nonneg _) (hrow₁ i)
  have hnon : 0 ≤ finiteArrayL1 p q := sum_nonneg fun i _ => abs_nonneg _
  calc
    _ ≤ 2 * finiteArrayL1 x y / (∑ j, x j) :=
      normalizationL1_le x y hy (hb.trans_le hxp) (hb.trans_le hyp)
    _ ≤ 2 * finiteArrayL1 p q / (∑ j, x j) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hraw (by norm_num)) (hb.le.trans hxp)
    _ ≤ 2 * finiteArrayL1 p q / b :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hnon) hb hxp
    _ = _ := by ring

end Rhone.MarkovChain
