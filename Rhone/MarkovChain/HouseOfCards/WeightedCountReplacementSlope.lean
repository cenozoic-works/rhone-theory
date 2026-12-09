/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDCountCovariance

/-! # Maximal-atom replacement strictly increases the weighted count -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Function

variable {I Z : Type*} [Fintype I] [DecidableEq I] [DecidableEq Z]

omit [DecidableEq I] in
def weightedDrawCount (h : Z → ℝ) (a : Z) (y : I → Z) : ℝ :=
  (Fintype.card I : ℝ) * drawCount a y / (∑ i, h (y i))

omit [DecidableEq Z] in
private theorem sum_comp_update_eq (v : Z → ℝ) (y : I → Z) (i : I) (a : Z) :
    (∑ j, v (Function.update y i a j)) = (∑ j, v (y j)) + (v a - v (y i)) := by
  have hc : ∀ j ∈ (univ.erase i : Finset I), v (Function.update y i a j) = v (y j) :=
    fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have he := sum_congr rfl hc
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self, he]
  have hOrig := sum_erase_add univ (fun j : I => v (y j)) (mem_univ i)
  linarith

omit [DecidableEq I] in
theorem drawCount_nonneg (a : Z) (y : I → Z) : 0 ≤ drawCount a y :=
  sum_nonneg fun i _ => by split_ifs <;> norm_num

variable [Nonempty I]

omit [DecidableEq I] in
theorem weightedDrawCount_bounds (h : Z → ℝ) (a : Z) (b : ℝ) (hb : 0 < b)
    (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a) (y : I → Z) :
    0 ≤ weightedDrawCount h a y ∧ drawCount a y / h a ≤ weightedDrawCount h a y ∧
      weightedDrawCount h a y ≤ drawCount a y / b := by
  let n := (Fintype.card I : ℝ)
  let W := ∑ i, h (y i)
  let K := drawCount a y
  have hn : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hW₁ : n*b ≤ W := calc
    _ = ∑ _i : I, b := by simp [n, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun j _ => hl _
  have hW₂ : W ≤ n*h a := calc
    _ ≤ ∑ _i : I, h a := sum_le_sum fun j _ => hu _
    _ = _ := by simp [n, nsmul_eq_mul]
  have hWp : 0 < W := (mul_pos hn hb).trans_le hW₁
  have hK : 0 ≤ K := drawCount_nonneg a y
  change 0 ≤ n*K/W ∧ K/h a ≤ n*K/W ∧ n*K/W ≤ K/b
  refine ⟨div_nonneg (mul_nonneg hn.le hK) hWp.le, ?_, ?_⟩
  · calc
      _ = n*K/(n*h a) := (mul_div_mul_left _ _ hn.ne').symm
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hn.le hK) hWp hW₂
  · calc
      _ ≤ n*K/(n*b) := div_le_div_of_nonneg_left (mul_nonneg hn.le hK) (mul_pos hn hb) hW₁
      _ = _ := mul_div_mul_left _ _ hn.ne'

theorem weightedDrawCount_taggedUpdate_ge (h : Z → ℝ) (a : Z) (b : ℝ) (hb : 0 < b)
    (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a) (y : I → Z) (i : I) :
    (b / (h a)^2) * (1 - (if y i = a then (1 : ℝ) else 0)) ≤
      weightedDrawCount h a (Function.update y i a) - weightedDrawCount h a y := by
  classical
  by_cases hi : y i = a
  · have he : Function.update y i a = y := hi ▸ Function.update_eq_self i y
    simp [hi, he]
  rw [ite_eq_right hi, sub_zero, mul_one]
  let n := (Fintype.card I : ℝ)
  let W := ∑ j, h (y j)
  let K := drawCount a y
  let d := h a - h (y i)
  have hn : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hd : 0 ≤ d := sub_nonneg.mpr (hu _)
  have ht : 0 < h a := hb.trans_le (hl _)
  have hW₁ : n*b ≤ W := calc
    _ = ∑ _j : I, b := by simp [n, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun j _ => hl _
  have hW₂ (z : I → Z) : (∑ j, h (z j)) ≤ n * h a := calc
    _ ≤ ∑ _j : I, h a := sum_le_sum fun j _ => hu _
    _ = _ := by simp [n, nsmul_eq_mul]
  have hWp : 0 < W := (mul_pos hn hb).trans_le hW₁
  have hUp : 0 < W+d := add_pos_of_pos_of_nonneg hWp hd
  have hed : (∑ j, h (Function.update y i a j)) = W+d := sum_comp_update_eq h y i a
  have hc : drawCount a (Function.update y i a) = K+1 := by
    unfold drawCount
    rw [sum_comp_update_eq (fun z => if z = a then (1 : ℝ) else 0) y i a]
    simp [hi, K, drawCount]
  have hmargin : n*b ≤ W - K*d := calc
    _ = ∑ _j : I, b := by simp [n, nsmul_eq_mul]
    _ ≤ ∑ j, (h (y j) - (if y j = a then (1 : ℝ) else 0)*d) := by
      apply sum_le_sum
      intro j _
      by_cases hj : y j = a
      · rw [ite_eq_left hj, one_mul, hj]
        dsimp [d]
        linarith [hl (y i)]
      · simpa [hj] using hl (y j)
    _ = _ := by unfold W K drawCount; rw [sum_sub_distrib, ← sum_mul]
  have hden : W * (W+d) ≤ (n*h a)^2 := by
    rw [pow_two]
    exact mul_le_mul (hW₂ y) (hed ▸ hW₂ (Function.update y i a)) hUp.le
      (mul_pos hn ht).le
  unfold weightedDrawCount
  rw [hc, hed]
  change b / (h a)^2 ≤ n * (K+1)/(W+d) - n*K/W
  rw [show n*(K+1)/(W+d) - n*K/W = (n*(W-K*d))/(W*(W+d)) by
    field_simp [hWp.ne', hUp.ne']
    ring]
  calc
    _ = (n^2*b)/(n*h a)^2 := by
      rw [mul_pow]
      field_simp [hn.ne', ht.ne']
    _ ≤ (n^2*b)/(W*(W+d)) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hb.le) (mul_pos hWp hUp) hden
    _ ≤ _ := div_le_div_of_nonneg_right
      (by rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left hmargin hn.le)
      (mul_pos hWp hUp).le

end Rhone.MarkovChain
