/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDTwoTaggedExpectation

/-! # A uniform second-moment bound for a weighted iid count -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z] [Nonempty I]

theorem iidExpect_weighted_count_sq_le (q h : Z → ℝ) (a : Z)
    (hq₀ : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1)
    (b : ℝ) (hb : 0 < b) (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a) :
    let f : (I → Z) → ℝ := fun y => (∑ i, if y i = a then (1 : ℝ) else 0) / ∑ i, h (y i)
    let H : ℝ := ∑ z, q z * h z
    iidExpect q (fun y => f y ^ 2) ≤
      (q a / H) ^ 2 + (q a / H) / ((Fintype.card I : ℝ) * b) := by
  classical
  dsimp
  let W (y : I → Z) := ∑ i, h (y i)
  let v (y : I → Z) (i : I) : ℝ := if y i = a then 1 else 0
  let f (y : I → Z) := (∑ i, v y i) / W y
  let H := ∑ z, q z * h z
  let n := (Fintype.card I : ℝ)
  let Q := q a / H
  have hn : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hnb : 0 < n*b := mul_pos hn hb
  have hH : 0 < H := hb.trans_le (by
    calc
      b = ∑ z, q z * b := by rw [← sum_mul, hq, one_mul]
      _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hl z) (hq₀ z))
  have hv (y : I → Z) (i : I) : 0 ≤ v y i := by unfold v; split_ifs <;> norm_num
  have hW (y : I → Z) : n*b ≤ W y := calc
    _ = ∑ _i : I, b := by simp [n, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => hl (y i)
  have hWp (y : I → Z) : 0 < W y := hnb.trans_le (hW y)
  have hrep (y : I → Z) (i : I) : W y ≤ W (Function.update y i a) := by
    apply sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hu _
    · rw [Function.update_of_ne hj]
  have hterm (i j : I) :
      iidExpect q (fun y => v y i * v y j / W y ^ 2) ≤
        Q^2 * iidExpect q (fun y => h (y i) * h (y j) / W y ^ 2) +
          if i = j then (iidExpect q (fun y => v y i / W y)) / (n*b) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hdiag (y : I → Z) : v y i * v y i / W y ^ 2 ≤ (v y i / W y) / (n*b) := by
        have hvi : v y i * v y i = v y i := by unfold v; split_ifs <;> norm_num
        rw [hvi, div_div, pow_two]
        exact div_le_div_of_nonneg_left (hv y i) (mul_pos (hWp y) hnb)
          (mul_le_mul_of_nonneg_left (hW y) (hWp y).le)
      have hL := iidExpect_mono q hq₀ _ _ hdiag
      have hsplit : iidExpect q (fun y => (v y i / W y) / (n*b)) =
          iidExpect q (fun y => v y i / W y) / (n*b) := by
        simp_rw [div_eq_inv_mul _ (n*b), iidExpect_const_mul]
      rw [hsplit] at hL
      have hnon : 0 ≤ iidExpect q (fun y => h (y i) * h (y i) / W y ^ 2) :=
        sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun k _ => hq₀ (y k))
          (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
      exact hL.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hnon))
    · rw [ite_eq_right hij, add_zero]
      let T (y : I → Z) := W (Function.update (Function.update y i a) j a)
      let E := iidExpect q (fun y => 1 / T y ^ 2)
      have ha : iidExpect q (fun y => v y i * v y j / W y ^ 2) = (q a)^2 * E := by
        have he := iidExpect_indicator_eq_two_tagged_update q hq i j hij a
          (fun y => 1 / W y ^ 2)
        simp only [mul_one_div] at he
        exact he
      have hh : iidExpect q (fun y => h (y i) * h (y j) / T y ^ 2) = H^2 * E := by
        have he := iidExpect_mul_two_tagged_update q h hq i j hij a (fun y => 1 / W y ^ 2)
        simp only [mul_one_div] at he
        exact he
      have hcmp : H^2 * E ≤ iidExpect q (fun y => h (y i) * h (y j) / W y ^ 2) := by
        rw [← hh]
        apply iidExpect_mono q hq₀
        intro y
        have hden : W y ≤ T y := (hrep y i).trans (hrep (Function.update y i a) j)
        exact div_le_div_of_nonneg_left
          (mul_nonneg (hb.le.trans (hl _)) (hb.le.trans (hl _))) (sq_pos_of_pos (hWp y))
          (pow_le_pow_left₀ (hWp y).le hden _)
      rw [ha]
      calc
        _ = Q^2 * (H^2 * E) := by unfold Q; field_simp [hH.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hcmp (sq_nonneg _)
  have hvsum (y : I → Z) :
      f y ^ 2 = ∑ i, ∑ j, v y i * v y j / W y ^ 2 := by
    unfold f
    rw [div_pow, pow_two (∑ i, v y i), sum_mul]
    simp_rw [mul_sum, sum_div]
  have hhsum (y : I → Z) : (∑ i, ∑ j, h (y i) * h (y j) / W y ^ 2) = 1 := by
    simp_rw [← sum_div, ← mul_sum, ← sum_mul]
    change W y * W y / W y ^ 2 = _
    rw [← pow_two, div_self (pow_pos (hWp y) _).ne']
  have htots (i : I) : (∑ j,
      if i = j then iidExpect q (fun y => v y i / W y) / (n*b) else 0) =
      iidExpect q (fun y => v y i / W y) / (n*b) := by simp
  have hfirst : iidExpect q f ≤ Q :=
    (iidExpect_weighted_count_sandwich (I := I) q h a hq₀ hq b hb hl hu).2
  change iidExpect q (fun y => f y ^ 2) ≤ Q^2 + Q/(n*b)
  calc
    _ = ∑ i, ∑ j, iidExpect q (fun y => v y i * v y j / W y ^ 2) := by
      simp_rw [hvsum, iidExpect_sum]
    _ ≤ ∑ i, ∑ j, (Q^2 * iidExpect q (fun y => h (y i) * h (y j) / W y ^ 2) +
        if i = j then iidExpect q (fun y => v y i / W y) / (n*b) else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = Q^2 + iidExpect q f / (n*b) := by
      have hd : (∑ i, iidExpect q (fun y => v y i / W y) / (n*b)) =
          iidExpect q f / (n*b) := by
        rw [← sum_div, ← iidExpect_sum]
        simp_rw [← sum_div]
        rfl
      have hh : (∑ i, ∑ j, iidExpect q (fun y => h (y i) * h (y j) / W y^2)) = 1 := by
        simp_rw [← iidExpect_sum, hhsum]
        exact iidExpect_const _ hq 1
      simp_rw [sum_add_distrib, htots, ← mul_sum, hh, mul_one, hd]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hfirst hnb.le)

end Rhone.MarkovChain
