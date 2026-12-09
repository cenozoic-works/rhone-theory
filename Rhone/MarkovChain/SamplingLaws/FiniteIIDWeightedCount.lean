/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteLaws.FiniteIIDTaggedExpectation
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw

/-! # Uniform weighted-count expectation for finite iid rosters -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

theorem iidExpect_const (q : Z → ℝ) (hq : ∑ z, q z = 1) (a : ℝ) :
    iidExpect (I := I) q (fun _ => a) = a := by
  unfold iidExpect
  rw [← sum_mul, ← Fintype.prod_sum (fun (_ : I) => q)]
  simp [hq]

theorem iidExpect_sum {J : Type*} (q : Z → ℝ) (s : Finset J) (f : J → (I → Z) → ℝ) :
    iidExpect q (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, iidExpect q (f j) := by
  unfold iidExpect
  simp_rw [mul_sum]
  exact sum_comm

theorem iidExpect_const_mul (q : Z → ℝ) (f : (I → Z) → ℝ) (c : ℝ) :
    iidExpect q (fun y => c * f y) = c * iidExpect q f := by
  unfold iidExpect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem iidExpect_mono (q : Z → ℝ) (hq₀ : ∀ z, 0 ≤ q z) (f g : (I → Z) → ℝ)
    (h : ∀ y, f y ≤ g y) : iidExpect q f ≤ iidExpect q g :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (prod_nonneg fun _ _ => hq₀ _)

variable [DecidableEq Z] [Nonempty I]

theorem iidExpect_weighted_count_sandwich (q h : Z → ℝ) (a : Z)
    (hq₀ : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1)
    (b : ℝ) (hb : 0 < b) (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a) :
    let f : (I → Z) → ℝ := fun y => (∑ i, if y i = a then (1 : ℝ) else 0) / ∑ i, h (y i)
    let H : ℝ := ∑ z, q z * h z
    let C : ℝ := 1 + (h a - b) / ((Fintype.card I : ℝ) * b)
    (q a / H) / C ≤ iidExpect q f ∧ iidExpect q f ≤ q a / H := by
  classical
  dsimp
  let W (y : I → Z) := ∑ i, h (y i)
  let H := ∑ z, q z * h z
  let n := (Fintype.card I : ℝ)
  let C := 1 + (h a - b) / (n*b)
  have hn : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hnb : 0 < n*b := mul_pos hn hb
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (sub_nonneg.mpr (hl a)) hnb.le)
  have hH : 0 < H := hb.trans_le (by
    calc
      b = ∑ z, q z * b := by rw [← sum_mul, hq, one_mul]
      _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hl z) (hq₀ z))
  have hW (y : I → Z) : n*b ≤ W y := calc
    _ = ∑ _i : I, b := by simp [n, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => hl (y i)
  have hWp (y : I → Z) : 0 < W y := hnb.trans_le (hW y)
  let T (i : I) (y : I → Z) := W (Function.update y i a)
  have hT (i : I) (y : I → Z) : T i y = W y + (h a - h (y i)) := by
    dsimp [T, W]
    have hc : ∀ j ∈ (univ.erase i : Finset I), h (Function.update y i a j) = h (y j) :=
      fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have he := sum_congr rfl hc
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self, he]
    have hOrig := sum_erase_add univ (fun j : I => h (y j)) (mem_univ i)
    linarith
  have hle (i : I) (y : I → Z) : W y ≤ T i y := by
    rw [hT]
    linarith [hu (y i)]
  have hge (i : I) (y : I → Z) : T i y ≤ W y * C := by
    rw [hT]
    have hd : 0 ≤ h a - b := sub_nonneg.mpr (hl a)
    have hh := mul_le_mul_of_nonneg_right (hW y) (div_nonneg hd hnb.le)
    have hr : (n*b)*((h a-b)/(n*b)) = h a - b := by field_simp
    rw [hr] at hh
    dsimp [C]
    nlinarith [hl (y i)]
  let E (i : I) := iidExpect q (fun y => 1 / T i y)
  have htag (i : I) : iidExpect q (fun y => h (y i) / T i y) = H * E i := by
    have hh := iidExpect_mul_tagged_update q h hq i a (fun y => 1 / W y)
    simp only [mul_one_div] at hh
    exact hh
  have ha (i : I) : iidExpect q (fun y => (if y i = a then (1:ℝ) else 0) / W y) =
      q a * E i := by
    have hh := iidExpect_indicator_eq_tagged_update q hq i a (fun y => 1 / W y)
    simp only [mul_one_div] at hh
    exact hh
  have hEq : iidExpect q (fun y : I → Z => (∑ i, if y i = a then (1:ℝ) else 0) / W y) =
      q a * ∑ i, E i := by
    simp_rw [sum_div]
    rw [iidExpect_sum]
    simp_rw [ha, ← mul_sum]
  have hnorm : ∑ i, iidExpect q (fun y : I → Z => h (y i) / W y) = 1 := by
    rw [← iidExpect_sum]
    have he (y : I → Z) : (∑ i, h (y i) / W y) = 1 := by
      rw [← sum_div]
      exact div_self (hWp y).ne'
    simp_rw [he]
    exact iidExpect_const q hq 1
  have hUp : H * ∑ i, E i ≤ 1 := calc
    _ = ∑ i, iidExpect q (fun y : I → Z => h (y i) / T i y) := by
      simp_rw [htag, ← mul_sum]
    _ ≤ ∑ i, iidExpect q (fun y : I → Z => h (y i) / W y) :=
      sum_le_sum fun i _ => iidExpect_mono _ hq₀ _ _ fun y =>
        div_le_div_of_nonneg_left (hb.le.trans (hl _)) (hWp y) (hle i y)
    _ = _ := hnorm
  have hLow : 1/C ≤ H * ∑ i, E i := calc
    _ = (∑ i, iidExpect q (fun y : I → Z => h (y i) / W y)) / C := by rw [hnorm]
    _ = ∑ i, iidExpect q (fun y : I → Z => h (y i) / (W y * C)) := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [div_eq_inv_mul, ← iidExpect_const_mul]
      apply congrArg (iidExpect q)
      funext y
      ring
    _ ≤ ∑ i, iidExpect q (fun y : I → Z => h (y i) / T i y) :=
      sum_le_sum fun i _ => iidExpect_mono _ hq₀ _ _ fun y =>
        div_le_div_of_nonneg_left (hb.le.trans (hl _)) (hWp _ ) (hge i y)
    _ = _ := by simp_rw [htag, ← mul_sum]
  rw [hEq]
  change (q a / H) / C ≤ _ ∧ _ ≤ q a / H
  constructor
  · have hh := mul_le_mul_of_nonneg_left hLow (div_nonneg (hq₀ a) hH.le)
    convert hh using 1 <;> field_simp [hH.ne', hC.ne']
  · have hh := mul_le_mul_of_nonneg_left hUp (div_nonneg (hq₀ a) hH.le)
    convert hh using 1 <;> field_simp [hH.ne']

end Rhone.MarkovChain
