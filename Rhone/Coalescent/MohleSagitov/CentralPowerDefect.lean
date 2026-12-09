/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

/-! # The defect between two normalizations of the central power of a probability vector -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open Finset

theorem pow_sub_pow_abs_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (m : ℕ) : |a ^ m - b ^ m| ≤ m * |a - b| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) - b ^ (m + 1) = a ^ m * (a - b) + b * (a ^ m - b ^ m) := by ring
    rw [h1]
    have ham : a ^ m ≤ 1 := pow_le_one₀ ha ha1
    calc |a ^ m * (a - b) + b * (a ^ m - b ^ m)|
        ≤ |a ^ m * (a - b)| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
      _ = a ^ m * |a - b| + b * |a ^ m - b ^ m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha m), abs_of_nonneg hb]
      _ ≤ 1 * |a - b| + 1 * (m * |a - b|) := by
        gcongr
      _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

theorem mul_pow_sub_pow_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    0 ≤ (a - b) * (a ^ m - b ^ m) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (pow_le_pow_left₀ ha h m))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hb h m))

theorem mul_pow_sub_pow_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (m : ℕ) : (a - b) * (a ^ m - b ^ m) ≤ m * (a - b) ^ 2 := by
  calc (a - b) * (a ^ m - b ^ m) ≤ |(a - b) * (a ^ m - b ^ m)| := le_abs_self _
    _ = |a - b| * |a ^ m - b ^ m| := abs_mul _ _
    _ ≤ |a - b| * (m * |a - b|) :=
        mul_le_mul_of_nonneg_left (pow_sub_pow_abs_le a b ha hb ha1 hb1 m) (abs_nonneg _)
    _ = m * (a - b) ^ 2 := by rw [← sq_abs (a - b)]; ring

section Probability

variable {ι : Type*} [Fintype ι] {x : ι → ℝ}

theorem prob_le_one (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) (i : ι) : x i ≤ 1 := by
  rw [← h1]
  exact single_le_sum (fun j _ => hx j) (mem_univ i)

theorem card_pos_of_sum_eq_one (h1 : ∑ i, x i = 1) : 0 < Fintype.card ι := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  simp at h1

theorem inv_card_le_sum_sq (h1 : ∑ i, x i = 1) :
    1 / (Fintype.card ι : ℝ) ≤ ∑ i, x i ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_eq_one h1)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := x)
  rw [h1, card_univ] at h
  rw [div_le_iff₀ hn]
  linarith

theorem cubic_defect_le (h1 : ∑ i, x i = 1) :
    ∑ i, x i ^ 3 - (∑ i, x i ^ 2) ^ 2 ≤
      Real.sqrt (∑ i, x i ^ 2 - 1 / (Fintype.card ι : ℝ)) *
        (∑ i, x i ^ 2 - 1 / (Fintype.card ι : ℝ)) +
      (∑ i, x i ^ 2 - 1 / (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_eq_one h1)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set v : ℝ := ∑ i, x i ^ 2 - 1 / n with hv
  let h : ι → ℝ := fun i => x i - 1 / n
  have hsum_h : ∑ i, h i = 0 := by
    simp only [h, sum_sub_distrib, h1, sum_const, card_univ, nsmul_eq_mul]
    rw [← hn_def]
    field_simp
    ring
  have hsq_h : ∑ i, h i ^ 2 = v := by
    have : ∀ i, h i ^ 2 = x i ^ 2 - (2 / n) * x i + (1 / n) ^ 2 := by
      intro i; simp only [h]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_const, card_univ,
      nsmul_eq_mul]
    rw [← hn_def, hv]
    field_simp
    ring
  have hcube : ∑ i, x i ^ 3 = ∑ i, h i ^ 3 + (3 / n) * ∑ i, h i ^ 2 +
      (3 / n ^ 2) * ∑ i, h i + 1 / n ^ 2 := by
    have : ∀ i, x i ^ 3 = h i ^ 3 + (3 / n) * h i ^ 2 + (3 / n ^ 2) * h i + (1 / n) ^ 3 := by
      intro i; simp only [h]; ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [← hn_def]
    field_simp
  have hs : ∑ i, x i ^ 2 = v + 1 / n := by rw [hv]; ring
  have hbound : ∑ i, h i ^ 3 ≤ Real.sqrt v * v := by
    rw [← hsq_h, mul_sum]
    apply sum_le_sum
    intro i _
    have hi : h i ^ 2 ≤ ∑ j, h j ^ 2 := single_le_sum (f := fun j => h j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [hsq_h] at hi
    have habs : |h i| ≤ Real.sqrt v := Real.abs_le_sqrt hi
    rw [hsq_h]
    calc h i ^ 3 = h i * h i ^ 2 := by ring
      _ ≤ |h i| * h i ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ Real.sqrt v * h i ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
  rw [hcube, hsq_h, hsum_h, hs]
  have hv0 : 0 ≤ v := by
    have := inv_card_le_sum_sq h1
    rw [hv]; linarith
  have : v ^ 2 ≥ 0 := sq_nonneg v
  field_simp
  nlinarith [hbound, this, mul_nonneg hv0 hv0]

theorem sum_pow_defect (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) (m : ℕ) :
    0 ≤ ∑ i, x i ^ (m + 2) - (∑ i, x i ^ 2) * ∑ i, x i ^ (m + 1) ∧
    ∑ i, x i ^ (m + 2) - (∑ i, x i ^ 2) * ∑ i, x i ^ (m + 1) ≤
      m * (∑ i, x i ^ 3 - (∑ i, x i ^ 2) ^ 2) := by
  have hle : ∀ i, x i ≤ 1 := prob_le_one hx h1
  let F : ι → ι → ℝ := fun i j => x i * x j * ((x i - x j) * (x i ^ m - x j ^ m))
  let Q : ι → ι → ℝ := fun i j => x i * x j * (x i - x j) ^ 2
  have hF : ∀ i j, 0 ≤ F i j := fun i j =>
    mul_nonneg (mul_nonneg (hx i) (hx j)) (mul_pow_sub_pow_nonneg _ _ (hx i) (hx j) m)
  have hFQ : ∀ i j, F i j ≤ m * Q i j := fun i j => by
    have := mul_le_mul_of_nonneg_left (mul_pow_sub_pow_le _ _ (hx i) (hx j) (hle i) (hle j) m)
      (mul_nonneg (hx i) (hx j))
    simp only [F, Q]
    linarith
  have e1 : ∑ i, ∑ j, F i j =
      2 * (∑ i, x i ^ (m + 2) - (∑ i, x i ^ 2) * ∑ i, x i ^ (m + 1)) := by
    have : ∀ i j, F i j = x i ^ (m + 2) * x j - x i ^ 2 * x j ^ (m + 1) -
        x i ^ (m + 1) * x j ^ 2 + x i * x j ^ (m + 2) := by
      intro i j; simp only [F]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib]
    simp only [← sum_mul_sum, h1]
    ring
  have e2 : ∑ i, ∑ j, Q i j = 2 * (∑ i, x i ^ 3 - (∑ i, x i ^ 2) ^ 2) := by
    have : ∀ i j, Q i j = x i ^ 3 * x j - x i ^ 2 * x j ^ 2 - x i ^ 2 * x j ^ 2 +
        x i * x j ^ 3 := by
      intro i j; simp only [Q]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib]
    simp only [← sum_mul_sum, h1]
    ring
  constructor
  · have := sum_nonneg (fun i (_ : i ∈ univ) => sum_nonneg (fun j (_ : j ∈ univ) => hF i j))
    linarith
  · have h3 : ∑ i, ∑ j, F i j ≤ ∑ i, ∑ j, (m : ℝ) * Q i j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hFQ i j
    simp only [← mul_sum] at h3
    rw [e1, e2] at h3
    linarith

noncomputable def centralDefect (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i, x i ^ (k - 1) - (∑ i, x i ^ k) / ∑ i, x i ^ 2

theorem centralDefect_abs_le (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) (k : ℕ) (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    |centralDefect x k| ≤
      (((k : ℝ) - 2) * ((Fintype.card ι : ℝ) * Real.sqrt δ + 1) + 1 / δ) *
        (∑ i, x i ^ 2 - 1 / (Fintype.card ι : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_eq_one h1)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set s : ℝ := ∑ i, x i ^ 2 with hs_def
  set v : ℝ := s - 1 / n with hv_def
  have hsge : 1 / n ≤ s := inv_card_le_sum_sq h1
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsge
  have hv0 : 0 ≤ v := by rw [hv_def]; linarith
  have hle : ∀ i, x i ≤ 1 := prob_le_one hx h1
  obtain ⟨hH0, hHle⟩ := sum_pow_defect hx h1 m
  set A : ℝ := ∑ i, x i ^ (m + 1) with hA
  set B : ℝ := ∑ i, x i ^ (m + 2) with hB
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => pow_nonneg (hx i) _
  have hBs : B ≤ s := sum_le_sum fun i _ => by
    calc x i ^ (m + 2) = x i ^ m * x i ^ 2 := by ring
      _ ≤ 1 * x i ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (hx i) (hle i)) (sq_nonneg _)
      _ = x i ^ 2 := one_mul _
  have hg : centralDefect x (m + 2) = -((B - s * A) / s) := by
    have e : m + 2 - 1 = m + 1 := by omega
    unfold centralDefect
    rw [e]
    change A - B / s = -((B - s * A) / s)
    field_simp
    ring
  have habs : |centralDefect x (m + 2)| = (B - s * A) / s := by
    rw [hg, abs_neg, abs_of_nonneg (div_nonneg hH0 hs0.le)]
  rw [habs]
  have hone : (B - s * A) / s ≤ 1 := by
    rw [div_le_one hs0]
    nlinarith [mul_nonneg hs0.le hA0]
  have hcub := cubic_defect_le h1
  have hmv : (B - s * A) / s ≤ (m : ℝ) * (Real.sqrt v * v + v / n) / s := by
    apply div_le_div_of_nonneg_right _ hs0.le
    exact hHle.trans (mul_le_mul_of_nonneg_left hcub (Nat.cast_nonneg m))
  have hinv : 1 / s ≤ n := by
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hsge hn.le
    rw [mul_one_div_cancel hn.ne'] at this
    linarith
  have hk2 : ((m + 2 : ℕ) : ℝ) - 2 = m := by push_cast; ring
  rw [hk2]
  by_cases hvd : v ≤ δ
  · have h2 : (m : ℝ) * (Real.sqrt v * v + v / n) / s ≤ (m : ℝ) * v * (n * Real.sqrt δ + 1) := by
      calc (m : ℝ) * (Real.sqrt v * v + v / n) / s
          = (m : ℝ) * (Real.sqrt v * v + v / n) * (1 / s) := by ring
        _ ≤ (m : ℝ) * (Real.sqrt v * v + v / n) * n :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (m : ℝ) * v * (n * Real.sqrt v + 1) := by field_simp
        _ ≤ (m : ℝ) * v * (n * Real.sqrt δ + 1) := by
            have := Real.sqrt_le_sqrt hvd
            gcongr
    have h3 : 0 ≤ 1 / δ * v := by positivity
    nlinarith [hmv, h2, h3]
  · push Not at hvd
    have : 1 ≤ v / δ := by rw [le_div_iff₀ hδ]; linarith
    have h4 : 0 ≤ (m : ℝ) * (n * Real.sqrt δ + 1) * v := by positivity
    calc (B - s * A) / s ≤ 1 := hone
      _ ≤ v / δ := this
      _ ≤ _ := by nlinarith [h4, show v / δ = 1 / δ * v by ring]

end Probability

end Rhone.Coalescent.MohleSagitov.XiExpansion
