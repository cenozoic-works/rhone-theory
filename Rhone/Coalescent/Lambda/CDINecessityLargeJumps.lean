/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.DecreaseRates
public import Rhone.Coalescent.Lambda.InfiniteLambdaBlockCount
public import Mathlib.Data.Nat.Choose.Cast

/-! # Pair moments and large Lambda mergers -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset ExchangeablePartition
open scoped ENNReal

/-- Source: berestycki2009, eq. (53), p. 66; berestycki2009, eq. (66), p. 76. -/
theorem lambdaMerger_pair_moment (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (b : ℕ) :
    (∑ k ∈ Icc 2 b, (k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k) =
      (b.choose 2 : ℝ) * Λ.real (Set.Icc 0 1) := by
  classical
  by_cases hb : 2 ≤ b
  · have hm := lambdaRate_pair_eq_sum Λ hΛ (b - 1) (by omega)
    have hb1 : b - 1 + 1 = b := by omega
    have hb2 : b - 1 - 1 = b - 2 := by omega
    rw [hb1, hb2] at hm
    rw [hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hchoose : (k.choose 2 : ℝ) * (b.choose k : ℝ) =
        (b.choose 2 : ℝ) * ((b - 2).choose (k - 2) : ℝ) := by
      have h := Nat.choose_mul (n := b) (k := k) (s := 2) (mem_Icc.mp hk).1
      exact_mod_cast (Nat.mul_comm (k.choose 2) (b.choose k)).trans h
    rw [hchoose]
    ring
  · have hb' : b < 2 := by omega
    simp [Finset.Icc_eq_empty_of_lt hb', Nat.choose_eq_zero_of_lt hb']

theorem largeMerger_pairCount_le_four (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hlarge : b < 2 * (k - 1)) : (b.choose 2 : ℝ) ≤ 4 * (k.choose 2 : ℝ) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hbig : (b : ℝ) < 2 * ((k : ℝ) - 1) := by
    have h : (b : ℝ) < (2 : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hlarge
    simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using h
  have hprod : (b : ℝ) * ((b : ℝ) - 1) ≤
      (2 * ((k : ℝ) - 1)) * (2 * (k : ℝ)) := by
    apply mul_le_mul hbig.le
    · linarith
    · linarith
    · linarith
  rw [Nat.cast_choose_two ℝ b, Nat.cast_choose_two ℝ k]
  nlinarith

/-- Source: berestycki2009, eq. (53), p. 66; berestycki2009, eq. (66), p. 76. -/
theorem largeMergerRate_le_four_mass (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (b : ℕ) :
    (∑ k ∈ (Icc 2 b).filter (fun k => b < 2 * (k - 1)),
      (b.choose k : ℝ) * lambdaRate Λ b k) ≤ 4 * Λ.real (Set.Icc 0 1) := by
  classical
  have hM : 0 ≤ Λ.real (Set.Icc 0 1) := ENNReal.toReal_nonneg
  by_cases hb : 2 ≤ b
  · let L := (Icc 2 b).filter (fun k => b < 2 * (k - 1))
    have hpair : (0 : ℝ) < (b.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hb
    have hterm (k : ℕ) (hk : k ∈ L) :
        (b.choose 2 : ℝ) * ((b.choose k : ℝ) * lambdaRate Λ b k) ≤
          4 * ((k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k) := by
      obtain ⟨hk, hlarge⟩ := Finset.mem_filter.mp hk
      have hq : 0 ≤ (b.choose k : ℝ) * lambdaRate Λ b k :=
        mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _)
      have h := mul_le_mul_of_nonneg_right
        (largeMerger_pairCount_le_four b k hb (mem_Icc.mp hk).1 hlarge) hq
      nlinarith
    have hsum : (b.choose 2 : ℝ) *
        (∑ k ∈ L, (b.choose k : ℝ) * lambdaRate Λ b k) ≤
        4 * ∑ k ∈ L, (k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsub : (∑ k ∈ L, (k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k) ≤
        ∑ k ∈ Icc 2 b, (k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro k hk hnot
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (lambdaRate_nonneg _ _)
    have hf : (b.choose 2 : ℝ) *
        (∑ k ∈ L, (b.choose k : ℝ) * lambdaRate Λ b k) ≤
        (b.choose 2 : ℝ) * (4 * Λ.real (Set.Icc 0 1)) := by
      calc
        _ ≤ 4 * ∑ k ∈ L,
            (k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k := hsum
        _ ≤ 4 * ∑ k ∈ Icc 2 b,
            (k.choose 2 : ℝ) * (b.choose k : ℝ) * lambdaRate Λ b k :=
          mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ = _ := by rw [lambdaMerger_pair_moment Λ hΛ b]; ring
    exact le_of_mul_le_mul_left hf hpair
  · have hb' : b < 2 := by omega
    simp only [Finset.Icc_eq_empty_of_lt hb', Finset.filter_empty, Finset.sum_empty]
    positivity

theorem largeMergerDrop_le_four_mass (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (b : ℕ) (F : ℕ → ℝ) (hF : ∀ c, 0 ≤ F c) :
    (∑ k ∈ (Icc 2 b).filter (fun k => b < 2 * (k - 1)),
      (b.choose k : ℝ) * lambdaRate Λ b k * (F b - F (b - k + 1))) ≤
        4 * Λ.real (Set.Icc 0 1) * F b := by
  calc
    _ ≤ ∑ k ∈ (Icc 2 b).filter (fun k => b < 2 * (k - 1)),
        ((b.choose k : ℝ) * lambdaRate Λ b k) * F b := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hF _))
        (mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _))
    _ = (∑ k ∈ (Icc 2 b).filter (fun k => b < 2 * (k - 1)),
        (b.choose k : ℝ) * lambdaRate Λ b k) * F b := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (largeMergerRate_le_four_mass Λ hΛ b) (hF b)

end Rhone.Coalescent
