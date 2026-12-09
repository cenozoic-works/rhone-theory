/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LambdaRestriction

/-! # Size-weighted rates of Lambda multiple mergers -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory

theorem lambdaRate_weighted_merge_sum (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) {b r : ℕ} (hr : 2 ≤ r) (hrb : r ≤ b) :
    ∑ k ∈ Icc r b, (b.choose k : ℝ) * (k.choose r : ℝ) * lambdaRate Λ b k =
      (b.choose r : ℝ) * lambdaRate Λ r r := by
  have h := lambdaRate_eq_sum_choose hΛ hr le_rfl (b - r)
  rw [show r + (b - r) = b by omega] at h
  rw [h, mul_sum]
  apply sum_nbij' (fun k => k - r) (fun k => r + k)
  · intro k hk
    have := mem_Icc.1 hk
    exact mem_range.2 (by omega)
  · intro k hk
    have := mem_range.1 hk
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · intro k hk
    have := mem_Icc.1 hk
    omega
  · intro k _
    omega
  · intro k hk
    have hkr := (mem_Icc.1 hk).1
    rw [show r + (k - r) = k by omega, ← Nat.cast_mul, Nat.choose_mul hkr, Nat.cast_mul]
    ring

theorem choose_two_le_three_mul_choose_three {k : ℕ} (hk : 3 ≤ k) :
    k.choose 2 ≤ 3 * k.choose 3 := by
  have h := Nat.add_one_mul_choose_eq (k - 1) 2
  rw [show k - 1 + 1 = k by omega, show 2 + 1 = 3 by decide] at h
  calc
    _ ≤ (k - 1).choose 2 * k := by
      have h' := Nat.choose_mul_succ_eq (k - 1) 2
      rw [show k - 1 + 1 = k by omega] at h'
      rw [h']
      exact Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by rw [mul_comm, h, mul_comm]

theorem lambdaRate_pair_weighted_nonbinary_le (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (b : ℕ) :
    ∑ k ∈ Icc 3 b, (b.choose k : ℝ) * (k.choose 2 : ℝ) * lambdaRate Λ b k ≤
      3 * (b.choose 3 : ℝ) * lambdaRate Λ 3 3 := by
  by_cases hb : 3 ≤ b
  · rw [mul_assoc, ← lambdaRate_weighted_merge_sum Λ hΛ (by omega : 2 ≤ 3) hb, mul_sum]
    apply sum_le_sum
    intro k hk
    have h := choose_two_le_three_mul_choose_three (mem_Icc.1 hk).1
    have hc : (k.choose 2 : ℝ) ≤ 3 * (k.choose 3 : ℝ) := by exact_mod_cast h
    calc
      _ ≤ ((b.choose k : ℝ) * (3 * (k.choose 3 : ℝ))) * lambdaRate Λ b k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
          (lambdaRate_nonneg _ _)
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : b < 3)]
    have he : Icc 3 b = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro k hk
      exact hb ((mem_Icc.1 hk).1.trans (mem_Icc.1 hk).2)
    simp [he]

end Rhone.Coalescent
