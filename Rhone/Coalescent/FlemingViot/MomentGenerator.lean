/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaRates
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Neutral Λ-Fleming–Viot jump normalization on monomials -/

@[expose] public section

open Finset

namespace Rhone.Coalescent

theorem lambdaFV_jump_monomial (x y : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    x * ((1 - y) * x + y) ^ n + (1 - x) * ((1 - y) * x) ^ n - x ^ n =
      y ^ 2 * ∑ k ∈ Icc 2 n, (n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) *
        (x ^ (n - k + 1) - x ^ n) := by
  let a := (1 - y) * x
  let w (k : ℕ) : ℝ := y ^ k * (1 - y) ^ (n - k) * (n.choose k : ℝ)
  have hbin : (a + y) ^ n = ∑ k ∈ range (n + 1), w k * x ^ (n - k) := by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro k _
    simp only [a, w, mul_pow]
    ring
  have hsum : (∑ k ∈ range (n + 1), w k) = 1 := by
    unfold w
    rw [← add_pow, show y + (1 - y) = 1 by ring, one_pow]
  have hset : range (n + 1) = insert 0 (insert 1 (Icc 2 n)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  change x * (a + y) ^ n + (1 - x) * a ^ n - x ^ n = _
  rw [hbin, hset, sum_insert (by simp : 0 ∉ insert 1 (Icc 2 n)),
    sum_insert (by simp : 1 ∉ Icc 2 n)]
  rw [hset, sum_insert (by simp : 0 ∉ insert 1 (Icc 2 n)),
    sum_insert (by simp : 1 ∉ Icc 2 n)] at hsum
  have ha : w 0 * x ^ n = a ^ n := by simp [a, w, mul_pow]
  have he : n - 1 + 1 = n := by omega
  rw [Nat.sub_zero, ha]
  have htail : (∑ k ∈ Icc 2 n, x * (w k * x ^ (n - k))) =
      (∑ k ∈ Icc 2 n, y ^ 2 *
        ((n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) *
          (x ^ (n - k + 1) - x ^ n))) +
      (∑ k ∈ Icc 2 n, w k) * x ^ n := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : 2 + (k - 2) = k := by have := (mem_Icc.mp hk).1; omega
    simp only [w, pow_succ x]
    rw [show y ^ k = y ^ 2 * y ^ (k - 2) by rw [← pow_add, hk']]
    ring
  rw [mul_add, mul_add, mul_sum, htail, ← mul_sum]
  have hsingle : x * (w 1 * x ^ (n - 1)) = w 1 * x ^ n := by
    calc
      _ = w 1 * x ^ (n - 1 + 1) := by rw [pow_succ]; ring
      _ = _ := by rw [he]
  rw [hsingle]
  linear_combination hsum * x ^ n - ha

end Rhone.Coalescent
