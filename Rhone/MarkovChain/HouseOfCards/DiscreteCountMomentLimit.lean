/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

/-! # Integer count moments from pointwise limits of probability masses -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Filter Finset
open scoped Topology

theorem tendsto_count_pow_moment_of_pointwise (q : ℕ → ℕ → ℝ) (p : ℕ → ℝ)
    (hq : ∀ n j, 0 ≤ q n j) (hq0 : ∀ n, q n 0 ≤ 1)
    (hlim : ∀ j, Tendsto (fun n => q n j) atTop (𝓝 (p j)))
    (k : ℕ) (B : ℝ)
    (hsum : ∀ n, Summable (fun j => q n j * (j : ℝ) ^ (k + 2)))
    (hbound : ∀ n, (∑' j, q n j * (j : ℝ) ^ (k + 2)) ≤ B) :
    Summable (fun j => p j * (j : ℝ) ^ k) ∧
      Tendsto (fun n => ∑' j, q n j * (j : ℝ) ^ k) atTop
        (𝓝 (∑' j, p j * (j : ℝ) ^ k)) := by
  let d (j : ℕ) : ℝ := (if j = 0 then 1 else 0) + B * ((j : ℝ) ^ 2)⁻¹
  have hd : Summable d := by
    have hd₀ : Summable (fun j : ℕ => if j = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun j hj => by
        simp only [mem_singleton] at hj
        simp [hj]
    exact hd₀.add (((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left B)
  have hb (n j : ℕ) : 0 ≤ q n j * (j : ℝ) ^ k :=
    mul_nonneg (hq _ _) (pow_nonneg (by positivity) _)
  have hdom (n j : ℕ) : q n j * (j : ℝ) ^ k ≤ d j := by
    by_cases hj : j = 0
    · subst j
      unfold d
      have hzero : (0 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [ite_true, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), inv_zero,
        mul_zero, add_zero]
      exact (mul_le_of_le_one_right (hq _ _) hzero).trans (hq0 n)
    · have hpos : 0 < (j : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hj)
      have hh := ((hsum n).le_tsum j (fun i _ => mul_nonneg (hq _ _)
        (pow_nonneg (Nat.cast_nonneg i) _))).trans (hbound n)
      unfold d
      rw [ite_eq_right hj, zero_add, ← div_eq_mul_inv]
      apply (le_div_iff₀ hpos).2
      simpa only [pow_add, ← mul_assoc] using hh
  have hpoint (j : ℕ) : Tendsto (fun n => q n j * (j : ℝ) ^ k) atTop
      (𝓝 (p j * (j : ℝ) ^ k)) := (hlim j).mul_const _
  refine ⟨Summable.of_nonneg_of_le (fun j => ge_of_tendsto' (hpoint j) (fun n => hb n j))
    (fun j => le_of_tendsto' (hpoint j) (fun n => hdom n j)) hd, ?_⟩
  apply tendsto_tsum_of_dominated_convergence hd hpoint
  exact Eventually.of_forall fun n j => by
    rw [Real.norm_of_nonneg (hb n j)]
    exact hdom n j

end Rhone.MarkovChain
