/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Rational simplex gap certificates -/

@[expose] public section
namespace Rhone.Analysis.SimplexGap
open scoped BigOperators

abbrev InSimplex {n : ℕ} (x : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def accepted {n : ℕ} (x g : Fin n → ℚ) (upper budget : ℚ) : Bool :=
  decide (InSimplex x ∧ (∀ i, g i ≤ upper) ∧ upper - ∑ i, x i * g i ≤ budget)

theorem weighted_sum_le {n : ℕ} {y g : Fin n → ℚ} {upper : ℚ}
    (hy : InSimplex y) (hg : ∀ i, g i ≤ upper) :
    ∑ i, y i * g i ≤ upper := by
  calc
    ∑ i, y i * g i ≤ ∑ i, y i * upper :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hy.1 i)
    _ = (∑ i, y i) * upper := (Finset.sum_mul ..).symm
    _ = upper := by rw [hy.2, one_mul]

theorem accepted_direction_bound {n : ℕ} {x g y : Fin n → ℚ} {upper budget : ℚ}
    (h : accepted x g upper budget = true) (hy : InSimplex y) :
    ∑ i, (y i - x i) * g i ≤ budget := by
  simp only [accepted, decide_eq_true_eq] at h
  have hyb := weighted_sum_le hy h.2.1
  have heq : (∑ i, (y i - x i) * g i) =
      (∑ i, y i * g i) - ∑ i, x i * g i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  linarith [h.2.2]

theorem accepted_objective_bound {n : ℕ} {x g y : Fin n → ℚ} {upper budget : ℚ}
    (f : (Fin n → ℚ) → ℚ)
    (h : accepted x g upper budget = true) (hy : InSimplex y)
    (hsupport : f y - f x ≤ ∑ i, (y i - x i) * g i) :
    f y - f x ≤ budget :=
  hsupport.trans (accepted_direction_bound h hy)

end Rhone.Analysis.SimplexGap
