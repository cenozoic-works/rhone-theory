/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # Finite geometric serial covariance sums. -/

@[expose] public section
namespace Rhone.Diffusion
open scoped BigOperators

theorem sum_geometric_natDist_eq
    (n : ℕ) (r : ℝ) (hr : r ≠ 1) :
    (∑ i : Fin n, ∑ j : Fin n, r ^ Nat.dist (i : ℕ) (j : ℕ)) =
      (n : ℝ) * (1 + r) / (1 - r) -
        2 * r * (1 - r ^ n) / (1 - r) ^ 2 := by
  have hnz : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : (∑ i : Fin n, r ^ ((i : ℕ) + 1)) =
        r * (1 - r ^ n) / (1 - r) := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range, geom_sum_eq hr]
      field_simp
      ring
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      Nat.dist_zero_left, Nat.dist_zero_right, Nat.dist_succ_succ, pow_zero]
    rw [Finset.sum_add_distrib, hrow, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

end Rhone.Diffusion
