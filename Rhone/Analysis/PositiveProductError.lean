/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Analysis.RoundingError

/-! # Gamma bounds for nonnegative products under an explicit local relative rounding model -/

@[expose] public section
noncomputable section
namespace Rhone.Analysis.RoundingError
open Finset

theorem positive_product_relative (n : Nat) (a rounded : Nat → Real) {u : Real}
    (hu : 0 ≤ u) (hn : (n : Real) * u < 1) (hz : rounded 0 = 1)
    (ha : ∀ i, i < n → 0 ≤ a i)
    (hround : ∀ k, k < n →
      |rounded (k + 1) - rounded k * a k| ≤ u * |rounded k * a k|) :
    |rounded n - ∏ i ∈ range n, a i| ≤ gamma n u * ∏ i ∈ range n, a i := by
  let exactProduct := fun k => ∏ i ∈ range k, a i
  let error := fun k => |rounded k - exactProduct k|
  have hnonneg : ∀ k, k ≤ n → 0 ≤ exactProduct k := by
    intro k hk
    exact prod_nonneg (fun i hi => ha i (lt_of_lt_of_le (mem_range.mp hi) hk))
  have hall : ∀ k, k ≤ n → error k ≤ budget k u 1 0 * exactProduct k := by
    intro k
    induction k with
    | zero => exact fun _ => by simp [error, exactProduct, hz, budget]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hp := ih (by omega)
      have hq := hnonneg k (by omega)
      have ha' := ha k hk'
      have hcomputed : |rounded k| ≤ error k + exactProduct k := by
        simpa only [sub_zero, abs_of_nonneg hq, error] using
          abs_sub_le (rounded k) (exactProduct k) 0
      have hproductError : |rounded k * a k - exactProduct (k + 1)| = error k * a k := by
        have heq : rounded k * a k - exactProduct (k + 1) =
            (rounded k - exactProduct k) * a k := by
          simp only [exactProduct, prod_range_succ]
          ring
        rw [heq, abs_mul, abs_of_nonneg ha']
      have hinput : |rounded k * a k| ≤ (error k + exactProduct k) * a k := by
        rw [abs_mul, abs_of_nonneg ha']
        exact mul_le_mul_of_nonneg_right hcomputed ha'
      have htriangle := abs_sub_le (rounded (k + 1)) (rounded k * a k)
        (exactProduct (k + 1))
      rw [hproductError] at htriangle
      have hlocal := hround k hk'
      have hinputMul := mul_le_mul_of_nonneg_left hinput hu
      have herror : error (k + 1) ≤ ((1 + u) * error k + u * exactProduct k) * a k := by
        dsimp only [error] at htriangle ⊢
        nlinarith
      have hku : ((k + 1 : Nat) : Real) * u < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu) hn
      have hbudget := budget_step k hu (by norm_num : (0 : Real) ≤ 1)
        (le_refl 0) hku
      have hscaled := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hq ha')
      have hpScaled := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ (1 + u) * a k by positivity)
      have heq : exactProduct (k + 1) = exactProduct k * a k := by
        simp only [exactProduct, prod_range_succ]
      change error (k + 1) ≤ _
      rw [heq]
      nlinarith
  have h := hall n le_rfl
  simpa [error, exactProduct, budget_eq] using h

end Rhone.Analysis.RoundingError
