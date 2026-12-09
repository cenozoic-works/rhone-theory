/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Semigroup

/-! # Detailed balance on the live states of an absorbing extension -/

@[expose] public section

namespace Rhone.MarkovChain

open NormedSpace

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem matrix_power_none_some_eq_zero (A : Matrix (Option S) (Option S) ℝ)
    (hA : ∀ i, A none i = 0) (k : ℕ) (j : S) : (A ^ k) none (some j) = 0 := by
  cases k with
  | zero => simp
  | succ k => simp [pow_succ', Matrix.mul_apply, hA]

theorem matrix_power_live_detailedBalance (A : Matrix (Option S) (Option S) ℝ)
    (w : S → ℝ) (hA : ∀ i, A none i = 0)
    (h : ∀ i j, w i * A (some i) (some j) = w j * A (some j) (some i))
    (k : ℕ) (i j : S) :
    w i * (A ^ k) (some i) (some j) = w j * (A ^ k) (some j) (some i) := by
  induction k generalizing i j with
  | zero =>
    by_cases hEq : i = j
    · subst j; rfl
    · simp [hEq, Ne.symm hEq]
  | succ k ih =>
    have hL : A ^ (k + 1) = A * A ^ k := pow_succ' _ _
    have hR : A ^ (k + 1) = A ^ k * A := pow_succ _ _
    conv_lhs => rw [hL]
    conv_rhs => rw [hR]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_option]
    simp only [matrix_power_none_some_eq_zero A hA k j, hA, mul_zero, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    calc
      _ = (w i * A (some i) (some q)) * (A ^ k) (some q) (some j) := by ring
      _ = (w q * (A ^ k) (some q) (some j)) * A (some q) (some i) := by rw [h]; ring
      _ = _ := by rw [ih]; ring

open scoped Matrix.Norms.Operator in
theorem RateChain.semigroup_live_detailedBalance (R : RateChain (Option S))
    (w : S → ℝ) (hA : ∀ i, R.Q none i = 0)
    (h : ∀ i j, w i * R.Q (some i) (some j) = w j * R.Q (some j) (some i))
    (t : ℝ) (i j : S) :
    w i * R.semigroup t (some i) (some j) = w j * R.semigroup t (some j) (some i) := by
  let A := t • R.Q
  have h₀ (k : Option S) : A none k = 0 := by simp [A, hA]
  have h₁ (i j : S) : w i * A (some i) (some j) = w j * A (some j) (some i) := by
    simpa [A, Matrix.smul_apply, smul_eq_mul, mul_left_comm] using congrArg (t * ·) (h i j)
  have hSeries (i j : S) := ((LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ (some i) (some j))).hasSum
      (exp_series_hasSum_exp' (𝕂 := ℝ) A)).mul_left (w i)
  apply (hSeries i j).unique
  refine (hSeries j i).congr_fun fun k => ?_
  change w i * ((k.factorial : ℝ)⁻¹ * (A ^ k) (some i) (some j)) =
    w j * ((k.factorial : ℝ)⁻¹ * (A ^ k) (some j) (some i))
  rw [mul_left_comm (w i), mul_left_comm (w j),
    matrix_power_live_detailedBalance A w h₀ h₁]

end Rhone.MarkovChain
