/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FinChain
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite-chain tracking of a deterministic iteration -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Finset

variable {X E : Type*} [Fintype X] [DecidableEq X]

private theorem expectN_const_add_mul (C : FinChain X) (n : ℕ) (f : X → ℝ)
    (a b : ℝ) (x : X) :
    C.expectN n (fun y => a + b * f y) x = a + b * C.expectN n f x := by
  simp only [FinChain.expectN_apply, mul_add, sum_add_distrib, ← sum_mul, C.stepN_row_sum,
    one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem expectN_iteration_tracking_le (C : FinChain X)
    (F : X → E) (D : E → E) (d : E → E → ℝ)
    (hrefl : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (L η : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, d (D x) (D y) ≤ L * d x y)
    (hη : ∀ x, C.expect (fun y => d (F y) (D (F x))) x ≤ η) (t : ℕ) (x : X) :
    C.expectN t (fun y => d (F y) ((D^[t]) (F x))) x ≤ η * ∑ j ∈ range t, L ^ j := by
  induction t with
  | zero => simp [hrefl]
  | succ t ih =>
    let q := (D^[t]) (F x)
    have hstep (y : X) : C.expect (fun z => d (F z) (D q)) y ≤ η + L * d (F y) q := by
      rw [FinChain.expect_apply]
      calc
        _ ≤ ∑ z, C.P y z * (d (F z) (D (F y)) + L * d (F y) q) := sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left
            ((htri (F z) (D (F y)) (D q)).trans (add_le_add le_rfl (hlip (F y) q)))
            (C.nonneg y z)
        _ = C.expect (fun z => d (F z) (D (F y))) y + L * d (F y) q := by
          simp only [FinChain.expect_apply, mul_add, sum_add_distrib, ← sum_mul,
            C.row_sum, one_mul]
        _ ≤ _ := add_le_add (hη y) le_rfl
    rw [FinChain.expectN_succ', Function.iterate_succ_apply']
    calc
      _ ≤ C.expectN t (fun y => η + L * d (F y) q) x := C.expectN_mono _ hstep _
      _ = η + L * C.expectN t (fun y => d (F y) q) x :=
        expectN_const_add_mul C t _ _ _ _
      _ ≤ η + L * (η * ∑ j ∈ range t, L ^ j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hL)
      _ = _ := by
        rw [sum_range_succ', pow_zero]
        simp_rw [pow_succ']
        rw [← mul_sum]
        ring

private theorem stationary_expectN (C : FinChain X) (π : X → ℝ)
    (hπ : ∀ y, ∑ x, π x * C.P x y = π y) (f : X → ℝ) (t : ℕ) :
    ∑ x, π x * C.expectN t f x = ∑ x, π x * f x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih, FinChain.expectN_succ]
    simp only [FinChain.expect_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← hπ y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq X] in
theorem stationary_iteration_tracking_le (C : FinChain X)
    (π : X → ℝ) (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : ∀ y, ∑ x, π x * C.P x y = π y)
    (F : X → E) (D : E → E) (d : E → E → ℝ)
    (hrefl : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (L η : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, d (D x) (D y) ≤ L * d x y)
    (hη : ∀ x, C.expect (fun y => d (F y) (D (F x))) x ≤ η)
    (t : ℕ) (a : E) (B : ℝ) (hclose : ∀ x, d ((D^[t]) (F x)) a ≤ B) :
    ∑ x, π x * d (F x) a ≤ η * (∑ j ∈ range t, L ^ j) + B := by
  classical
  rw [← stationary_expectN C π hπ (fun x => d (F x) a) t]
  calc
    _ ≤ ∑ x, π x * (η * (∑ j ∈ range t, L ^ j) + B) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hπ₀ x)
      calc
        _ ≤ C.expectN t (fun y => B + 1 * d (F y) ((D^[t]) (F x))) x := by
          apply C.expectN_mono
          intro y
          have h := (htri (F y) ((D^[t]) (F x)) a).trans (add_le_add le_rfl (hclose x))
          linarith
        _ = B + C.expectN t (fun y => d (F y) ((D^[t]) (F x))) x := by
          rw [expectN_const_add_mul, one_mul]
        _ ≤ _ := by
          have h := expectN_iteration_tracking_le C F D d hrefl htri L η hL hlip hη t x
          linarith
    _ = _ := by rw [← sum_mul, hπsum, one_mul]

end Rhone.MarkovChain.FinChain
