/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.LinearCert
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-! # Exact finite-list matrix arithmetic and rational residual certificate soundness -/

@[expose] public section
namespace Rhone.Computation.LinearCert
open Matrix

theorem matrixFromArray_iff (m n : Nat) (data : Array Rat) (A : Mat m n) :
    matrixFromArray m n data = some A ↔
      data.size = m * n ∧ A = fun i j => data.getD (i.val * n + j.val) 0 := by
  by_cases h : data.size = m * n <;> simp [matrixFromArray, h, eq_comm]

theorem vectorFromArray_iff (n : Nat) (data : Array Rat) (x : Vector n) :
    vectorFromArray n data = some x ↔
      data.size = n ∧ x = fun i => data.getD i.val 0 := by
  by_cases h : data.size = n <;> simp [vectorFromArray, h, eq_comm]

theorem rowMajor_index_lt {m n : Nat} (i : Fin m) (j : Fin n) :
    i.val * n + j.val < m * n := by
  calc
    i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
    _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)

theorem allFin_iff {n : Nat} (p : Fin n → Bool) :
    allFin p = true ↔ ∀ i, p i = true := by
  simp [allFin, List.all_eq_true]

theorem dot_eq {n : Nat} (a b : Vector n) : dot a b = a ⬝ᵥ b := by
  exact Fin.sum_ofFn _

theorem mulVec_eq {m n : Nat} (A : Matrix (Fin m) (Fin n) Rat) (x : Vector n) :
    mulVec A x = A *ᵥ x := by
  funext i
  exact dot_eq _ _

theorem mul_eq {m n k : Nat} (A : Matrix (Fin m) (Fin n) Rat)
    (B : Matrix (Fin n) (Fin k) Rat) : mul A B = A * B := by
  funext i j
  exact dot_eq _ _

theorem checkIdentity_iff {n : Nat} (A : Matrix (Fin n) (Fin n) Rat) :
    checkIdentity A = true ↔ A = 1 := by
  simp only [checkIdentity, allFin_iff, decide_eq_true_eq]
  constructor
  · intro h
    funext i j
    simpa [Matrix.one_apply] using h i j
  · intro h i j
    simp [h, Matrix.one_apply]

theorem checkLeftInverse_iff {n : Nat} (A B : Matrix (Fin n) (Fin n) Rat) :
    checkLeftInverse A B = true ↔ B * A = 1 := by
  change checkIdentity (mul B A) = true ↔ B * A = 1
  have hidentity := checkIdentity_iff (Matrix.of (mul B A))
  have hmul : Matrix.of (mul B A) = B * A := mul_eq B A
  constructor
  · intro h
    exact hmul.symm.trans (hidentity.mp h)
  · intro h
    exact hidentity.mpr (hmul.trans h)

theorem checkResidual_iff {n : Nat} (A : Matrix (Fin n) (Fin n) Rat) (b x : Vector n) :
    checkResidual A b x = true ↔ A *ᵥ x = b := by
  simp only [checkResidual, allFin_iff, decide_eq_true_eq, mulVec_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem left_inverse_injective {n : Nat} {A B : Matrix (Fin n) (Fin n) Rat} (hleft : B * A = 1) :
    Function.Injective (fun x : Vector n => A *ᵥ x) := by
  intro x y h
  have hB := congrArg (fun v => B *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using hB

theorem checkExact_solution {n : Nat} {A B : Matrix (Fin n) (Fin n) Rat} {b x : Vector n}
    (hcheck : checkExact A B b x = true) : A *ᵥ x = b := by
  change (checkLeftInverse A B && checkResidual A b x) = true at hcheck
  exact (checkResidual_iff A b x).mp (Bool.and_eq_true_iff.mp hcheck).2

theorem checkExact_unique {n : Nat} {A B : Matrix (Fin n) (Fin n) Rat} {b x y : Vector n}
    (hcheck : checkExact A B b x = true) (hy : A *ᵥ y = b) : y = x := by
  have hleft := (checkLeftInverse_iff A B).mp (Bool.and_eq_true_iff.mp hcheck).1
  apply left_inverse_injective hleft
  change A *ᵥ y = A *ᵥ x
  rw [hy, checkExact_solution hcheck]

end Rhone.Computation.LinearCert
