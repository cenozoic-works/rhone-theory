/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-! # The commutator of capped creation and annihilation operators -/

@[expose] public section

namespace Rhone.Coalescent

def cappedWeylLower (N : ℕ) (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  if h : (i : ℕ) < N then (((i : ℕ) + 1 : ℕ) : ℝ) * a ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩
  else 0

def cappedWeylRaise (N : ℕ) (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  if h : 0 < (i : ℕ) then a ⟨(i : ℕ) - 1, by omega⟩ else 0

private theorem cappedWeylLower_raise (N : ℕ) (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    cappedWeylLower N (cappedWeylRaise N a) i =
      if (i : ℕ) < N then (((i : ℕ) + 1 : ℕ) : ℝ) * a i else 0 := by
  by_cases hi : (i : ℕ) < N
  · rw [cappedWeylLower, dite_eq_left hi, ite_eq_left hi]
    simp only [cappedWeylRaise, Nat.succ_pos, ↓reduceDIte]
    rfl
  · simp [cappedWeylLower, hi]

private theorem cappedWeylRaise_lower (N : ℕ) (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    cappedWeylRaise N (cappedWeylLower N a) i =
      if 0 < (i : ℕ) then ((i : ℕ) : ℝ) * a i else 0 := by
  by_cases hi : 0 < (i : ℕ)
  · rw [cappedWeylRaise, dite_eq_left hi, ite_eq_left hi]
    have hiN : (i : ℕ) - 1 < N := by omega
    simp only [cappedWeylLower, hiN, ↓reduceDIte]
    have hs : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    have hidx : (⟨(i : ℕ) - 1 + 1, Nat.succ_lt_succ hiN⟩ : Fin (N + 1)) = i := Fin.ext hs
    rw [hidx, hs]
  · simp [cappedWeylRaise, hi]

theorem cappedWeyl_commutator (N : ℕ) (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    cappedWeylLower N (cappedWeylRaise N a) i - cappedWeylRaise N (cappedWeylLower N a) i =
      a i - if i = Fin.last N then ((N : ℝ) + 1) * a i else 0 := by
  rw [cappedWeylLower_raise, cappedWeylRaise_lower]
  by_cases hi : i = Fin.last N
  · subst i
    rw [Fin.val_last, ite_eq_right (Nat.lt_irrefl N), ite_eq_left rfl]
    by_cases hN : 0 < N
    · rw [ite_eq_left hN]
      ring
    · have hzero : N = 0 := by omega
      simp [hzero]
  · have hiN : (i : ℕ) < N := by
      apply Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      intro h
      apply hi
      apply Fin.ext
      exact h
    rw [ite_eq_left hiN, ite_eq_right hi]
    by_cases hp : 0 < (i : ℕ)
    · rw [ite_eq_left hp, Nat.cast_add, Nat.cast_one]
      ring
    · have hzero : (i : ℕ) = 0 := by omega
      simp [hzero]

theorem cappedWeyl_commutator_last (N : ℕ) (a : Fin (N + 1) → ℝ) :
    cappedWeylLower N (cappedWeylRaise N a) (Fin.last N) -
      cappedWeylRaise N (cappedWeylLower N a) (Fin.last N) = -(N : ℝ) * a (Fin.last N) := by
  rw [cappedWeyl_commutator, ite_eq_left rfl]
  ring

theorem matrix_commutator_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) : A * B - B * A ≠ 1 := by
  intro h
  have htrace := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_one] at htrace
  exact (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)) htrace.symm

end Rhone.Coalescent
