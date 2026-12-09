/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Integer alias certificates and their finite output laws -/

@[expose] public section
open Finset
namespace Rhone.Computation.AliasSampler

def outputMass {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (j : Fin n) : ℕ :=
  ∑ i, ((if i = j then threshold i else 0) +
    (if alternative i = j then total - threshold i else 0))

def check {n : ℕ} (total : ℕ) (weights threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) : Bool :=
  decide (0 < n ∧ 0 < total ∧ (∀ i, threshold i ≤ total) ∧
    (∑ i, weights i) = total ∧ ∀ j, outputMass total threshold alternative j = n * weights j)

def columnLaw {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (j : Fin n) : ℚ :=
  (∑ i, ((if i = j then (threshold i : ℚ) / total else 0) +
    (if alternative i = j then 1 - (threshold i : ℚ) / total else 0))) / n

theorem columnLaw_eq_mass {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (htotal : 0 < total)
    (hbound : ∀ i, threshold i ≤ total) (j : Fin n) :
    columnLaw total threshold alternative j =
      (outputMass total threshold alternative j : ℚ) / ((n : ℚ) * total) := by
  have ht : (total : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt htotal
  have hsum : (∑ i : Fin n, ((if i = j then (threshold i : ℚ) / total else 0) +
      (if alternative i = j then 1 - (threshold i : ℚ) / total else 0))) =
      (outputMass total threshold alternative j : ℚ) / total := by
    unfold outputMass
    rw [Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = j <;> by_cases ha : alternative i = j <;>
      simp_all [Nat.cast_sub (hbound i)]
    field_simp [ht]
  unfold columnLaw
  rw [hsum, div_div]
  congr 1
  ring

theorem outputMass_total {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (hbound : ∀ i, threshold i ≤ total) :
    ∑ j, outputMass total threshold alternative j = n * total := by
  unfold outputMass
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin n, total := by
      apply sum_congr rfl
      intro i _
      simp [sum_add_distrib, Nat.add_sub_of_le (hbound i)]
    _ = _ := by simp

theorem check_output_law {n : ℕ} (total : ℕ) (weights threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (h : check total weights threshold alternative = true)
    (j : Fin n) :
    (outputMass total threshold alternative j : ℚ) / ((n : ℚ) * total) =
      (weights j : ℚ) / total := by
  have hc : 0 < n ∧ 0 < total ∧ (∀ i, threshold i ≤ total) ∧
      (∑ i, weights i) = total ∧ ∀ j, outputMass total threshold alternative j = n * weights j := by
    simpa [check] using h
  rw [hc.2.2.2.2 j]
  push_cast
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc.1
  have ht : (total : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc.2.1
  field_simp [hn, ht]

theorem check_column_law {n : ℕ} (total : ℕ) (weights threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (h : check total weights threshold alternative = true)
    (j : Fin n) :
    columnLaw total threshold alternative j = (weights j : ℚ) / total := by
  have hc : 0 < n ∧ 0 < total ∧ (∀ i, threshold i ≤ total) ∧
      (∑ i, weights i) = total ∧ ∀ j, outputMass total threshold alternative j = n * weights j := by
    simpa [check] using h
  rw [columnLaw_eq_mass total threshold alternative hc.2.1 hc.2.2.1 j]
  exact check_output_law total weights threshold alternative h j

theorem columnLaw_nonneg {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (htotal : 0 < total)
    (hbound : ∀ i, threshold i ≤ total) (j : Fin n) :
    0 ≤ columnLaw total threshold alternative j := by
  rw [columnLaw_eq_mass total threshold alternative htotal hbound j]
  positivity

theorem columnLaw_total {n : ℕ} (hn : 0 < n) (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (htotal : 0 < total)
    (hbound : ∀ i, threshold i ≤ total) :
    ∑ j, columnLaw total threshold alternative j = 1 := by
  simp_rw [columnLaw_eq_mass total threshold alternative htotal hbound]
  rw [← sum_div, ← Nat.cast_sum, outputMass_total total threshold alternative hbound]
  push_cast
  apply div_self
  positivity

end Rhone.Computation.AliasSampler
