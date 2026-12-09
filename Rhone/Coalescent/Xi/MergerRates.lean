/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/XiRates.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.MergerShape <-
    Descent.Coalescent.MergerShape, Rhone.Coalescent.ExchangeablePartition.IsShape <-
    Descent.Coalescent.IsShape, Rhone.Coalescent.ExchangeablePartition.shapeDrop <-
    Descent.Coalescent.shapeDrop, Rhone.Coalescent.ExchangeablePartition.shapeDrop_zero <-
    Descent.Coalescent.shapeDrop_zero, Rhone.Coalescent.ExchangeablePartition.shapeDrop_cons <-
    Descent.Coalescent.shapeDrop_cons, Rhone.Coalescent.ExchangeablePartition.IsLambdaShape <-
    Descent.Coalescent.IsLambdaShape, Rhone.Coalescent.ExchangeablePartition.IsKingmanShape <-
    Descent.Coalescent.IsKingmanShape,
    Rhone.Coalescent.ExchangeablePartition.IsKingmanShape.isLambdaShape <-
    Descent.Coalescent.IsKingmanShape.isLambdaShape,
    Rhone.Coalescent.ExchangeablePartition.IsLambdaShape.isShape <-
    Descent.Coalescent.IsLambdaShape.isShape,
    Rhone.Coalescent.ExchangeablePartition.isKingmanShape_pair <-
    Descent.Coalescent.isKingmanShape_pair,
    Rhone.Coalescent.ExchangeablePartition.isLambdaShape_singleton <-
    Descent.Coalescent.isLambdaShape_singleton,
    Rhone.Coalescent.ExchangeablePartition.shapeDrop_lambda <- Descent.Coalescent.shapeDrop_lambda,
    Rhone.Coalescent.ExchangeablePartition.shapeDrop_kingman <-
    Descent.Coalescent.shapeDrop_kingman, Rhone.Coalescent.ExchangeablePartition.shapeDrop_pair <-
    Descent.Coalescent.shapeDrop_pair, Rhone.Coalescent.ExchangeablePartition.shapeDrop_add <-
    Descent.Coalescent.shapeDrop_add,
    Rhone.Coalescent.ExchangeablePartition.shapeDrop_eq_zero_of_empty <-
    Descent.Coalescent.shapeDrop_eq_zero_of_empty,
    Rhone.Coalescent.ExchangeablePartition.shapeDrop_pos <- Descent.Coalescent.shapeDrop_pos,
    Rhone.Coalescent.ExchangeablePartition.blocks_mergeSet_add_shapeDrop <-
    Descent.Coalescent.blocks_mergeSet_add_shapeDrop,
    Rhone.Coalescent.ExchangeablePartition.blocks_mergeSet_lt_of_isLambdaShape <-
    Descent.Coalescent.blocks_mergeSet_lt_of_isLambdaShape
  changes: Selected declarations; renamed namespace; ported from Lean v4.24.0; reduced imports;
    Mathlib API names updated; citing docstrings.
-/
module

public import Rhone.Coalescent.Xi.Merger

/-! # Shapes of simultaneous mergers -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.MergerShape”.
-/
abbrev MergerShape := Multiset ℕ

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.IsShape”. -/
def IsShape (s : MergerShape) : Prop := ∀ k ∈ s, 2 ≤ k

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop”. -/
def shapeDrop (s : MergerShape) : ℕ := (s.map fun k ↦ k - 1).sum

/--
Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_zero”. -/
@[simp] theorem shapeDrop_zero : shapeDrop 0 = 0 := rfl

/--
Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_cons”. -/
theorem shapeDrop_cons (k : ℕ) (s : MergerShape) :
    shapeDrop (k ::ₘ s) = (k - 1) + shapeDrop s := by
  unfold shapeDrop
  rw [Multiset.map_cons, Multiset.sum_cons]

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.IsLambdaShape”.
-/
def IsLambdaShape (s : MergerShape) : Prop := ∃ k, 2 ≤ k ∧ s = {k}

/--
Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.IsKingmanShape”. -/
def IsKingmanShape (s : MergerShape) : Prop := s = {2}

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.IsKingmanShape.isLambdaShape”. -/
theorem IsKingmanShape.isLambdaShape {s : MergerShape} (h : IsKingmanShape s) :
    IsLambdaShape s := ⟨2, le_refl 2, h⟩

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.IsLambdaShape.isShape”. -/
theorem IsLambdaShape.isShape {s : MergerShape} (h : IsLambdaShape s) : IsShape s := by
  obtain ⟨k, hk, rfl⟩ := h
  intro j hj
  rw [Multiset.mem_singleton] at hj
  rw [hj]
  exact hk

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.isKingmanShape_pair”. -/
theorem isKingmanShape_pair : IsKingmanShape ({2} : MergerShape) := rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.isLambdaShape_singleton”. -/
theorem isLambdaShape_singleton {k : ℕ} (hk : 2 ≤ k) : IsLambdaShape ({k} : MergerShape) :=
  ⟨k, hk, rfl⟩

/--
Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_lambda”.
-/
theorem shapeDrop_lambda {s : MergerShape} {k : ℕ} (h : s = {k}) : shapeDrop s = k - 1 := by
  rw [h]
  unfold shapeDrop
  simp

/--
Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_kingman”.
-/
theorem shapeDrop_kingman {s : MergerShape} (h : IsKingmanShape s) : shapeDrop s = 1 := by
  rw [shapeDrop_lambda h]

/--
Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_pair”. -/
theorem shapeDrop_pair : shapeDrop ({2} : MergerShape) = 1 :=
  shapeDrop_kingman isKingmanShape_pair

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_add”.
-/
theorem shapeDrop_add (s t : MergerShape) : shapeDrop (s + t) = shapeDrop s + shapeDrop t := by
  unfold shapeDrop
  rw [Multiset.map_add, Multiset.sum_add]

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.shapeDrop_eq_zero_of_empty”. -/
theorem shapeDrop_eq_zero_of_empty {s : MergerShape} (h : s = 0) : shapeDrop s = 0 := by
  rw [h, shapeDrop_zero]

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean: Descent.Coalescent.shapeDrop_pos”.
-/
theorem shapeDrop_pos {s : MergerShape} (hs : IsShape s) (hne : s ≠ 0) : 0 < shapeDrop s := by
  obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
  have hk2 : 2 ≤ k := hs k hk
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [shapeDrop_cons]
  omega

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.blocks_mergeSet_add_shapeDrop”. -/
theorem blocks_mergeSet_add_shapeDrop {n : ℕ} (ξ : ER n) {S : Finset (Quotient ξ)}
    {a : Quotient ξ} (ha : a ∈ S) :
    blocks (mergeSet ξ S a) + shapeDrop ({S.card} : MergerShape) = blocks ξ := by
  have hd : shapeDrop ({S.card} : MergerShape) = S.card - 1 := shapeDrop_lambda rfl
  rw [hd]
  exact blocks_mergeSet ξ ha

/-- Source: sauers2026_descent, “Descent/Coalescent/XiRates.lean:
Descent.Coalescent.blocks_mergeSet_lt_of_isLambdaShape”. -/
theorem blocks_mergeSet_lt_of_isLambdaShape {n : ℕ} (ξ : ER n) {S : Finset (Quotient ξ)}
    {a : Quotient ξ} (ha : a ∈ S) (hS : IsLambdaShape ({S.card} : MergerShape)) :
    blocks (mergeSet ξ S a) < blocks ξ := by
  have hdrop : 0 < shapeDrop ({S.card} : MergerShape) :=
    shapeDrop_pos hS.isShape (by simp)
  have hadd := blocks_mergeSet_add_shapeDrop ξ ha
  omega

end Rhone.Coalescent.ExchangeablePartition
