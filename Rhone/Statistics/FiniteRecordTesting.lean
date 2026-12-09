/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteRecordLikelihood
public import Rhone.Statistics.DependenceBudget.Transfer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-! # Finite record likelihoods in the finite testing interface -/

@[expose] public section

open scoped BigOperators
namespace Rhone.Statistics.FiniteRecordTesting

open Rhone.Probability.FiniteRecordLikelihood
open Rhone.Statistics.DependenceBudget

private theorem sum_get_eq_map_sum {α M : Type*} [AddCommMonoid M]
    (xs : List α) (f : α → M) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  calc
    _ = (List.ofFn (fun i : Fin xs.length => xs.get i)).map f :=
      List.map_ofFn.symm
    _ = _ := by simp

noncomputable def ratLaw {X : Type*} [Fintype X] (mass : X → Rat)
    (h0 : ∀ x, 0 ≤ mass x) (h1 : ∑ x, mass x = 1) : Law X where
  mass x := mass x
  nonneg x := Rat.cast_nonneg.mpr (h0 x)
  total := by
    rw [← Rat.cast_sum, h1, Rat.cast_one]

noncomputable def recordLaw {Outcome : Type} (stages : List (Stage Outcome))
    (history : List Outcome) (h0 : ∀ stage ∈ stages, Nonnegative stage)
    (h1 : ∀ stage ∈ stages, Normalized stage) : Law (Fin (records stages).length) :=
  ratLaw (fun i => likelihood history stages ((records stages).get i))
    (fun i => likelihood_nonnegative stages h0 history ((records stages).get i))
    (by rw [sum_get_eq_map_sum]; exact sum_likelihood_eq_one stages h1 history)

theorem readoutRejection_recordLaw {Outcome Y : Type} [Fintype Y]
    (stages : List (Stage Outcome)) (history : List Outcome)
    (h0 : ∀ stage ∈ stages, Nonnegative stage) (h1 : ∀ stage ∈ stages, Normalized stage)
    (kernel : List Outcome → Y → Rat)
    (hK0 : ∀ xs y, 0 ≤ kernel xs y) (hK1 : ∀ xs, ∑ y, kernel xs y = 1)
    (φ : Y → ℝ) :
    readoutRejection (recordLaw stages history h0 h1)
      (fun i => ratLaw (kernel ((records stages).get i)) (hK0 _) (hK1 _)) φ =
      ∑ y, (stochasticObservationMass (records stages) (likelihood history stages) kernel y : ℝ) *
        φ y := by
  unfold readoutRejection
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg (fun mass : ℝ => mass * φ y)
  simp only [recordLaw, ratLaw, stochasticObservationMass, eventMass,
    List.filter_true, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul]
  exact sum_get_eq_map_sum (records stages)
    (fun xs => (likelihood history stages xs : ℝ) * (kernel xs y : ℝ))

end Rhone.Statistics.FiniteRecordTesting
