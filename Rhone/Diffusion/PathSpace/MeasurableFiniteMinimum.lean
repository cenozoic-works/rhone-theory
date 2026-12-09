/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Measurable minimizers of finitely many real costs. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set

set_option linter.unusedFintypeInType false in
theorem exists_measurable_finite_cost_minimizer
    {A S : Type*} [MeasurableSpace A] [MeasurableSpace S] [Fintype S] [Nonempty S]
    (cost : A → S → ℝ) (hCost : ∀ s, Measurable (fun a => cost a s)) :
    ∃ z : A → S, Measurable z ∧ ∀ a s, cost a (z a) ≤ cost a s := by
  classical
  let e := Fintype.equivFin S
  let pick : ℕ → S := fun n => if hn : n < Fintype.card S then
    e.symm ⟨n,hn⟩ else Classical.choice (inferInstance : Nonempty S)
  have hPick (s : S) : pick (e s) = s := by
    dsimp only [pick]
    rw [dite_eq_left (e s).isLt]
    exact e.symm_apply_apply s
  let predicate : A → ℕ → Prop := fun a n => ∀ s, cost a (pick n) ≤ cost a s
  have hExists (a : A) : ∃ n, predicate a n := by
    obtain ⟨s,hs⟩ := Finite.exists_min (cost a)
    refine ⟨e s,?_⟩
    dsimp only [predicate]
    rw [hPick]
    exact hs
  have hPredicate (n : ℕ) : MeasurableSet {a | predicate a n} := by
    simp only [predicate,ofPred_forall]
    exact MeasurableSet.iInter fun s => measurableSet_le (hCost (pick n)) (hCost s)
  have hIndex : Measurable (fun a => Nat.find (hExists a)) := measurable_find hExists hPredicate
  refine ⟨fun a => pick (Nat.find (hExists a)),(measurable_from_nat (f := pick)).comp hIndex,?_⟩
  intro a
  exact Nat.find_spec (hExists a)

end Rhone.Diffusion
