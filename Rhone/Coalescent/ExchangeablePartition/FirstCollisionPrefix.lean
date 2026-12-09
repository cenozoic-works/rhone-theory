/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The first collision at the last sample label -/

@[expose] public section

namespace Rhone.Coalescent

open Finset

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem injective_snoc_iff {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    Function.Injective f ↔
      Function.Injective (f ∘ Fin.castSucc) ∧
        ∀ i : Fin n, f i.castSucc ≠ f (Fin.last n) := by
  constructor
  · intro h
    constructor
    · exact h.comp (Fin.castSucc_injective n)
    · intro i hi
      exact Fin.castSucc_ne_last i (h hi)
  · rintro ⟨hp, hlast⟩ i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => exact (hlast j hij.symm).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (hlast i hij).elim
      | cast j => exact congrArg Fin.castSucc (hp hij)

open scoped Classical in
/-- Source: mohle_sagitov2001, p. 1556. -/
theorem injective_prefix_indicator_eq {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    (if Function.Injective (f ∘ Fin.castSucc) then (1 : ℝ) else 0) =
      (if Function.Injective f then 1 else 0) +
        ∑ i : Fin n, if Function.Injective (f ∘ Fin.castSucc) ∧
          f i.castSucc = f (Fin.last n) then 1 else 0 := by
  classical
  by_cases hp : Function.Injective (f ∘ Fin.castSucc)
  · by_cases hc : ∃ i : Fin n, f i.castSucc = f (Fin.last n)
    · obtain ⟨i, hi⟩ := hc
      have hf : ¬ Function.Injective f := fun h => (injective_snoc_iff f |>.mp h).2 i hi
      have hu (j : Fin n) : f j.castSucc = f (Fin.last n) ↔ j = i := by
        constructor
        · exact fun hj => hp (hj.trans hi.symm)
        · rintro rfl
          exact hi
      have hsum : (∑ j : Fin n, if Function.Injective (f ∘ Fin.castSucc) ∧
          f j.castSucc = f (Fin.last n) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [hp, hi]
        · intro j _ hji
          simp [(hu j).not.mpr hji]
        · simp
      have hyes : (if Function.Injective (f ∘ Fin.castSucc) then (1 : ℝ) else 0) = 1 := by
        simp [hp]
      have hno : (if Function.Injective f then (1 : ℝ) else 0) = 0 := by
        simp [hf]
      rw [hyes, hno, zero_add]
      exact hsum.symm
    · have hf : Function.Injective f :=
        (injective_snoc_iff f).2 ⟨hp, fun i hi => hc ⟨i, hi⟩⟩
      have hne (i : Fin n) : f i.castSucc ≠ f (Fin.last n) := fun hi => hc ⟨i, hi⟩
      simp [hp, hf, hne]
  · have hf : ¬ Function.Injective f := fun h => hp ((injective_snoc_iff f).1 h).1
    simp [hp, hf]

open scoped Classical in
/-- Source: mohle_sagitov2001, p. 1556. -/
theorem injective_prefix_weight_sum {α : Type*} [Fintype α] {n : ℕ}
    (w : (Fin (n + 1) → α) → ℝ) :
    (∑ f, w f * (if Function.Injective (f ∘ Fin.castSucc) then 1 else 0)) =
      (∑ f, w f * (if Function.Injective f then 1 else 0)) +
        ∑ i : Fin n, ∑ f, w f * (if Function.Injective (f ∘ Fin.castSucc) ∧
          f i.castSucc = f (Fin.last n) then 1 else 0) := by
  classical
  simp_rw [injective_prefix_indicator_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end Rhone.Coalescent
