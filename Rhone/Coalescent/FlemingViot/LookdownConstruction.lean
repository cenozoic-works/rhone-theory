/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/Lookdown.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.lookdownApply <-
    Descent.Coalescent.lookdownApply, Rhone.Coalescent.ExchangeablePartition.lookdownApply_self <-
    Descent.Coalescent.lookdownApply_self,
    Rhone.Coalescent.ExchangeablePartition.lookdownApply_of_ne <-
    Descent.Coalescent.lookdownApply_of_ne,
    Rhone.Coalescent.ExchangeablePartition.restrict_lookdownApply <-
    Descent.Coalescent.restrict_lookdownApply,
    Rhone.Coalescent.ExchangeablePartition.restrict_lookdownApply_of_le <-
    Descent.Coalescent.restrict_lookdownApply_of_le,
    Rhone.Coalescent.ExchangeablePartition.restrict_ker_lookdown <-
    Descent.Coalescent.restrict_ker_lookdown,
    Rhone.Coalescent.ExchangeablePartition.lookdown_consistent <-
    Descent.Coalescent.lookdown_consistent
  changes: Ported from Lean v4.24.0; renamed namespace; source statements preserved.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.InfinitePartitions
public import Mathlib.Tactic

/-! # Finite lookdown operations and restriction -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: lookdownApply”. -/
def lookdownApply {n : ℕ} {α : Type*} (i j : Fin n) (c : Fin n → α) : Fin n → α :=
  fun l ↦ if l = j then c i else c l

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: lookdownApply_self”. -/
@[simp] theorem lookdownApply_self {n : ℕ} {α : Type*} (i j : Fin n) (c : Fin n → α) :
    lookdownApply i j c j = c i := by
  unfold lookdownApply
  simp

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: lookdownApply_of_ne”. -/
theorem lookdownApply_of_ne {n : ℕ} {α : Type*} (i j : Fin n) (c : Fin n → α) {l : Fin n}
    (h : l ≠ j) : lookdownApply i j c l = c l := by
  unfold lookdownApply
  simp [h]

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: restrict_lookdownApply”. -/
theorem restrict_lookdownApply {m n : ℕ} (h : m ≤ n) {α : Type*} (i j : Fin n)
    (c : Fin n → α) (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    (lookdownApply i j c) ∘ Fin.castLE h
      = lookdownApply (⟨i, hi⟩ : Fin m) ⟨j, hj⟩ (c ∘ Fin.castLE h) := by
  funext l
  unfold lookdownApply
  by_cases hl : l = (⟨j, hj⟩ : Fin m)
  · have hcast : Fin.castLE h l = j := by
      apply Fin.ext
      simp [hl]
    simp [hl]
  · have hcast : Fin.castLE h l ≠ j := by
      intro hc
      apply hl
      apply Fin.ext
      have : (l : ℕ) = (j : ℕ) := by
        have := congrArg (Fin.val) hc
        simpa using this
      simpa using this
    simp [hcast, hl]

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: restrict_lookdownApply_of_le”. -/
theorem restrict_lookdownApply_of_le {m n : ℕ} (h : m ≤ n) {α : Type*} (i j : Fin n)
    (c : Fin n → α) (hj : m ≤ (j : ℕ)) :
    (lookdownApply i j c) ∘ Fin.castLE h = c ∘ Fin.castLE h := by
  funext l
  unfold lookdownApply
  have hne : Fin.castLE h l ≠ j := by
    intro hc
    have hval : (l : ℕ) = (j : ℕ) := by
      have := congrArg (Fin.val) hc
      simpa using this
    have hlm : (l : ℕ) < m := l.isLt
    omega
  simp [hne]

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: restrict_ker_lookdown”. -/
theorem restrict_ker_lookdown {m n : ℕ} (h : m ≤ n) {α : Type*} (c : Fin n → α) :
    restrictFinite h (Setoid.ker c) = Setoid.ker (c ∘ Fin.castLE h) :=
  Setoid.ext fun _ _ ↦ Iff.rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/Lookdown.lean: lookdown_consistent”. -/
theorem lookdown_consistent {m n : ℕ} (h : m ≤ n) {α : Type*} (i j : Fin n) (c : Fin n → α) :
    (∀ hj : (j : ℕ) < m, ∀ hi : (i : ℕ) < m,
        restrictFinite h (Setoid.ker (lookdownApply i j c))
          = Setoid.ker (lookdownApply (⟨i, hi⟩ : Fin m) ⟨j, hj⟩ (c ∘ Fin.castLE h)))
      ∧ (m ≤ (j : ℕ) →
        restrictFinite h (Setoid.ker (lookdownApply i j c)) = restrictFinite h (Setoid.ker c)) := by
  constructor
  · intro hj hi
    rw [restrict_ker_lookdown, restrict_lookdownApply h i j c hi hj]
  · intro hj
    rw [restrict_ker_lookdown, restrict_ker_lookdown,
      restrict_lookdownApply_of_le h i j c hj]

end Rhone.Coalescent.ExchangeablePartition
