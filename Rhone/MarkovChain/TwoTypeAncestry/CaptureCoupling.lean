/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic

/-! # Coupling ancestral assignments to independent marks on a fixed excursion -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeCapture

open Function

abbrev Parent := ℕ ⊕ ℕ

def high : Parent → Bool
  | .inl _ => false
  | .inr _ => true

noncomputable def representative {A T : Type*} (p : A → T) (i : A) : A :=
  (⟨i, rfl⟩ : ∃ j, p j = p i).choose

theorem representative_spec {A T : Type*} (p : A → T) (i : A) :
    p (representative p i) = p i := (⟨i, rfl⟩ : ∃ j, p j = p i).choose_spec

theorem representative_eq_of_eq {A T : Type*} (p : A → T) {i j : A} (h : p i = p j) :
    representative p i = representative p j := by
  unfold representative
  congr 1
  exact congrArg (fun x => fun k => p k = x) h

noncomputable def advance {A : Type*} (p L H : A → Parent) (i : A) : Parent :=
  if high (p i) then H (representative p i) else L (representative p i)

def LowDistinct {A : Type*} (p : A → Parent) : Prop :=
  ∀ i j, high (p i) = false → p i = p j → i = j

theorem advance_eq_low {A : Type*} {p L H : A → Parent} (hp : LowDistinct p) (i : A)
    (hi : high (p i) = false) : advance p L H i = L i := by
  have hr := hp (representative p i) i
    (by rwa [representative_spec p i]) (representative_spec p i)
  simp [advance, hi, hr]

theorem advance_high_of_high {A : Type*} {p L H : A → Parent} (i : A)
    (hi : high (p i) = true) (hH : ∀ i, high (p i) = true → high (H (representative p i)) = true) :
    high (advance p L H i) = true := by
  simpa [advance, hi] using hH i hi

theorem advance_lowDistinct {A : Type*} {p L H : A → Parent}
    (hp : LowDistinct p) (hL : LowDistinct L)
    (hH : ∀ i, high (p i) = true → high (H (representative p i)) = true) :
    LowDistinct (advance p L H) := by
  intro i j hi hij
  have hj : high (advance p L H j) = false := by rwa [← hij]
  have hlow (k : A) (hk : high (advance p L H k) = false) : high (p k) = false := by
    cases h : high (p k)
    · rfl
    · rw [advance_high_of_high k h hH] at hk
      contradiction
  have hiL : advance p L H i = L i := advance_eq_low hp i (hlow i hi)
  have hjL : advance p L H j = L j := advance_eq_low hp j (hlow j hj)
  rw [hiL] at hi
  rw [hiL, hjL] at hij
  exact hL i j hi hij

noncomputable def assignment {b : ℕ} (L H : ℕ → Fin b → Parent) : ℕ → Fin b → Parent
  | 0 => fun i => Sum.inl i.val
  | n + 1 => advance (assignment L H n) (L n) (H n)

def Marked {b : ℕ} (L : ℕ → Fin b → Parent) (n : ℕ) (i : Fin b) : Prop :=
  ∃ t < n, high (L t i) = true

theorem marked_succ {b : ℕ} (L : ℕ → Fin b → Parent) (n : ℕ) (i : Fin b) :
    Marked L (n + 1) i ↔ Marked L n i ∨ high (L n i) = true := by
  constructor
  · rintro ⟨t, ht, he⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht' | rfl
    · exact Or.inl ⟨t, ht', he⟩
    · exact Or.inr he
  · rintro (⟨t, ht, he⟩ | he)
    · exact ⟨t, Nat.lt_succ_of_lt ht, he⟩
    · exact ⟨n, Nat.lt_succ_self n, he⟩

theorem assignment_capture_invariant {b : ℕ} (L H : ℕ → Fin b → Parent) (n : ℕ)
    (hL : ∀ t < n, LowDistinct (L t))
    (hH : ∀ t < n, 0 < t → ∀ i, high (H t i) = true) :
    LowDistinct (assignment L H n) ∧
      ∀ i, high (assignment L H n i) = true ↔ Marked L n i := by
  induction n with
  | zero =>
    constructor
    · intro i j _ h
      exact Fin.ext (Sum.inl.inj h)
    · intro i
      simp [assignment, high, Marked]
  | succ n ih =>
    obtain ⟨hDist, hMark⟩ := ih
      (fun t ht => hL t (Nat.lt_succ_of_lt ht))
      (fun t ht => hH t (Nat.lt_succ_of_lt ht))
    have hKeep (i : Fin b) (hi : high (assignment L H n i) = true) :
        high (H n (representative (assignment L H n) i)) = true := by
      obtain ⟨t, ht, _⟩ := (hMark i).1 hi
      exact hH n (Nat.lt_succ_self n) (Nat.zero_lt_of_lt ht) _
    refine ⟨advance_lowDistinct hDist (hL n (Nat.lt_succ_self n)) hKeep, ?_⟩
    intro i
    rw [assignment, marked_succ, ← hMark i]
    cases hi : high (assignment L H n i)
    · rw [advance_eq_low hDist i hi]
      simp
    · rw [advance_high_of_high i hi hKeep]
      simp

def SingletonHigh {A : Type*} (p : A → Parent) : Prop :=
  ∀ i, high (p i) = true → p i = Sum.inr 0

theorem singletonHigh_advance {A : Type*} {p L H : A → Parent}
    (hL : SingletonHigh L) (hH : SingletonHigh H) :
    SingletonHigh (advance p L H) := by
  intro i hi
  cases h : high (p i)
  · simp only [advance, h, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    exact hL _ hi
  · simp only [advance, h, ↓reduceIte] at hi ⊢
    exact hH _ hi

noncomputable def finalAssignment {A : Type*} (p : A → Parent) (Q : A → ℕ) (i : A) : ℕ :=
  Q (representative p i)

theorem finalAssignment_eq_iff {A : Type*} {p : A → Parent} {Q : A → ℕ}
    (hQ : Injective Q) {i j : A} :
    finalAssignment p Q i = finalAssignment p Q j ↔ p i = p j := by
  constructor
  · intro h
    have he := congrArg p (hQ h)
    rwa [representative_spec p i, representative_spec p j] at he
  · intro h
    exact congrArg Q (representative_eq_of_eq p h)

theorem fixedWord_joint_capture {b : ℕ} (L H : ℕ → Fin b → Parent) (Q : Fin b → ℕ) (n : ℕ)
    (hL : ∀ t < n + 1, LowDistinct (L t))
    (hH : ∀ t < n + 1, 0 < t → ∀ i, high (H t i) = true)
    (hFounderL : SingletonHigh (L n)) (hFounderH : SingletonHigh (H n)) (hQ : Injective Q)
    (i j : Fin b) :
    finalAssignment (assignment L H (n + 1)) Q i =
        finalAssignment (assignment L H (n + 1)) Q j ↔
      i = j ∨ (Marked L (n + 1) i ∧ Marked L (n + 1) j) := by
  obtain ⟨hDist, hMark⟩ := assignment_capture_invariant L H (n + 1) hL hH
  have hFound : SingletonHigh (assignment L H (n + 1)) :=
    singletonHigh_advance hFounderL hFounderH
  rw [finalAssignment_eq_iff hQ, ← hMark, ← hMark]
  constructor
  · intro hij
    cases hi : high (assignment L H (n + 1) i)
    · exact Or.inl (hDist i j hi hij)
    · exact Or.inr ⟨rfl, hij ▸ hi⟩
  · rintro (rfl | ⟨hi, hj⟩)
    · rfl
    · exact (hFound i hi).trans (hFound j hj).symm

theorem singleWord_joint_capture {b : ℕ} (L H : ℕ → Fin b → Parent) (Q : Fin b → ℕ)
    (hL : LowDistinct (L 0)) (hFounderL : SingletonHigh (L 0))
    (hFounderH : SingletonHigh (H 0)) (hQ : Injective Q) (i j : Fin b) :
    finalAssignment (assignment L H 1) Q i = finalAssignment (assignment L H 1) Q j ↔
      i = j ∨ (high (L 0 i) = true ∧ high (L 0 j) = true) := by
  have h := fixedWord_joint_capture L H Q 0
    (fun t ht => by simpa [Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp ht)] using hL)
    (fun t ht hpos => False.elim (Nat.not_lt_of_ge hpos ht))
    hFounderL hFounderH hQ i j
  simpa [marked_succ, Marked] using h

end Rhone.MarkovChain.TwoTypeCapture
