/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocusGenealogy.SelectedLabels
public import Rhone.Coalescent.TypedAncestralChain.Types

/-! # Selected-label restriction for typed ancestral states -/

@[expose] public section

namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy

variable {n KA KB : ℕ}

def restrictAssignment {K : ℕ} (S : Finset (Fin n)) (τ : Fin n → Option (Fin K)) :
    Fin n → Option (Fin K) := fun i => if i ∈ S then τ i else none

theorem restrictAssignment_congr {K : ℕ} (S : Finset (Fin n))
    {τ υ : Fin n → Option (Fin K)} (h : ∀ i ∈ S, τ i = υ i) :
    restrictAssignment S τ = restrictAssignment S υ := by
  funext i
  by_cases hi : i ∈ S
  · simp [restrictAssignment, hi, h i hi]
  · simp [restrictAssignment, hi]

theorem restrictAssignment_setT {K : ℕ} (S U : Finset (Fin n))
    (τ : Fin n → Option (Fin K)) (a : Fin K) :
    restrictAssignment S (setT τ U a) = setT (restrictAssignment S τ) (U ∩ S) a := by
  funext i
  by_cases hi : i ∈ S <;> by_cases hu : i ∈ U <;> simp [restrictAssignment, setT, hi, hu]

def restrictTypedState (A B : Finset (Fin n)) (s : TSt n KA KB) : TSt n KA KB :=
  (restrictState A B s.1, restrictAssignment A s.2.1, restrictAssignment B s.2.2)

theorem coverA_restrictState (A B : Finset (Fin n)) (L : Finset (Lin n)) :
    coverA (restrictState A B L) = coverA L ∩ A := by
  ext i
  simp only [mem_coverA, Finset.mem_inter]
  constructor
  · rintro ⟨p, hp, hi⟩
    obtain ⟨_, q, hq, rfl⟩ := mem_restrictState.mp hp
    exact ⟨⟨q, hq, (Finset.mem_inter.mp hi).1⟩, (Finset.mem_inter.mp hi).2⟩
  · rintro ⟨⟨p, hp, hi⟩, hA⟩
    have hmem : i ∈ (restrictLin A B p).1 := Finset.mem_inter.mpr ⟨hi, hA⟩
    have hv : restrictLin A B p ≠ (∅, ∅) := by
      intro he
      simp [he] at hmem
    exact ⟨restrictLin A B p, mem_restrictState.mpr ⟨hv, p, hp, rfl⟩, hmem⟩

theorem coverB_restrictState (A B : Finset (Fin n)) (L : Finset (Lin n)) :
    coverB (restrictState A B L) = coverB L ∩ B := by
  ext i
  simp only [mem_coverB, Finset.mem_inter]
  constructor
  · rintro ⟨p, hp, hi⟩
    obtain ⟨_, q, hq, rfl⟩ := mem_restrictState.mp hp
    exact ⟨⟨q, hq, (Finset.mem_inter.mp hi).1⟩, (Finset.mem_inter.mp hi).2⟩
  · rintro ⟨⟨p, hp, hi⟩, hB⟩
    have hmem : i ∈ (restrictLin A B p).2 := Finset.mem_inter.mpr ⟨hi, hB⟩
    have hv : restrictLin A B p ≠ (∅, ∅) := by
      intro he
      simp [he] at hmem
    exact ⟨restrictLin A B p, mem_restrictState.mpr ⟨hv, p, hp, rfl⟩, hmem⟩

theorem restrictTypedState_resA (A B : Finset (Fin n)) (s : TSt n KA KB)
    (hs : WFT s) {i : Fin n} (hi : i ∈ A) :
    (restrictTypedState A B s).2.1 i = none ↔ i ∈ coverA (restrictTypedState A B s).1 := by
  simp [restrictTypedState, restrictAssignment, hi, coverA_restrictState, hs.resA]

theorem restrictTypedState_resB (A B : Finset (Fin n)) (s : TSt n KA KB)
    (hs : WFT s) {i : Fin n} (hi : i ∈ B) :
    (restrictTypedState A B s).2.2 i = none ↔ i ∈ coverB (restrictTypedState A B s).1 := by
  simp [restrictTypedState, restrictAssignment, hi, coverB_restrictState, hs.resB]

theorem restrictTypedState_mutA (A B : Finset (Fin n)) (s : TSt n KA KB)
    (h : WF s.1) {p : Lin n} (hp : p ∈ s.1) (a : Fin KA) :
    restrictTypedState A B (mutAL s.1 p, setT s.2.1 p.1 a, s.2.2) =
      if (restrictLin A B p).1 = ∅ then restrictTypedState A B s
      else (mutAL (restrictState A B s.1) (restrictLin A B p),
        setT (restrictAssignment A s.2.1) (restrictLin A B p).1 a,
        restrictAssignment B s.2.2) := by
  simp only [restrictTypedState, restrictState_mutA h A B hp, restrictAssignment_setT]
  by_cases hv : (restrictLin A B p).1 = ∅
  · have hz : p.1 ∩ A = ∅ := hv
    have hs {K : ℕ} (τ : Fin n → Option (Fin K)) (v : Fin K) : setT τ ∅ v = τ := by
      funext i
      simp [setT]
    simp [hv, hz, hs]
  · have hz : p.1 ∩ A ≠ ∅ := hv
    simp [restrictLin, hz]

theorem restrictTypedState_mutB (A B : Finset (Fin n)) (s : TSt n KA KB)
    (h : WF s.1) {p : Lin n} (hp : p ∈ s.1) (b : Fin KB) :
    restrictTypedState A B (mutBL s.1 p, s.2.1, setT s.2.2 p.2 b) =
      if (restrictLin A B p).2 = ∅ then restrictTypedState A B s
      else (mutBL (restrictState A B s.1) (restrictLin A B p),
        restrictAssignment A s.2.1,
        setT (restrictAssignment B s.2.2) (restrictLin A B p).2 b) := by
  simp only [restrictTypedState, restrictState_mutB h A B hp, restrictAssignment_setT]
  by_cases hv : (restrictLin A B p).2 = ∅
  · have hz : p.2 ∩ B = ∅ := hv
    have hs {K : ℕ} (τ : Fin n → Option (Fin K)) (v : Fin K) : setT τ ∅ v = τ := by
      funext i
      simp [setT]
    simp [hv, hz, hs]
  · have hz : p.2 ∩ B ≠ ∅ := hv
    simp [restrictLin, hz]

end Rhone.Coalescent.TypedAncestralChain
