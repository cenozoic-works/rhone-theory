/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocusGenealogy.State

/-! # Restriction of ancestral material to selected labels at each locus -/

@[expose] public section

namespace Rhone.Coalescent.TwoLocusGenealogy

open Finset

variable {n : ℕ}

def restrictLin (A B : Finset (Fin n)) (p : Lin n) : Lin n :=
  (p.1 ∩ A, p.2 ∩ B)

def restrictState (A B : Finset (Fin n)) (L : Finset (Lin n)) : Finset (Lin n) :=
  (L.image (restrictLin A B)).erase (∅, ∅)

theorem mem_restrictState {A B : Finset (Fin n)} {L : Finset (Lin n)} {u : Lin n} :
    u ∈ restrictState A B L ↔ u ≠ (∅, ∅) ∧ ∃ p ∈ L, restrictLin A B p = u := by
  simp [restrictState]

theorem restrictLin_injOn {A B : Finset (Fin n)} {L : Finset (Lin n)}
    (h : WF L) {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L)
    (hv : restrictLin A B p ≠ (∅, ∅)) (he : restrictLin A B p = restrictLin A B q) :
    p = q := by
  by_contra hn
  have hs : (restrictLin A B p).1.Nonempty ∨
      (restrictLin A B p).2.Nonempty := by
    contrapose! hv
    exact Prod.ext hv.1 hv.2
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := hs
  · have hy : x ∈ (restrictLin A B q).1 := he ▸ hx
    exact Finset.disjoint_left.mp (h.disjA p hp q hq hn)
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  · have hy : x ∈ (restrictLin A B q).2 := he ▸ hx
    exact Finset.disjoint_left.mp (h.disjB p hp q hq hn)
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1

theorem WF.restrictState {L : Finset (Lin n)} (h : WF L) (A B : Finset (Fin n)) :
    WF (restrictState A B L) := by
  constructor
  · intro p hp
    have hv := (mem_restrictState.mp hp).1
    contrapose! hv
    exact Prod.ext hv.1 hv.2
  · intro p hp q hq hn
    obtain ⟨_, u, hu, rfl⟩ := mem_restrictState.mp hp
    obtain ⟨_, v, hv, rfl⟩ := mem_restrictState.mp hq
    exact (h.disjA u hu v hv (fun he => hn (congrArg _ he))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  · intro p hp q hq hn
    obtain ⟨_, u, hu, rfl⟩ := mem_restrictState.mp hp
    obtain ⟨_, v, hv, rfl⟩ := mem_restrictState.mp hq
    exact (h.disjB u hu v hv (fun he => hn (congrArg _ he))).mono
      Finset.inter_subset_left Finset.inter_subset_left

theorem restrictState_erase {L : Finset (Lin n)} (h : WF L)
    (A B : Finset (Fin n)) {p : Lin n} (hp : p ∈ L) :
    restrictState A B (L.erase p) = (restrictState A B L).erase (restrictLin A B p) := by
  ext u
  simp only [mem_restrictState, Finset.mem_erase]
  constructor
  · rintro ⟨hv, q, ⟨hqp, hq⟩, rfl⟩
    exact ⟨fun he => hqp (restrictLin_injOn h hq hp hv he), hv, q, hq, rfl⟩
  · rintro ⟨hne, hv, q, hq, rfl⟩
    exact ⟨hv, q, ⟨fun he => hne (congrArg _ he), hq⟩, rfl⟩

theorem restrictState_insert (A B : Finset (Fin n)) (L : Finset (Lin n)) (p : Lin n) :
    restrictState A B (insert p L) =
      if restrictLin A B p = (∅, ∅) then restrictState A B L
      else insert (restrictLin A B p) (restrictState A B L) := by
  classical
  by_cases hp : restrictLin A B p = (∅, ∅)
  · ext u
    simp [restrictState, hp]
  · ext u
    simp [restrictState, hp]
    aesop

theorem restrictState_coal {L : Finset (Lin n)} (h : WF L)
    (A B : Finset (Fin n)) {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L)
    (hn : p ≠ q) :
    restrictState A B (coalL L p q) =
      if restrictLin A B p = (∅, ∅) ∨ restrictLin A B q = (∅, ∅)
      then restrictState A B L
      else coalL (restrictState A B L) (restrictLin A B p) (restrictLin A B q) := by
  have hqe : q ∈ L.erase p := Finset.mem_erase.mpr ⟨Ne.symm hn, hq⟩
  have hu : restrictLin A B (p.1 ∪ q.1, p.2 ∪ q.2) =
      ((restrictLin A B p).1 ∪ (restrictLin A B q).1,
        (restrictLin A B p).2 ∪ (restrictLin A B q).2) := by
    simp [restrictLin, Finset.union_inter_distrib_right]
  have he : (∅, ∅) ∉ restrictState A B L := fun hm => (mem_restrictState.mp hm).1 rfl
  have hm (r : Lin n) (hr : r ∈ L) (hv : restrictLin A B r ≠ (∅, ∅)) :
      restrictLin A B r ∈ restrictState A B L :=
    mem_restrictState.mpr ⟨hv, r, hr, rfl⟩
  unfold coalL
  rw [restrictState_insert, restrictState_erase (h.erase p) A B hqe,
    restrictState_erase h A B hp, hu]
  by_cases ha : restrictLin A B p = (∅, ∅)
  · by_cases hb : restrictLin A B q = (∅, ∅)
    · simp [ha, hb, Finset.erase_eq_of_notMem he]
    · simp [ha, hb, Finset.erase_eq_of_notMem he, Finset.insert_erase (hm q hq hb)]
  · by_cases hb : restrictLin A B q = (∅, ∅)
    · have hne : (∅, ∅) ∉ (restrictState A B L).erase (restrictLin A B p) :=
        fun hx => he (Finset.mem_of_mem_erase hx)
      simp [ha, hb, Finset.erase_eq_of_notMem hne, Finset.insert_erase (hm p hp ha)]
    · have hv : ((restrictLin A B p).1 ∪ (restrictLin A B q).1,
          (restrictLin A B p).2 ∪ (restrictLin A B q).2) ≠ (∅, ∅) := by
        intro hz
        apply ha
        simp only [Prod.mk.injEq, Finset.union_eq_empty] at hz
        exact Prod.ext hz.1.1 hz.2.1
      simp [ha, hb, hv]

theorem restrictState_rec {L : Finset (Lin n)} (h : WF L)
    (A B : Finset (Fin n)) {p : Lin n} (hp : p ∈ L) :
    restrictState A B (recL L p) =
      if (restrictLin A B p).1 = ∅ ∨ (restrictLin A B p).2 = ∅
      then restrictState A B L else recL (restrictState A B L) (restrictLin A B p) := by
  have he : (∅, ∅) ∉ restrictState A B L := fun hm => (mem_restrictState.mp hm).1 rfl
  have hm (hv : restrictLin A B p ≠ (∅, ∅)) :
      restrictLin A B p ∈ restrictState A B L :=
    mem_restrictState.mpr ⟨hv, p, hp, rfl⟩
  unfold recL
  rw [restrictState_insert, restrictState_insert, restrictState_erase h A B hp]
  have hleft : restrictLin A B (p.1, ∅) = ((restrictLin A B p).1, ∅) := by
    simp [restrictLin]
  have hright : restrictLin A B (∅, p.2) = (∅, (restrictLin A B p).2) := by
    simp [restrictLin]
  rw [hleft, hright]
  by_cases ha : (restrictLin A B p).1 = ∅ <;>
    by_cases hb : (restrictLin A B p).2 = ∅
  · have hz : restrictLin A B p = (∅, ∅) := Prod.ext ha hb
    simp [hz, Finset.erase_eq_of_notMem he]
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun hz => hb (congrArg Prod.snd hz)
    have hstep : insert (∅, (restrictLin A B p).2)
        ((restrictState A B L).erase (restrictLin A B p)) = restrictState A B L := by
      rw [show (∅, (restrictLin A B p).2) = restrictLin A B p from Prod.ext ha.symm rfl]
      exact Finset.insert_erase (hm hv)
    simpa [ha, hb] using hstep
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun hz => ha (congrArg Prod.fst hz)
    have hstep : insert ((restrictLin A B p).1, ∅)
        ((restrictState A B L).erase (restrictLin A B p)) = restrictState A B L := by
      rw [show ((restrictLin A B p).1, ∅) = restrictLin A B p from Prod.ext rfl hb.symm]
      exact Finset.insert_erase (hm hv)
    simpa [ha, hb] using hstep
  · simp [ha, hb]

theorem restrictState_mutA {L : Finset (Lin n)} (h : WF L)
    (A B : Finset (Fin n)) {p : Lin n} (hp : p ∈ L) :
    restrictState A B (mutAL L p) =
      if (restrictLin A B p).1 = ∅ then restrictState A B L
      else mutAL (restrictState A B L) (restrictLin A B p) := by
  have her := restrictState_erase h A B hp
  have he : (∅, ∅) ∉ restrictState A B L := fun hm => (mem_restrictState.mp hm).1 rfl
  have hright : restrictLin A B (∅, p.2) = (∅, (restrictLin A B p).2) := by
    simp [restrictLin]
  have hproject : restrictState A B (mutAL L p) =
      if (restrictLin A B p).2 = ∅ then (restrictState A B L).erase (restrictLin A B p)
      else insert (∅, (restrictLin A B p).2) ((restrictState A B L).erase (restrictLin A B p)) := by
    by_cases hpB : p.2 = ∅
    · have hb : (restrictLin A B p).2 = ∅ := by simp [restrictLin, hpB]
      simp [mutAL, hpB, hb, her]
    · simp [mutAL, hpB, restrictState_insert, hright, her]
  rw [hproject]
  by_cases ha : (restrictLin A B p).1 = ∅
  · by_cases hb : (restrictLin A B p).2 = ∅
    · have hz : restrictLin A B p = (∅, ∅) := Prod.ext ha hb
      simp [hz, Finset.erase_eq_of_notMem he]
    · have hv : restrictLin A B p ≠ (∅, ∅) := fun hz => hb (congrArg Prod.snd hz)
      have hm := mem_restrictState.mpr ⟨hv, p, hp, rfl⟩
      have hs : insert (∅, (restrictLin A B p).2)
          ((restrictState A B L).erase (restrictLin A B p)) = restrictState A B L := by
        rw [show (∅, (restrictLin A B p).2) = restrictLin A B p from Prod.ext ha.symm rfl]
        exact Finset.insert_erase hm
      simpa [ha, hb] using hs
  · simp [ha, mutAL]

theorem restrictState_mutB {L : Finset (Lin n)} (h : WF L)
    (A B : Finset (Fin n)) {p : Lin n} (hp : p ∈ L) :
    restrictState A B (mutBL L p) =
      if (restrictLin A B p).2 = ∅ then restrictState A B L
      else mutBL (restrictState A B L) (restrictLin A B p) := by
  have her := restrictState_erase h A B hp
  have he : (∅, ∅) ∉ restrictState A B L := fun hm => (mem_restrictState.mp hm).1 rfl
  have hright : restrictLin A B (p.1, ∅) = ((restrictLin A B p).1, ∅) := by
    simp [restrictLin]
  have hproject : restrictState A B (mutBL L p) =
      if (restrictLin A B p).1 = ∅ then (restrictState A B L).erase (restrictLin A B p)
      else insert ((restrictLin A B p).1, ∅) ((restrictState A B L).erase (restrictLin A B p)) := by
    by_cases hpB : p.1 = ∅
    · have hb : (restrictLin A B p).1 = ∅ := by simp [restrictLin, hpB]
      simp [mutBL, hpB, hb, her]
    · simp [mutBL, hpB, restrictState_insert, hright, her]
  rw [hproject]
  by_cases ha : (restrictLin A B p).2 = ∅
  · by_cases hb : (restrictLin A B p).1 = ∅
    · have hz : restrictLin A B p = (∅, ∅) := Prod.ext hb ha
      simp [hz, Finset.erase_eq_of_notMem he]
    · have hv : restrictLin A B p ≠ (∅, ∅) := fun hz => hb (congrArg Prod.fst hz)
      have hm := mem_restrictState.mpr ⟨hv, p, hp, rfl⟩
      have hs : insert ((restrictLin A B p).1, ∅)
          ((restrictState A B L).erase (restrictLin A B p)) = restrictState A B L := by
        rw [show ((restrictLin A B p).1, ∅) = restrictLin A B p from Prod.ext rfl ha.symm]
        exact Finset.insert_erase hm
      simpa [ha, hb] using hs
  · simp [ha, mutBL]

end Rhone.Coalescent.TwoLocusGenealogy
