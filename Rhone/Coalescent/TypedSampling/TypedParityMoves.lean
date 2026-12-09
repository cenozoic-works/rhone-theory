/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.TypedParityMutation
public import Rhone.Coalescent.ARG.TwoLocusParityProjection

/-! # Parity count transitions of the typed ancestral chain -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset TwoLocusGenealogy ParityCount

variable {n : ℕ}

def typedParityState (S T : Finset (Fin n)) (L : Finset (Lin n)) : State :=
  fromOddIds (typedOddA S L) (typedOddB T L)

private theorem coalChild_notMem {L : Finset (Lin n)} (hL : WF L)
    {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    (p.1 ∪ q.1, p.2 ∪ q.2) ∉ L := by
  have ne_left {u v : Lin n} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
      (u.1 ∪ v.1, u.2 ∪ v.2) ≠ u := by
    intro h
    have hvA : v.1 ⊆ u.1 := fun i hi => (congrArg Prod.fst h) ▸ mem_union_right _ hi
    have hvB : v.2 ⊆ u.2 := fun i hi => (congrArg Prod.snd h) ▸ mem_union_right _ hi
    rcases hL.carries v hv with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Finset.disjoint_left.mp (hL.disjA u hu v hv huv) (hvA hi) hi
    · exact Finset.disjoint_left.mp (hL.disjB u hu v hv huv) (hvB hi) hi
  intro h
  refine coal_not_mem hL hp hq (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨ne_left hp hq hpq,h⟩⟩)
  simpa only [Finset.union_comm p.1 q.1, Finset.union_comm p.2 q.2] using ne_left hq hp hpq.symm

private theorem filter_coal {L : Finset (Lin n)} {p q : Lin n}
    (P : Lin n → Prop) [DecidablePred P] (hp : p ∈ L) (hq : q ∈ L)
    (h : P (p.1 ∪ q.1, p.2 ∪ q.2) ↔ ¬ (P p ↔ P q)) :
    (coalL L p q).filter P = mergeOddIds (L.filter P) p q (p.1 ∪ q.1, p.2 ∪ q.2) := by
  simp only [coalL, filter_insert, filter_erase, mergeOddIds, mem_filter, hp, hq, true_and, h]
  by_cases e : P p ↔ P q <;> simp [e]

private theorem odd_inter_union (S D E : Finset (Fin n)) (hd : Disjoint D E) :
    Odd (S ∩ (D ∪ E)).card ↔ ¬ (Odd (S ∩ D).card ↔ Odd (S ∩ E).card) := by
  rw [inter_union_distrib_left,
    card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  rw [Nat.odd_add, ← Nat.not_odd_iff_even]
  tauto

theorem typedParityState_coal (S T : Finset (Fin n)) {L : Finset (Lin n)} (hL : WF L)
    {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L.erase p) :
    typedParityState S T (coalL L p q) =
      (coalitionClass (carrierTag (typedOddA S L) (typedOddB T L) p)
        (carrierTag (typedOddA S L) (typedOddB T L) q)).elim
        (typedParityState S T L) (transitions (typedParityState S T L)) := by
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hc := coalChild_notMem hL hp hq hne.symm
  unfold typedParityState
  rw [show typedOddA S (coalL L p q) =
      mergeOddIds (typedOddA S L) p q (p.1 ∪ q.1,p.2 ∪ q.2) from
    filter_coal _ hp hq (odd_inter_union S _ _ (hL.disjA p hp q hq hne.symm))]
  rw [show typedOddB T (coalL L p q) =
      mergeOddIds (typedOddB T L) p q (p.1 ∪ q.1,p.2 ∪ q.2) from
    filter_coal _ hp hq (odd_inter_union T _ _ (hL.disjB p hp q hq hne.symm))]
  exact fromOddIds_merge _ _ hne.symm
    (fun h => hc (mem_filter.mp h).1) (fun h => hc (mem_filter.mp h).1)

theorem typedParityState_rec (S T : Finset (Fin n)) {L : Finset (Lin n)} (hL : WF L)
    {p : Lin n} (hp : p ∈ carC L) :
    typedParityState S T (recL L p) =
      if p ∈ typedOddA S L ∩ typedOddB T L then transitions (typedParityState S T L) 6
      else typedParityState S T L := by
  obtain ⟨hpL,hA,hB⟩ := mem_carC.mp hp
  let c : Lin n := (p.1, ∅)
  let d : Lin n := (∅, p.2)
  have hcd : c ≠ d := rec_ne hA
  have hc : c ∉ L := by
    intro h
    by_cases he : c = p
    · exact (nonempty_iff_ne_empty.mp hB) (congrArg Prod.snd he).symm
    · exact mutB_not_mem hL hpL hA (mem_erase.mpr ⟨he,h⟩)
  have hd : d ∉ L := by
    intro h
    by_cases he : d = p
    · exact (nonempty_iff_ne_empty.mp hA) (congrArg Prod.fst he).symm
    · exact mutA_not_mem hL hpL hB (mem_erase.mpr ⟨he,h⟩)
  have hAcl : c ∉ typedOddA S L := fun h => hc (mem_filter.mp h).1
  have hAdl : d ∉ typedOddA S L := fun h => hd (mem_filter.mp h).1
  have hBcl : c ∉ typedOddB T L := fun h => hc (mem_filter.mp h).1
  have hBdl : d ∉ typedOddB T L := fun h => hd (mem_filter.mp h).1
  have hLA : typedOddA S (recL L p) =
      FiniteLaminarParity.oddFiberValues (typedOddA S L) (splitIds p c) := by
    rw [oddFiberValues_splitIds _ hAcl]
    simp only [typedOddA, recL, filter_insert, filter_erase, c, inter_empty,
      card_empty, Nat.not_odd_zero, ite_false, mem_filter, hpL, true_and]
    split_ifs with h
    · rfl
    · exact erase_eq_of_notMem (by simp [h])
  have hLB : typedOddB T (recL L p) =
      FiniteLaminarParity.oddFiberValues (typedOddB T L) (splitIds p d) := by
    rw [oddFiberValues_splitIds _ hBdl]
    simp only [typedOddB, recL, filter_insert, filter_erase, d, inter_empty,
      card_empty, Nat.not_odd_zero, ite_false, mem_filter, hpL, true_and]
    split_ifs with h
    · rfl
    · exact erase_eq_of_notMem (by simp [h])
  simp only [typedParityState, hLA, hLB, fromOddIds_splitMove _ _ hAcl hAdl hBcl hBdl]
  simp [hcd]

private theorem splitIds_injOn {L : Finset (Lin n)} {p c : Lin n} (hc : c ∉ L.erase p) :
    Set.InjOn (splitIds p c) (L : Set (Lin n)) := by
  intro x hx y hy h
  change x ∈ L at hx
  change y ∈ L at hy
  unfold splitIds at h
  split_ifs at h with hxp hyp hyp
  · exact hxp.trans hyp.symm
  · exact False.elim (hc (mem_erase.mpr ⟨h ▸ hyp,h ▸ hy⟩))
  · exact False.elim (hc (mem_erase.mpr ⟨h ▸ hxp,h ▸ hx⟩))
  · exact h

private theorem image_splitIds_of_notMem {L : Finset (Lin n)} {p c : Lin n} (hp : p ∉ L) :
    L.image (splitIds p c) = L := by
  calc
    _ = L.image id := image_congr (fun x hx => ite_eq_right (fun e : x = p => hp (e ▸ hx)))
    _ = L := image_id

private theorem image_splitIds (L : Finset (Lin n)) (p c : Lin n) :
    L.image (splitIds p c) = if p ∈ L then insert c (L.erase p) else L := by
  split_ifs with hp
  · conv_lhs => rw [← insert_erase hp]
    rw [image_insert, image_splitIds_of_notMem (notMem_erase _ _)]
    simp [splitIds]
  · exact image_splitIds_of_notMem hp

theorem typedParityState_mutA_even (S T : Finset (Fin n)) {L : Finset (Lin n)} (hL : WF L)
    {p : Lin n} (hp : p ∈ L) (he : Even (S ∩ p.1).card) :
    typedParityState S T (mutAL L p) = typedParityState S T L := by
  let c : Lin n := (∅, p.2)
  by_cases hz : p.2 = ∅
  · simp [typedParityState, typedOddA, typedOddB, mutAL, hz, filter_erase,
      erase_eq_of_notMem, hp, Nat.not_odd_iff_even.mpr he]
  · have hc : c ∉ L.erase p := mutA_not_mem hL hp (nonempty_iff_ne_empty.mpr hz)
    have hA : typedOddA S (mutAL L p) = (typedOddA S L).image (splitIds p c) := by
      rw [image_splitIds]
      simp [typedOddA, mutAL, hz, filter_insert, filter_erase, hp, Nat.not_odd_iff_even.mpr he,
        erase_eq_of_notMem]
    have hB : typedOddB T (mutAL L p) = (typedOddB T L).image (splitIds p c) := by
      rw [image_splitIds]
      simp only [typedOddB, mutAL, hz, ite_false, filter_insert, filter_erase, c,
        mem_filter, hp, true_and]
      split_ifs with h
      · rfl
      · exact erase_eq_of_notMem (by simp [h])
    rw [typedParityState, hA, hB]
    exact fromOddIds_image_injOn _ _ _ ((splitIds_injOn hc).mono (by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)))

theorem typedParityState_mutB_even (S T : Finset (Fin n)) {L : Finset (Lin n)} (hL : WF L)
    {p : Lin n} (hp : p ∈ L) (he : Even (T ∩ p.2).card) :
    typedParityState S T (mutBL L p) = typedParityState S T L := by
  let c : Lin n := (p.1, ∅)
  by_cases hz : p.1 = ∅
  · simp [typedParityState, typedOddA, typedOddB, mutBL, hz, filter_erase,
      erase_eq_of_notMem, hp, Nat.not_odd_iff_even.mpr he]
  · have hc : c ∉ L.erase p := mutB_not_mem hL hp (nonempty_iff_ne_empty.mpr hz)
    have hA : typedOddA S (mutBL L p) = (typedOddA S L).image (splitIds p c) := by
      rw [image_splitIds]
      simp only [typedOddA, mutBL, hz, ite_false, filter_insert, filter_erase, c,
        mem_filter, hp, true_and]
      split_ifs with h
      · rfl
      · exact erase_eq_of_notMem (by simp [h])
    have hB : typedOddB T (mutBL L p) = (typedOddB T L).image (splitIds p c) := by
      rw [image_splitIds]
      simp [typedOddB, mutBL, hz, filter_insert, filter_erase, hp, Nat.not_odd_iff_even.mpr he,
        erase_eq_of_notMem]
    rw [typedParityState, hA, hB]
    exact fromOddIds_image_injOn _ _ _ ((splitIds_injOn hc).mono (by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)))

end Rhone.Coalescent.BiallelicObservation
