/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ArgLumping

/-! # Simultaneous coagulation of labelled two-locus ARG carriers

A partition of the current physical carriers specifies all merger groups
in one event. Each group unions descendants at each locus. Completed
loci are retired using the existing trimmed ARG state. -/

@[expose] public section

namespace Rhone.Coalescent.TwoLocusMultipleMerger

open Finset ArgLumping TwoLocusGenealogy

variable {n : ℕ}

/-- Each current carrier has a distinct index even when two carriers
have the same set of active loci. -/
abbrev Carrier (L : Finset (Lin n)) := {l // l ∈ L}

abbrev MergerPartition (L : Finset (Lin n)) :=
  Finpartition (univ : Finset (Carrier L))

/-- Form the descendants of a merged physical carrier at one locus. -/
def groupSide {L : Finset (Lin n)} (f : Lin n → Finset (Fin n))
    (g : Finset (Carrier L)) : Finset (Fin n) :=
  g.biUnion fun l => f l.val

/-- Retire a locus only when the group contains all sampled descendants. -/
def groupCarrier {L : Finset (Lin n)} (g : Finset (Carrier L)) : Lin n :=
  trimLin (groupSide Prod.fst g, groupSide Prod.snd g)

/-- Simultaneous mergers use one successor update for the whole partition. -/
def coagulate {L : Finset (Lin n)} (σ : MergerPartition L) : Finset (Lin n) :=
  (σ.parts.image groupCarrier).erase (∅, ∅)

theorem mem_coagulate {L : Finset (Lin n)} (σ : MergerPartition L) {l : Lin n} :
    l ∈ coagulate σ ↔ l ≠ (∅, ∅) ∧ ∃ g ∈ σ.parts, groupCarrier g = l := by
  simp [coagulate]

theorem groupSide_disjoint {L : Finset (Lin n)} {f : Lin n → Finset (Fin n)}
    (h : InvSide f L) (σ : MergerPartition L) {g k : Finset (Carrier L)}
    (hg : g ∈ σ.parts) (hk : k ∈ σ.parts) (hne : g ≠ k) :
    Disjoint (groupSide f g) (groupSide f k) := by
  simp only [groupSide, disjoint_biUnion_left, disjoint_biUnion_right]
  intro i hi j hj
  apply (h.disj i.val i.property j.val j.property ?_).symm
  intro he
  have he' : i = j := Subtype.ext he
  exact hne (σ.eq_of_mem_parts hk hg hi (he'.symm ▸ hj)).symm

theorem biUnion_groupSide {L : Finset (Lin n)} (f : Lin n → Finset (Fin n))
    (σ : MergerPartition L) : σ.parts.biUnion (groupSide f) = L.biUnion f := by
  ext a
  simp only [groupSide, mem_biUnion]
  constructor
  · rintro ⟨g, -, l, -, ha⟩
    exact ⟨l.val, l.property, ha⟩
  · rintro ⟨l, hl, ha⟩
    let i : Carrier L := ⟨l, hl⟩
    obtain ⟨g, hg, hi⟩ := σ.exists_mem (mem_univ i)
    exact ⟨g, hg, i, hi, ha⟩

private theorem invSide_coagulate {L : Finset (Lin n)} {f : Lin n → Finset (Fin n)}
    (h : InvSide f L) (σ : MergerPartition L) (hn : (∅ : Finset (Fin n)) ≠ univ)
    (hzero : f (∅, ∅) = ∅)
    (htrim : ∀ g : Finset (Carrier L),
      f (groupCarrier g) = if groupSide f g = univ then ∅ else groupSide f g) :
    InvSide f (coagulate σ) := by
  have hsub (g : Finset (Carrier L)) : f (groupCarrier g) ⊆ groupSide f g := by
    rw [htrim]
    split_ifs
    · exact empty_subset _
    · exact Subset.rfl
  constructor
  · intro l hl m hm hne
    obtain ⟨-, g, hg, rfl⟩ := (mem_coagulate σ).mp hl
    obtain ⟨-, k, hk, rfl⟩ := (mem_coagulate σ).mp hm
    have hgk : g ≠ k := fun eq => hne (congrArg groupCarrier eq)
    exact (groupSide_disjoint h σ hg hk hgk).mono (hsub g) (hsub k)
  · intro l hl
    obtain ⟨-, g, -, rfl⟩ := (mem_coagulate σ).mp hl
    rw [htrim]
    split_ifs with hu
    · exact hn
    · exact hu
  · by_cases hwhole : ∃ g ∈ σ.parts, groupSide f g = univ
    · obtain ⟨g, hg, hu⟩ := hwhole
      left
      intro l hl
      obtain ⟨-, k, hk, rfl⟩ := (mem_coagulate σ).mp hl
      by_cases he : k = g
      · subst k
        simp [htrim, hu]
      · have hd := groupSide_disjoint h σ hg hk (Ne.symm he)
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact (disjoint_left.mp hd) (hu.symm ▸ mem_univ a) (hsub k ha)
    · have hproper (g : Finset (Carrier L)) (hg : g ∈ σ.parts) :
          groupSide f g ≠ univ := fun hu => hwhole ⟨g, hg, hu⟩
      have he : (coagulate σ).biUnion f = L.biUnion f := by
        rw [← biUnion_groupSide f σ]
        ext a
        simp only [mem_biUnion]
        constructor
        · rintro ⟨l, hl, ha⟩
          obtain ⟨-, g, hg, rfl⟩ := (mem_coagulate σ).mp hl
          exact ⟨g, hg, hsub g ha⟩
        · rintro ⟨g, hg, ha⟩
          have ha' : a ∈ f (groupCarrier g) := by
            simpa [htrim, hproper g hg] using ha
          have hcarrier : groupCarrier g ≠ (∅, ∅) := by
            intro hz
            rw [hz, hzero] at ha'
            exact (notMem_empty a) ha'
          exact ⟨groupCarrier g, (mem_coagulate σ).2 ⟨hcarrier, g, hg, rfl⟩, ha'⟩
      rcases h.part with hnone | hcover
      · left
        intro l hl
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have he' : a ∈ L.biUnion f := he ▸ mem_biUnion.2 ⟨l, hl, ha⟩
        obtain ⟨old, hold, hao⟩ := mem_biUnion.mp he'
        exact (notMem_empty a) (hnone old hold ▸ hao)
      · exact Or.inr (he.trans hcover)

theorem inv_coagulate {L : Finset (Lin n)} (h : ArgLumping.Inv L) (σ : MergerPartition L)
    (hn : (∅ : Finset (Fin n)) ≠ univ) : ArgLumping.Inv (coagulate σ) := by
  have ha : InvSide Prod.fst (coagulate σ) := invSide_coagulate h.sideA σ hn rfl fun _ => rfl
  have hb : InvSide Prod.snd (coagulate σ) := invSide_coagulate h.sideB σ hn rfl fun _ => rfl
  have hc : ∀ l ∈ coagulate σ, l.1.Nonempty ∨ l.2.Nonempty := by
    intro l hl
    by_contra hnone
    push Not at hnone
    exact ((mem_coagulate σ).mp hl).1 (Prod.ext hnone.1 hnone.2)
  exact ⟨⟨hc, ha.disj, hb.disj⟩, ha.notUniv, hb.notUniv, ha.part, hb.part⟩

theorem coagulate_bot {L : Finset (Lin n)} (h : ArgLumping.Inv L) :
    coagulate (⊥ : MergerPartition L) = L := by
  ext l
  rw [mem_coagulate]
  constructor
  · rintro ⟨-, g, hg, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finpartition.mem_bot_iff.mp hg
    simp [groupCarrier, groupSide, trimLin_of_ne (h.trimA i.val i.property)
      (h.trimB i.val i.property)]
  · intro hl
    let i : Carrier L := ⟨l, hl⟩
    have hi := Finpartition.mem_bot_iff.mpr ⟨i, mem_univ i, rfl⟩
    exact ⟨fun he => empty_notMem_of_wf h.wf (he ▸ hl), {i}, hi, by
      simp [groupCarrier, groupSide, i, trimLin_of_ne (h.trimA l hl) (h.trimB l hl)]⟩

theorem coagulate_card_lt {L : Finset (Lin n)} {σ : MergerPartition L} (hσ : σ ≠ ⊥) :
    (coagulate σ).card < L.card := by
  classical
  have hex : ∃ g ∈ σ.parts, 1 < g.card := by
    by_contra! h
    apply hσ
    apply bot_unique
    intro g hg
    have he : g.card = 1 := le_antisymm (h g hg) (card_pos.mpr (σ.nonempty_of_mem_parts hg))
    obtain ⟨i, rfl⟩ := card_eq_one.mp he
    exact ⟨{i}, Finpartition.mem_bot_iff.mpr ⟨i, mem_univ i, rfl⟩, Subset.rfl⟩
  have hs : (∑ g ∈ σ.parts, 1) < ∑ g ∈ σ.parts, g.card :=
    sum_lt_sum (fun g hg => card_pos.mpr (σ.nonempty_of_mem_parts hg)) hex
  rw [sum_const, Nat.nsmul_eq_mul, mul_one, σ.sum_card_parts, card_univ, Fintype.card_coe] at hs
  have hcard : (coagulate σ).card ≤ σ.parts.card :=
    (card_le_card (erase_subset _ _)).trans card_image_le
  exact hcard.trans_lt hs

end Rhone.Coalescent.TwoLocusMultipleMerger
