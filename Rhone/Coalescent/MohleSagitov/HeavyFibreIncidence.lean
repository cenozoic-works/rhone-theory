/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.TwoPairOccupancyCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-! # Incidence identities for the heavy fibres of a finite map -/

@[expose] public section

namespace Rhone.Coalescent

open Finset

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G] [DecidableEq A]

def familyFibre (g : A → G) (c : G) : Finset A :=
  univ.filter (fun a => g a = c)

omit [Fintype G] [DecidableEq A] in
@[simp] theorem mem_familyFibre {g : A → G} {c : G} {a : A} :
    a ∈ familyFibre g c ↔ g a = c := by simp [familyFibre]

def heavyFibreSets (g : A → G) : Finset (Finset A) :=
  (univ.filter fun c => 2 ≤ (familyFibre g c).card).image (familyFibre g)

theorem mem_heavyFibreSets {g : A → G} {s : Finset A} :
    s ∈ heavyFibreSets g ↔ ∃ c, 2 ≤ (familyFibre g c).card ∧ familyFibre g c = s := by
  simp [heavyFibreSets]

theorem card_heavyFibreSets (g : A → G) :
    (heavyFibreSets g).card = Fintype.card (HeavyFamily g) := by
  unfold heavyFibreSets
  have hi : Set.InjOn (familyFibre g)
      {c | c ∈ (univ.filter fun c => 2 ≤ (familyFibre g c).card)} := by
    intro c hc d _ he
    have hn := (mem_filter.1 hc).2
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (familyFibre g c).card)
    exact (mem_familyFibre.1 ha).symm.trans (mem_familyFibre.1 (he ▸ ha))
  rw [card_image_of_injOn hi]
  unfold HeavyFamily
  simp_rw [Fintype.card_subtype]
  rfl

theorem fibre_eq_of_mem_heavyFibreSets {g : A → G} {s : Finset A}
    (hs : s ∈ heavyFibreSets g) {a : A} (ha : a ∈ s) :
    s = familyFibre g (g a) := by
  obtain ⟨c, _, rfl⟩ := mem_heavyFibreSets.mp hs
  rw [mem_familyFibre] at ha
  rw [ha]

theorem sum_superset_heavyFibreSets (g : A → G) (s : Finset A) (hs : 2 ≤ s.card)
    {a : A} (ha : a ∈ s) (r : ℝ) :
    (∑ t with s ⊆ t, if t ∈ heavyFibreSets g then r else 0) =
      if ∀ b ∈ s, g b = g a then r else 0 := by
  classical
  let t := familyFibre g (g a)
  by_cases h : ∀ b ∈ s, g b = g a
  · have ht : s ⊆ t := fun b hb => mem_familyFibre.2 (h b hb)
    have hmem : t ∈ heavyFibreSets g :=
      mem_heavyFibreSets.2 ⟨g a, hs.trans (card_le_card ht), rfl⟩
    rw [ite_eq_left h, sum_eq_single t]
    · exact ite_eq_left hmem
    · intro u hu hne
      apply ite_eq_right
      intro hu'
      exact hne (fibre_eq_of_mem_heavyFibreSets hu' ((mem_filter.1 hu).2 ha))
    · intro hnot
      exact (hnot (mem_filter.2 ⟨mem_univ _, ht⟩)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro u hu
    apply ite_eq_right
    intro hmem
    have hsub := (mem_filter.1 hu).2
    have he := fibre_eq_of_mem_heavyFibreSets hmem (hsub ha)
    exact h (fun b hb => mem_familyFibre.1 (he ▸ hsub hb))

omit [Fintype G] [DecidableEq G] in
theorem eq_of_superset_sums_eq (f g : Finset A → ℝ)
    (h : ∀ s : Finset A, 2 ≤ s.card → (∑ t with s ⊆ t, f t) = ∑ t with s ⊆ t, g t)
    (s : Finset A) (hs : 2 ≤ s.card) : f s = g s := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = (Fintype.card A - s.card) := ⟨_, rfl⟩
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    let U := univ.filter (fun t : Finset A => s ⊆ t)
    have hU : s ∈ U := mem_filter.2 ⟨mem_univ _, Subset.rfl⟩
    have hz : (∑ t ∈ U.erase s, f t) = ∑ t ∈ U.erase s, g t := by
      apply sum_congr rfl
      intro t ht
      have hst := (mem_filter.1 (mem_of_mem_erase ht)).2
      have hc : s.card < t.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hst, (ne_of_mem_erase ht).symm⟩)
      exact ih (Fintype.card A - t.card) (by have := card_le_univ t; omega) t
        (hs.trans (card_le_card hst)) rfl
    have hsum := h s hs
    change (∑ t ∈ U, f t) = ∑ t ∈ U, g t at hsum
    rw [← sum_erase_add U f hU, ← sum_erase_add U g hU, hz] at hsum
    exact add_left_cancel hsum

end Rhone.Coalescent
