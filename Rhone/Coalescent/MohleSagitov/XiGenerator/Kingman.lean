/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.GeneratorExpansion
public import Rhone.Coalescent.KingmanRestriction

/-! # The Kingman component of a Xi generator as a singleton-elimination expansion -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open Finset
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition

section Kingman

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
def kingLaw (γ : L → ℕ) : ℝ := (partitionChain L).Q ⊥ (kerPartition γ)

open Classical in
/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
def kingLeaf (k : ℕ →₀ ℕ) : ℝ := if ∃ i, k = Finsupp.single i 2 then 1 else 0

/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
theorem kingLaw_restrict (γ : L → ℕ) (x : L) (hx : ∀ y, y ≠ x → γ y ≠ γ x) :
    kingLaw (fun y : {y : L // y ≠ x} => γ y.1) =
      kingLaw γ + ∑ i ∈ univ.image (fun y : {y : L // y ≠ x} => γ y.1),
        kingLaw (Function.update γ x i) := by
  have hfib := partitionChain_lumps_restrictAlong (Subtype.val : {y : L // y ≠ x} → L)
    (⊥ : Finpartition (univ : Finset L)) (kerPartition (fun y : {y : L // y ≠ x} => γ y.1))
  rw [restrictAlong_bot Subtype.val_injective] at hfib
  have := fiber_sum_decomp γ x hx (fun σ => (partitionChain L).Q ⊥ σ)
  rw [hfib] at this
  exact this

theorem ker_ne_bot_of_heavy (γ : L → ℕ) (hk : ∀ i, parentMapProfile γ i ≠ 1)
    (hh : ∃ i, 2 ≤ parentMapProfile γ i) : kerPartition γ ≠ ⊥ := by
  obtain ⟨i, hi⟩ := hh
  have hmem : i ∈ (parentMapProfile γ).support := Finsupp.mem_support_iff.mpr (by omega)
  rw [support_parentMapProfile] at hmem
  obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
  obtain ⟨b, hba, hγ⟩ := exists_other γ hk a
  intro h
  have h1 := (ker_part_eq_iff γ a b).mpr hγ.symm
  rw [h, part_bot, part_bot, Finset.singleton_inj] at h1
  exact hba h1.symm

/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
theorem ker_mem_merges_iff (γ : L → ℕ) (hk : ∀ i, parentMapProfile γ i ≠ 1) :
    kerPartition γ ∈ merges (⊥ : Finpartition (univ : Finset L)) ↔
      ∃ i, parentMapProfile γ = Finsupp.single i 2 := by
  constructor
  · intro hm
    obtain ⟨x, y, hxy, hσ⟩ := exists_pair_of_mem_merges hm
    obtain ⟨u, _, hu⟩ := Finpartition.mem_bot_iff.mp x.2
    obtain ⟨v, _, hv⟩ := Finpartition.mem_bot_iff.mp y.2
    have huv : u ≠ v := by
      intro h
      apply hxy
      apply Subtype.ext
      rw [← hu, ← hv, h]
    have hs := pair_subset_parts x y
    have hrel : ∀ c b : L, γ c = γ b ↔ ((c = u ∨ c = v) ∧ (b = u ∨ b = v)) ∨ b = c := by
      intro c b
      have h1 := mem_part_mergeBlocks (π := (⊥ : Finpartition (univ : Finset L))) hs
        (by simp) (a := c) (b := b)
      rw [← hσ, mem_part_kerPartition, part_bot, part_bot] at h1
      rw [h1, ← hu, ← hv]
      simp only [mem_insert, mem_singleton, Finset.singleton_inj]
    have hall : ∀ c, c = u ∨ c = v := by
      intro c
      obtain ⟨b, hbc, hb⟩ := exists_other γ hk c
      rcases (hrel c b).mp hb.symm with h | h
      · exact h.1
      · exact absurd h hbc
    have hγ : γ u = γ v := by
      rw [hrel u v]
      exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
    refine ⟨γ u, ?_⟩
    ext j
    rw [parentMapProfile_apply, parentMultiplicity, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finsupp.single_apply]
    by_cases hj : γ u = j
    · simp only [hj, ↓reduceIte]
      have : univ.filter (fun a => γ a = j) = {u, v} := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro ha
          exact hall a |>.imp id id
        · rintro (rfl | rfl)
          · exact hj
          · exact hγ.symm.trans hj
      rw [this, Finset.card_pair huv]
    · simp only [hj, ↓reduceIte]
      rw [Finset.card_eq_zero]
      ext a
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ha
      rcases hall a with rfl | rfl
      · exact hj ha
      · exact hj (hγ.trans ha)
  · rintro ⟨i, hi⟩
    have hγi : ∀ a, γ a = i := by
      intro a
      have h1 : parentMapProfile γ (γ a) ≠ 0 :=
        Finsupp.mem_support_iff.mp (gamma_mem_support γ a)
      by_contra hne
      have hne' : i ≠ γ a := fun h => hne h.symm
      rw [hi, Finsupp.single_apply] at h1
      exact h1 (by simp [hne'])
    have h2 : parentMapProfile γ i = 2 := by rw [hi]; simp
    rw [parentMapProfile_apply, parentMultiplicity, Nat.card_eq_fintype_card] at h2
    obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp
      (show (univ : Finset {a : L // γ a = i}).card = 2 by rw [Finset.card_univ]; exact h2)
    have huv' : ∀ x : {a : L // γ a = i}, x = u ∨ x = v := by
      intro x
      have hx := mem_univ x
      rw [huniv] at hx
      simpa using hx
    have hxy : blockOf (⊥ : Finpartition (univ : Finset L)) u.1 ≠
        blockOf (⊥ : Finpartition (univ : Finset L)) v.1 := by
      intro h
      apply huv
      apply Subtype.ext
      have := congrArg Subtype.val h
      simp only [blockOf, part_bot, Finset.singleton_inj] at this
      exact this
    have hmem := mergeBlocks_pair_mem_merges hxy
    have heq : kerPartition γ = mergeBlocks (⊥ : Finpartition (univ : Finset L))
        {(blockOf (⊥ : Finpartition (univ : Finset L)) u.1).1,
          (blockOf (⊥ : Finpartition (univ : Finset L)) v.1).1} := by
      apply finpartition_eq_of_mem_part_iff
      intro a b
      rw [mem_part_kerPartition,
        mem_part_mergeBlocks (pair_subset_parts _ _) (by simp)]
      have hA : ∀ c : L, (⊥ : Finpartition (univ : Finset L)).part c ∈
          ({(blockOf (⊥ : Finpartition (univ : Finset L)) u.1).1,
            (blockOf (⊥ : Finpartition (univ : Finset L)) v.1).1} : Finset (Finset L)) := by
        intro c
        rcases huv' ⟨c, hγi c⟩ with h | h
        · have hc : c = u.1 := congrArg Subtype.val h
          simp [blockOf, hc]
        · have hc : c = v.1 := congrArg Subtype.val h
          simp [blockOf, hc]
      exact ⟨fun _ => Or.inl ⟨hA a, hA b⟩, fun _ => (hγi a).trans (hγi b).symm⟩
    rw [heq]
    exact hmem

/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
theorem kingLaw_leaf (γ : L → ℕ) (hk : ∀ i, parentMapProfile γ i ≠ 1)
    (hh : ∃ i, 2 ≤ parentMapProfile γ i) : kingLaw γ = kingLeaf (parentMapProfile γ) := by
  have hne := ker_ne_bot_of_heavy γ hk hh
  have hQ : kingLaw γ = if kerPartition γ ∈ merges (⊥ : Finpartition (univ : Finset L))
      then 1 else 0 := by
    unfold kingLaw
    rw [partitionChain_Q]
    simp only [partitionQ, hne, ↓reduceIte, sub_zero]
  rw [hQ, kingLeaf]
  by_cases h : ∃ i, parentMapProfile γ = Finsupp.single i 2
  · simp only [(ker_mem_merges_iff γ hk).mpr h, h, ↓reduceIte]
  · have hm : kerPartition γ ∉ merges (⊥ : Finpartition (univ : Finset L)) :=
      fun hm => h ((ker_mem_merges_iff γ hk).mp hm)
    simp only [hm, h, ↓reduceIte]

end Kingman

section KingmanReduction

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
theorem partitionChain_Q_eq_kingLaw {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) :
    (partitionChain α).Q π σ = kingLaw (ancestralBlockParentMap hπσ) := by
  classical
  have hL := partitionChain_lumps_restrictAlong (blockRep π) π
    (kerPartition (ancestralBlockParentMap hπσ))
  rw [restrictAlong_blockRep_bot] at hL
  unfold kingLaw
  rw [← hL, Finset.sum_eq_single_of_mem σ
    (mem_filter.mpr ⟨mem_univ _, restrictAlong_blockRep_ker hπσ⟩)]
  intro σ' hσ' hne
  simp only [mem_filter, mem_univ, true_and] at hσ'
  by_cases hle : π ≤ σ'
  · exfalso
    apply hne
    apply eq_of_restrict_blockRep hle hπσ
    rw [hσ', restrictAlong_blockRep_ker hπσ]
  · by_contra hQ
    exact hle ((kingmanAncestral α).le_of_Q_ne_zero hQ)

end KingmanReduction

end Rhone.Coalescent.MohleSagitov.XiExpansion
