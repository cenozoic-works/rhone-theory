/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PositiveClockGenealogy

/-! # Common Kingman pair marks on absolute least block representatives -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.MarkovChain
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiBinaryColour (a b i : ℕ) : ℕ := if i = a ∨ i = b then 1 else 0

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiBinaryCoagulate {n : ℕ} (π : XiPrefixState n) (a b : ℕ) : XiPrefixState n :=
  xiLeastCoagulate π (xiBinaryColour a b)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiBinaryCoagulate_restrictAlong {m n : ℕ} (h : m ≤ n)
    (π : XiPrefixState n) (a b : ℕ) :
    restrictAlong (Fin.castLE h) (xiBinaryCoagulate π a b) =
      xiBinaryCoagulate (restrictAlong (Fin.castLE h) π) a b :=
  xiLeastCoagulate_restrictAlong h π (xiBinaryColour a b)

private theorem xiBinaryCoagulate_mem_part {n : ℕ} (π : XiPrefixState n)
    (a b : ℕ) (i j : Fin n) :
    j ∈ (xiBinaryCoagulate π a b).part i ↔
      ((xiLeastRepresentative π i).val = (xiLeastRepresentative π j).val) ∨
      (((xiLeastRepresentative π i).val = a ∨ (xiLeastRepresentative π i).val = b) ∧
        ((xiLeastRepresentative π j).val = a ∨ (xiLeastRepresentative π j).val = b)) := by
  classical
  rw [xiBinaryCoagulate, xiLeastCoagulate, Finpartition.mem_part_ofSetoid_iff_rel]
  change (paintboxRel (xiBinaryColour a b)).r (xiLeastRepresentative π i).val
    (xiLeastRepresentative π j).val ↔ _
  rw [paintboxRel_rel]
  unfold xiBinaryColour
  split_ifs <;> simp_all

private theorem xiLeastRepresentative_eq_iff_part_eq {n : ℕ} (π : XiPrefixState n)
    (i j : Fin n) :
    (xiLeastRepresentative π i).val = (xiLeastRepresentative π j).val ↔
      π.part i = π.part j := by
  have hi : xiLeastRepresentative π i ∈ π.part i := Finset.min'_mem _ _
  have hj : xiLeastRepresentative π j ∈ π.part j := Finset.min'_mem _ _
  constructor
  · intro h
    have he : xiLeastRepresentative π i = xiLeastRepresentative π j := Fin.ext h
    rw [he] at hi
    exact (π.part_eq_of_mem (π.part_mem.mpr (mem_univ j)) hj).symm.trans
      (π.part_eq_of_mem (π.part_mem.mpr (mem_univ i)) hi) |>.symm
  · intro h
    apply congrArg Fin.val
    apply le_antisymm
    · exact Finset.min'_le _ _ (h.symm ▸ hj)
    · exact Finset.min'_le _ _ (h ▸ hi)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiBinaryCoagulate_eq_self_of_outside {n : ℕ} (π : XiPrefixState n)
    (a b : ℕ) (hb : n ≤ b) : xiBinaryCoagulate π a b = π := by
  apply finpartition_eq_of_mem_part_iff
  intro i j
  rw [xiBinaryCoagulate_mem_part, mem_part_iff_part_eq, (eq_comm (a := π.part j) (b := π.part i)),
    ← xiLeastRepresentative_eq_iff_part_eq]
  have h₁ : (xiLeastRepresentative π i).val ≠ b :=
    ((xiLeastRepresentative π i).isLt.trans_le hb).ne
  have h₂ : (xiLeastRepresentative π j).val ≠ b :=
    ((xiLeastRepresentative π j).isLt.trans_le hb).ne
  simp only [h₁, h₂, or_false]
  exact or_iff_left_of_imp fun h => h.1.trans h.2.symm

private def xiBlockLeast {n : ℕ} (π : XiPrefixState n) (B : {s // s ∈ π.parts}) : Fin n :=
  B.val.min' (π.nonempty_of_mem_parts B.property)

private theorem xiBlockLeast_injective {n : ℕ} (π : XiPrefixState n) :
    Function.Injective (fun B => (xiBlockLeast π B).val) := by
  intro B C h
  have h₀ : xiBlockLeast π B = xiBlockLeast π C := Fin.ext h
  have hB : xiBlockLeast π C ∈ B.val :=
    h₀ ▸ Finset.min'_mem B.val (π.nonempty_of_mem_parts B.property)
  have hC : xiBlockLeast π C ∈ C.val := Finset.min'_mem C.val _
  exact Subtype.ext ((π.part_eq_of_mem B.property hB).symm.trans
    (π.part_eq_of_mem C.property hC))

private theorem xiBinaryCoagulate_eq_mergeBlocks {n : ℕ} (π : XiPrefixState n)
    (B C : {s // s ∈ π.parts}) :
    xiBinaryCoagulate π (xiBlockLeast π B).val (xiBlockLeast π C).val =
      mergeBlocks π {B.val,C.val} := by
  apply finpartition_eq_of_mem_part_iff
  intro i j
  rw [xiBinaryCoagulate_mem_part, mem_part_mergeBlocks (pair_subset_parts B C)
    (Finset.insert_nonempty _ _)]
  change ((xiBlockLeast π (blockOf π i)).val = (xiBlockLeast π (blockOf π j)).val ∨
    (_ ∧ _)) ↔ (π.part i ∈ {B.val,C.val} ∧ π.part j ∈ {B.val,C.val}) ∨ π.part j = π.part i
  have he (i : Fin n) (A : {s // s ∈ π.parts}) :
      (xiLeastRepresentative π i).val = (xiBlockLeast π A).val ↔ π.part i = A.val := by
    change (xiBlockLeast π (blockOf π i)).val = (xiBlockLeast π A).val ↔ _
    rw [(xiBlockLeast_injective π).eq_iff, Subtype.ext_iff]
    rfl
  simp only [← show ∀ i : Fin n, xiLeastRepresentative π i = xiBlockLeast π (blockOf π i)
      from fun _ => rfl, he, Finset.mem_insert, Finset.mem_singleton,
    xiLeastRepresentative_eq_iff_part_eq]
  tauto

private theorem xiBinaryCoagulate_eq_self_of_unrepresented {n : ℕ} (π : XiPrefixState n)
    (a b : ℕ) (h : a ∉ Set.range (fun B => (xiBlockLeast π B).val) ∨
      b ∉ Set.range (fun B => (xiBlockLeast π B).val)) : xiBinaryCoagulate π a b = π := by
  apply finpartition_eq_of_mem_part_iff
  intro i j
  rw [xiBinaryCoagulate_mem_part, mem_part_iff_part_eq, (eq_comm (a := π.part j) (b := π.part i)),
    ← xiLeastRepresentative_eq_iff_part_eq]
  rcases h with h | h
  · have h₁ (i : Fin n) : (xiLeastRepresentative π i).val ≠ a :=
      fun hi => h ⟨blockOf π i, hi⟩
    simp only [h₁, false_or]
    exact or_iff_left_of_imp fun h' => h'.1.trans h'.2.symm
  · have h₁ (i : Fin n) : (xiLeastRepresentative π i).val ≠ b :=
      fun hi => h ⟨blockOf π i, hi⟩
    simp only [h₁, or_false]
    exact or_iff_left_of_imp fun h' => h'.1.trans h'.2.symm

private theorem xiBinaryCoagulate_active {n : ℕ} (π : XiPrefixState n)
    {a b : ℕ} (hne : xiBinaryCoagulate π a b ≠ π) :
    ∃ B C : {s // s ∈ π.parts},
      (xiBlockLeast π B).val = a ∧ (xiBlockLeast π C).val = b ∧
        xiBinaryCoagulate π a b = mergeBlocks π {B.val,C.val} := by
  classical
  have h : a ∈ Set.range (fun B => (xiBlockLeast π B).val) ∧
      b ∈ Set.range (fun B => (xiBlockLeast π B).val) := by
    by_contra h
    exact hne (xiBinaryCoagulate_eq_self_of_unrepresented π a b (by tauto))
  obtain ⟨⟨B, hB⟩, C, hC⟩ := h
  exact ⟨B, C, hB, hC, hB ▸ hC ▸ xiBinaryCoagulate_eq_mergeBlocks π B C⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiBinaryPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiBinaryPairs_card (n : ℕ) : (xiBinaryPairs n).card = n.choose 2 := by
  simpa only [xiBinaryPairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

private theorem xiBinaryCoagulate_mem_merges {n : ℕ} (π : XiPrefixState n)
    {p : Fin n × Fin n} (hp : p ∈ xiBinaryPairs n)
    (hne : xiBinaryCoagulate π p.1.val p.2.val ≠ π) :
    xiBinaryCoagulate π p.1.val p.2.val ∈ merges π := by
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  obtain ⟨B, C, hB, hC, he⟩ := xiBinaryCoagulate_active π hne
  rw [he]
  exact mergeBlocks_pair_mem_merges (fun h =>
    hp'.ne (Fin.ext (hB.symm.trans (h ▸ hC))))

private theorem xiBinaryCoagulate_unique {n : ℕ} (π : XiPrefixState n)
    {p q : Fin n × Fin n} (hp : p ∈ xiBinaryPairs n) (hq : q ∈ xiBinaryPairs n)
    (hpne : xiBinaryCoagulate π p.1.val p.2.val ≠ π)
    (he : xiBinaryCoagulate π p.1.val p.2.val = xiBinaryCoagulate π q.1.val q.2.val) :
    p = q := by
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  obtain ⟨B, C, hB, hC, hleft⟩ := xiBinaryCoagulate_active π hpne
  obtain ⟨D, E, hD, hE, hright⟩ := xiBinaryCoagulate_active π (he ▸ hpne)
  have hBC : B.val ≠ C.val := fun h =>
    hp'.ne (Fin.ext (hB.symm.trans ((Subtype.ext h : B = C) ▸ hC)))
  have hDE : D.val ≠ E.val := fun h =>
    hq'.ne (Fin.ext (hD.symm.trans ((Subtype.ext h : D = E) ▸ hE)))
  have hset : ({B.val,C.val} : Finset (Finset (Fin n))) = {D.val,E.val} := by
    rw [← parts_sdiff_parts_mergeBlocks (pair_subset_parts B C) (card_pair hBC),
      ← parts_sdiff_parts_mergeBlocks (pair_subset_parts D E) (card_pair hDE)]
    rw [← hleft, ← hright, he]
  have hBmem : B.val = D.val ∨ B.val = E.val := by
    have hb : B.val ∈ ({B.val,C.val} : Finset (Finset (Fin n))) := mem_insert_self _ _
    rwa [hset, mem_insert, mem_singleton] at hb
  have hCmem : C.val = D.val ∨ C.val = E.val := by
    have hc : C.val ∈ ({B.val,C.val} : Finset (Finset (Fin n))) :=
      mem_insert_of_mem (mem_singleton_self _)
    rwa [hset, mem_insert, mem_singleton] at hc
  rcases hBmem with hbd | hbe <;> rcases hCmem with hcd | hce
  · exact (hBC (hbd.trans hcd.symm)).elim
  · have h₁ : p.1 = q.1 := Fin.ext (hB.symm.trans ((Subtype.ext hbd : B = D) ▸ hD))
    have h₂ : p.2 = q.2 := Fin.ext (hC.symm.trans ((Subtype.ext hce : C = E) ▸ hE))
    exact Prod.ext h₁ h₂
  · have h₁ : p.1 = q.2 := Fin.ext (hB.symm.trans ((Subtype.ext hbe : B = E) ▸ hE))
    have h₂ : p.2 = q.1 := Fin.ext (hC.symm.trans ((Subtype.ext hcd : C = D) ▸ hD))
    rw [h₁, h₂] at hp'
    exact (not_lt_of_gt hp' hq').elim
  · exact (hBC (hbe.trans hce.symm)).elim

private theorem exists_xiBinaryCoagulate_of_mem_merges {n : ℕ} {π σ : XiPrefixState n}
    (h : σ ∈ merges π) :
    ∃ p ∈ xiBinaryPairs n, xiBinaryCoagulate π p.1.val p.2.val = σ := by
  obtain ⟨B, C, hBC, rfl⟩ := exists_pair_of_mem_merges h
  have hne : xiBlockLeast π B ≠ xiBlockLeast π C := fun h => hBC
    (xiBlockLeast_injective π (congrArg Fin.val h))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨(xiBlockLeast π B, xiBlockLeast π C), mem_filter.mpr ⟨mem_univ _, hlt⟩,
      xiBinaryCoagulate_eq_mergeBlocks π B C⟩
  · refine ⟨(xiBlockLeast π C, xiBlockLeast π B), mem_filter.mpr ⟨mem_univ _, hgt⟩, ?_⟩
    rw [xiBinaryCoagulate_eq_mergeBlocks, pair_comm]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiBinaryPairs_count_transition {n : ℕ} (π σ : XiPrefixState n) (hne : σ ≠ π) :
    ((xiBinaryPairs n).filter fun p => xiBinaryCoagulate π p.1.val p.2.val = σ).card =
      if σ ∈ merges π then 1 else 0 := by
  classical
  by_cases h : σ ∈ merges π
  · rw [ite_eq_left h]
    obtain ⟨p, hp, hep⟩ := exists_xiBinaryCoagulate_of_mem_merges h
    refine card_eq_one.mpr ⟨p, ?_⟩
    ext q
    simp only [mem_filter, mem_singleton]
    refine ⟨fun hq => xiBinaryCoagulate_unique π hq.1 hp (hne ∘ hq.2.symm.trans)
      (hq.2.trans hep.symm), fun hq => hq.symm ▸ ⟨hp, hep⟩⟩
  · rw [ite_eq_right h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact h (he ▸ xiBinaryCoagulate_mem_merges π hp (hne ∘ he.symm.trans))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiBinaryPairs_rate_generator {n : ℕ} (π σ : XiPrefixState n) :
    (partitionChain (Fin n)).Q π σ =
      ∑ p ∈ xiBinaryPairs n,
        ((if xiBinaryCoagulate π p.1.val p.2.val = σ then 1 else 0) -
          (if σ = π then 1 else 0)) := by
  classical
  have hoff (τ : XiPrefixState n) (hne : τ ≠ π) :
      (partitionChain (Fin n)).Q π τ =
        ∑ p ∈ xiBinaryPairs n,
          ((if xiBinaryCoagulate π p.1.val p.2.val = τ then 1 else 0) -
            (if τ = π then 1 else 0)) := by
    simp only [partitionChain_Q, partitionQ, hne, ite_false, sub_zero, sum_boole,
      xiBinaryPairs_count_transition π τ hne]
    split_ifs <;> norm_num
  by_cases hne : σ ≠ π
  · exact hoff σ hne
  · have heq : σ = π := not_not.mp hne
    subst σ
    have hz : ∑ τ : XiPrefixState n, ∑ p ∈ xiBinaryPairs n,
        ((if xiBinaryCoagulate π p.1.val p.2.val = τ then (1 : ℝ) else 0) -
          (if τ = π then 1 else 0)) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro p _
      simp [sum_sub_distrib, eq_comm]
    rw [← add_sum_erase univ _ (mem_univ π)] at hz
    have hc := (partitionChain (Fin n)).row_sum π
    rw [← add_sum_erase univ _ (mem_univ π)] at hc
    have he : ∑ τ ∈ univ.erase π, (partitionChain (Fin n)).Q π τ =
        ∑ τ ∈ univ.erase π, ∑ p ∈ xiBinaryPairs n,
          ((if xiBinaryCoagulate π p.1.val p.2.val = τ then (1 : ℝ) else 0) -
            (if τ = π then 1 else 0)) :=
      sum_congr rfl fun τ hτ => hoff τ (ne_of_mem_erase hτ)
    linarith

end Rhone.Coalescent.ExchangeablePartition
