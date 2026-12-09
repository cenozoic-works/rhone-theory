/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PositiveClockGenealogy

/-! # Prefix-compatible ranks of initial partition blocks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Coalescent

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiInitialRepresentatives {n : ℕ} (π : XiPrefixState n) : Finset ℕ :=
  Finset.univ.image fun i : Fin n => (xiLeastRepresentative π i).val

private theorem leastRepresentative_mem {n : ℕ} (π : XiPrefixState n) (i : Fin n) :
    xiLeastRepresentative π i ∈ π.part i := min'_mem _ _

private theorem leastRepresentative_part {n : ℕ} (π : XiPrefixState n) (i : Fin n) :
    π.part (xiLeastRepresentative π i) = π.part i :=
  π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ i)) (leastRepresentative_mem π i)

private theorem leastRepresentative_eq_iff {n : ℕ} (π : XiPrefixState n) (i j : Fin n) :
    xiLeastRepresentative π i = xiLeastRepresentative π j ↔ π.part i = π.part j := by
  constructor
  · intro h
    exact (leastRepresentative_part π i).symm.trans (h ▸ leastRepresentative_part π j)
  · intro h
    exact le_antisymm (Finset.min'_le _ _ (h.symm ▸ leastRepresentative_mem π j))
      (Finset.min'_le _ _ (h ▸ leastRepresentative_mem π i))

private theorem leastRepresentative_idem {n : ℕ} (π : XiPrefixState n) (i : Fin n) :
    xiLeastRepresentative π (xiLeastRepresentative π i) = xiLeastRepresentative π i :=
  (leastRepresentative_eq_iff π _ _).mpr (leastRepresentative_part π i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialRepresentatives_restrictAlong {m n : ℕ} (h : m ≤ n) (π : XiPrefixState n) :
    xiInitialRepresentatives (restrictAlong (Fin.castLE h) π) =
      (xiInitialRepresentatives π).filter (fun a => a < m) := by
  ext a
  simp only [xiInitialRepresentatives, mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨Fin.castLE h i, ?_⟩, Fin.isLt _⟩
    exact (congrArg Fin.val (xiLeastRepresentative_restrictAlong h π i)).symm
  · rintro ⟨⟨i, rfl⟩, hm⟩
    let j : Fin m := ⟨(xiLeastRepresentative π i).val, hm⟩
    refine ⟨j, ?_⟩
    have he : Fin.castLE h j = xiLeastRepresentative π i := Fin.ext rfl
    have hr := congrArg Fin.val (xiLeastRepresentative_restrictAlong h π j)
    rw [he, leastRepresentative_idem] at hr
    exact hr

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiFinsetRankNat (S : Finset ℕ) (x : ℕ) := (S.filter (· < x)).card

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiFinsetRankNat_lt_card {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    xiFinsetRankNat S x < S.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hmem : x ∈ S.filter (· < x) := he.symm ▸ hx
  exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2

private theorem xiFinsetRankNat_strict {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hxy : x < y) :
    xiFinsetRankNat S x < xiFinsetRankNat S y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hlt.trans hxy⟩
  · intro h
    have hy : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    have hmem : x ∈ S.filter (· < x) := h.symm ▸ hy
    exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiFinsetRank (S : Finset ℕ) (x : S) : Fin S.card :=
  ⟨xiFinsetRankNat S x.val, xiFinsetRankNat_lt_card x.property⟩

private theorem xiFinsetRank_injective (S : Finset ℕ) : Function.Injective (xiFinsetRank S) := by
  intro x y h
  apply Subtype.ext
  have he := congrArg Fin.val h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hx | hy
  · exact (ne_of_lt (xiFinsetRankNat_strict x.property hx)) he
  · exact (ne_of_lt (xiFinsetRankNat_strict y.property hy)) he.symm

private theorem xiFinsetRank_surjective (S : Finset ℕ) : Function.Surjective (xiFinsetRank S) := by
  apply (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by simp : Fintype.card ↥S = Fintype.card (Fin S.card)))).mp
  exact xiFinsetRank_injective S

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiInitialBlockRank {n : ℕ} (π : XiPrefixState n) (i : Fin n) :
    Fin (xiInitialRepresentatives π).card :=
  xiFinsetRank (xiInitialRepresentatives π)
    ⟨(xiLeastRepresentative π i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockRank_eq_iff {n : ℕ} (π : XiPrefixState n) (i j : Fin n) :
    xiInitialBlockRank π i = xiInitialBlockRank π j ↔ π.part i = π.part j := by
  constructor
  · intro h
    have he := congrArg (fun a : xiInitialRepresentatives π => a.val)
      (xiFinsetRank_injective _ h)
    exact (leastRepresentative_eq_iff π i j).mp (Fin.ext he)
  · intro h
    have he := congrArg Fin.val ((leastRepresentative_eq_iff π i j).mpr h)
    exact congrArg (xiFinsetRank _) (Subtype.ext he)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockRank_surjective {n : ℕ} (π : XiPrefixState n) :
    Function.Surjective (xiInitialBlockRank π) := by
  intro i
  obtain ⟨⟨a, ha⟩, he⟩ := xiFinsetRank_surjective (xiInitialRepresentatives π) i
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
  refine ⟨j, ?_⟩
  exact (congrArg (xiFinsetRank _) (Subtype.ext hj)).trans he

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialRepresentatives_card_restrictAlong_le {m n : ℕ} (h : m ≤ n)
    (π : XiPrefixState n) :
    (xiInitialRepresentatives (restrictAlong (Fin.castLE h) π)).card ≤
      (xiInitialRepresentatives π).card := by
  rw [xiInitialRepresentatives_restrictAlong h π]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockRank_restrictAlong {m n : ℕ} (h : m ≤ n) (π : XiPrefixState n)
    (i : Fin m) :
    Fin.castLE (xiInitialRepresentatives_card_restrictAlong_le h π)
      (xiInitialBlockRank (restrictAlong (Fin.castLE h) π) i) =
      xiInitialBlockRank π (Fin.castLE h i) := by
  apply Fin.ext
  have he := congrArg Fin.val (xiLeastRepresentative_restrictAlong h π i)
  change (xiLeastRepresentative (restrictAlong (Fin.castLE h) π) i).val =
    (xiLeastRepresentative π (Fin.castLE h i)).val at he
  let x := (xiLeastRepresentative (restrictAlong (Fin.castLE h) π) i).val
  have hx : x < m := (xiLeastRepresentative (restrictAlong (Fin.castLE h) π) i).isLt
  change xiFinsetRankNat (xiInitialRepresentatives (restrictAlong (Fin.castLE h) π)) x =
    xiFinsetRankNat (xiInitialRepresentatives π) (xiLeastRepresentative π (Fin.castLE h i)).val
  rw [← he, xiInitialRepresentatives_restrictAlong h π]
  unfold xiFinsetRankNat
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, hb⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨ha, hb.trans hx⟩, hb⟩⟩

end Rhone.Coalescent.ExchangeablePartition
