/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.InitialBlockRanks

/-! # Pulling back a partition of initial block ranks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Coalescent

private theorem eq_of_finpartitionSetoid_eq {n : ℕ} {a b : XiPrefixState n}
    (h : finpartitionSetoid a = finpartitionSetoid b) : a = b := by
  have he := congrArg finitePartitionOfSetoid h
  simpa only [finitePartitionOfSetoid_finpartitionSetoid] using he

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiInitialRankSection {n : ℕ} (π : XiPrefixState n) :
    Fin (xiInitialRepresentatives π).card ↪ Fin n :=
  ⟨(xiInitialBlockRank_surjective π).hasRightInverse.choose,
    (xiInitialBlockRank_surjective π).hasRightInverse.choose_spec.injective⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockRank_section {n : ℕ} (π : XiPrefixState n)
    (i : Fin (xiInitialRepresentatives π).card) :
    xiInitialBlockRank π (xiInitialRankSection π i) = i :=
  (xiInitialBlockRank_surjective π).hasRightInverse.choose_spec i

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiInitialBlockPullback {n : ℕ} (π : XiPrefixState n)
    (q : XiPrefixState (xiInitialRepresentatives π).card) : XiPrefixState n :=
  finitePartitionOfSetoid (Setoid.comap (xiInitialBlockRank π) (finpartitionSetoid q))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockPullback_restrictAlong {m n : ℕ} (h : m ≤ n) (π : XiPrefixState n)
    (q : XiPrefixState (xiInitialRepresentatives π).card) :
    restrictAlong (Fin.castLE h) (xiInitialBlockPullback π q) =
      xiInitialBlockPullback (restrictAlong (Fin.castLE h) π)
        (restrictAlong (Fin.castLE (xiInitialRepresentatives_card_restrictAlong_le h π)) q) := by
  let e := Fin.castLEEmb h
  let π' := restrictAlong (Fin.castLE h) π
  let e' : Fin (xiInitialRepresentatives π').card ↪ Fin (xiInitialRepresentatives π).card :=
    Fin.castLEEmb (xiInitialRepresentatives_card_restrictAlong_le h π)
  change restrictAlong e (xiInitialBlockPullback π q) =
    xiInitialBlockPullback π' (restrictAlong e' q)
  apply eq_of_finpartitionSetoid_eq
  rw [finpartitionSetoid_restrictAlong e (xiInitialBlockPullback π q), xiInitialBlockPullback,
    xiInitialBlockPullback, finpartitionSetoid_finitePartitionOfSetoid,
    finpartitionSetoid_finitePartitionOfSetoid]
  apply Setoid.ext
  intro a b
  let x := xiInitialBlockRank π' a
  let y := xiInitialBlockRank π' b
  have he := finpartitionSetoid_restrictAlong e' q
  have hy : (finpartitionSetoid (restrictAlong e' q)).r x y ↔
      (finpartitionSetoid q).r (e' x) (e' y) :=
    Iff.of_eq (congrArg (fun S : Setoid (Fin (xiInitialRepresentatives π').card) => S.r x y) he)
  change (finpartitionSetoid q).r (xiInitialBlockRank π (Fin.castLE h a))
      (xiInitialBlockRank π (Fin.castLE h b)) ↔
    (finpartitionSetoid (restrictAlong e' q)).r x y
  rw [hy]
  have h1 : e' x = xiInitialBlockRank π (Fin.castLE h a) :=
    xiInitialBlockRank_restrictAlong h π a
  have h2 : e' y = xiInitialBlockRank π (Fin.castLE h b) :=
    xiInitialBlockRank_restrictAlong h π b
  rw [h1, h2]

private theorem coarsened_part_eq {n : ℕ} {π σ : XiPrefixState n} (h : π ≤ σ)
    {a b : Fin n} (he : π.part a = π.part b) : σ.part a = σ.part b := by
  obtain ⟨B, hB, hsub⟩ := h (π.part_mem.mpr (Finset.mem_univ a))
  have ha : a ∈ π.part a := π.mem_part (Finset.mem_univ a)
  have hb : b ∈ π.part a := he.symm ▸ π.mem_part (Finset.mem_univ b)
  exact ((σ.part_eq_iff_mem hB).mpr (hsub ha)).trans
    ((σ.part_eq_iff_mem hB).mpr (hsub hb)).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockPullback_restrict_representatives {n : ℕ} {π σ : XiPrefixState n}
    (h : π ≤ σ) :
    xiInitialBlockPullback π (restrictAlong (xiInitialRankSection π) σ) = σ := by
  apply eq_of_finpartitionSetoid_eq
  rw [xiInitialBlockPullback, finpartitionSetoid_finitePartitionOfSetoid,
    finpartitionSetoid_restrictAlong]
  ext a b
  let e := xiInitialRankSection π
  let r := xiInitialBlockRank π
  have he (i : Fin n) : σ.part (e (r i)) = σ.part i :=
    coarsened_part_eq h ((xiInitialBlockRank_eq_iff π _ _).mp (xiInitialBlockRank_section π (r i)))
  change σ.part (e (r a)) = σ.part (e (r b)) ↔ σ.part a = σ.part b
  rw [he, he]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem restrictAlong_xiInitialRankSection_self {n : ℕ} (π : XiPrefixState n) :
    restrictAlong (xiInitialRankSection π) π = ⊥ := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [part_restrictAlong, mem_pullBlock]
  have hr : xiInitialBlockRank π (xiInitialRankSection π a) = a :=
    xiInitialBlockRank_section π a
  have hr' : xiInitialBlockRank π (xiInitialRankSection π b) = b :=
    xiInitialBlockRank_section π b
  have he : xiInitialRankSection π b ∈ π.part (xiInitialRankSection π a) ↔ b = a := by
    rw [mem_part_iff_part_eq, ← xiInitialBlockRank_eq_iff, hr, hr']
  rw [he]
  obtain ⟨j, _, hj⟩ := Finpartition.mem_bot_iff.mp
    ((⊥ : XiPrefixState (xiInitialRepresentatives π).card).part_mem.mpr (Finset.mem_univ a))
  have ha := (⊥ : XiPrefixState (xiInitialRepresentatives π).card).mem_part (Finset.mem_univ a)
  rw [← hj, Finset.mem_singleton] at ha ⊢
  rw [ha]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiInitialBlockPullback_bot {n : ℕ} (π : XiPrefixState n) :
    xiInitialBlockPullback π ⊥ = π := by
  rw [← restrictAlong_xiInitialRankSection_self π]
  exact xiInitialBlockPullback_restrict_representatives le_rfl

end Rhone.Coalescent.ExchangeablePartition
