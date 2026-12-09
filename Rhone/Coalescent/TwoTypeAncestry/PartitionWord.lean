/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.MultiBlockMergerRecognition
public import Rhone.MarkovChain.TwoTypeAncestry.FixedWordMerger

/-! # Correspondence of typed parent assignments and partition mergers -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.MarkovChain TwoTypeCapture

variable {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (univ : Finset α))

noncomputable def excursionBlockIndex : {B // B ∈ π.parts} ≃ Fin π.parts.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe π.parts)

noncomputable def excursionParentPartition
    (g : Fin π.parts.card → ℕ) : Finpartition (univ : Finset α) :=
  kerPartition (fun a => g (excursionBlockIndex π (blockOf π a)))

noncomputable def excursionBlock (i : Fin π.parts.card) : Finset α :=
  ((excursionBlockIndex π).symm i).val

theorem excursionBlock_injective : Function.Injective (excursionBlock π) :=
  Subtype.val_injective.comp (excursionBlockIndex π).symm.injective

noncomputable def excursionBlockIndices (s : Finset (Finset α)) : Finset (Fin π.parts.card) :=
  univ.filter fun i => excursionBlock π i ∈ s

theorem mem_excursionBlockIndices (s : Finset (Finset α)) (i : Fin π.parts.card) :
    i ∈ excursionBlockIndices π s ↔ excursionBlock π i ∈ s := by
  simp [excursionBlockIndices]

theorem excursionBlockIndices_card {s : Finset (Finset α)} (hs : s ⊆ π.parts) :
    (excursionBlockIndices π s).card = s.card := by
  have he : (excursionBlockIndices π s).image (excursionBlock π) = s := by
    ext C
    constructor
    · rintro h
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact (mem_excursionBlockIndices π s i).1 hi
    · intro hC
      let C' : {B // B ∈ π.parts} := ⟨C, hs hC⟩
      have hi : excursionBlock π ((excursionBlockIndex π) C') = C := by
        simp [excursionBlock, C']
      exact mem_image.2 ⟨_, (mem_excursionBlockIndices π s _).2 (hi ▸ hC), hi⟩
  calc
    _ = ((excursionBlockIndices π s).image (excursionBlock π)).card :=
      (card_image_of_injective _ (excursionBlock_injective π)).symm
    _ = _ := congrArg Finset.card he

theorem excursionParentPartition_eq_mergeBlocks_iff (g : Fin π.parts.card → ℕ)
    {s : Finset (Finset α)} (hs : s ⊆ π.parts) (hne : s.Nonempty) :
    excursionParentPartition π g = mergeBlocks π s ↔
      ∀ i j, g i = g j ↔ i = j ∨
        (i ∈ excursionBlockIndices π s ∧ j ∈ excursionBlockIndices π s) := by
  rw [excursionParentPartition,
    kerPartition_blockOf_eq_mergeBlocks_iff (fun x => g (excursionBlockIndex π x)) hs hne]
  constructor
  · intro h i j
    have hh := h ((excursionBlockIndex π).symm i) ((excursionBlockIndex π).symm j)
    simpa [mem_excursionBlockIndices, excursionBlock] using hh
  · intro h x y
    have hh := h ((excursionBlockIndex π) x) ((excursionBlockIndex π) y)
    simpa [mem_excursionBlockIndices, excursionBlock] using hh

theorem excursionParentPartition_of_marked_relation (g : Fin π.parts.card → ℕ)
    (M : Fin π.parts.card → Prop)
    (hg : ∀ i j, g i = g j ↔ i = j ∨ (M i ∧ M j)) :
    excursionParentPartition π g = π ∨
      ∃ s ∈ mergeSets π, excursionParentPartition π g = mergeBlocks π s := by
  classical
  let I : Finset (Fin π.parts.card) := univ.filter M
  let s := I.image (excursionBlock π)
  have hs : s ⊆ π.parts := by
    intro B hB
    obtain ⟨i, _, rfl⟩ := mem_image.1 hB
    exact ((excursionBlockIndex π).symm i).property
  have hmarks (i : Fin π.parts.card) : i ∈ excursionBlockIndices π s ↔ M i := by
    rw [mem_excursionBlockIndices, show s = I.image (excursionBlock π) from rfl, mem_image]
    constructor
    · rintro ⟨j, hj, hij⟩
      have he : j = i := excursionBlock_injective π hij
      exact (mem_filter.1 (he ▸ hj)).2
    · intro hi
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
  by_cases htwo : 2 ≤ s.card
  · right
    refine ⟨s, mem_mergeSets.2 ⟨hs, htwo⟩, ?_⟩
    apply (excursionParentPartition_eq_mergeBlocks_iff π g hs (card_pos.1 (by omega))).2
    intro i j
    rw [hmarks i, hmarks j]
    exact hg i j
  · left
    unfold excursionParentPartition
    apply kerPartition_blockOf_of_injective (fun x => g (excursionBlockIndex π x))
    apply Function.Injective.comp _ (excursionBlockIndex π).injective
    intro i j he
    rcases (hg i j).1 he with hij | h
    · exact hij
    have hcard : I.card ≤ 1 := by
      rw [← card_image_of_injective I (excursionBlock_injective π)]
      change s.card ≤ 1
      omega
    exact (card_le_one.1 hcard) i (mem_filter.2 ⟨mem_univ _, h.1⟩) j
      (mem_filter.2 ⟨mem_univ _, h.2⟩)

noncomputable def capturePartitionEntry (x : ℝ) (σ : Finpartition (univ : Finset α)) : ℝ :=
  ∑ s ∈ mergeSets π, if mergeBlocks π s = σ then x ^ s.card * (1 - x) ^ (π.parts.card - s.card)
    else 0

theorem capturePartitionEntry_of_merge (x : ℝ) {s : Finset (Finset α)} (hs : s ∈ mergeSets π) :
    capturePartitionEntry π x (mergeBlocks π s) =
      x ^ s.card * (1 - x) ^ (π.parts.card - s.card) := by
  unfold capturePartitionEntry
  rw [sum_eq_single s]
  · simp
  · intro t ht hne
    exact ite_eq_right (fun h => hne (mergeBlocks_injOn_mergeSets π ht hs h))
  · exact fun h => False.elim (h hs)

theorem capturePartitionEntry_eq_zero (x : ℝ) (σ : Finpartition (univ : Finset α))
    (h : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ σ) :
    capturePartitionEntry π x σ = 0 := by
  unfold capturePartitionEntry
  exact sum_eq_zero fun s hs => ite_eq_right (h s hs)

theorem prod_excursionBlockIndices (x : ℝ) {s : Finset (Finset α)} (hs : s ⊆ π.parts) :
    (∏ i : Fin π.parts.card, if i ∈ excursionBlockIndices π s then x else 1 - x) =
      x ^ s.card * (1 - x) ^ (π.parts.card - s.card) := by
  let I := excursionBlockIndices π s
  change (∏ i : Fin π.parts.card, if i ∈ I then x else 1 - x) = _
  have hcard : I.card = s.card := excursionBlockIndices_card π hs
  have hyes : (univ.filter (fun i => i ∈ I)) = I := by ext i; simp
  have hno : (univ.filter (fun i => i ∉ I)) = univ \ I := by ext i; simp
  rw [Finset.prod_ite, hyes, hno, prod_const, prod_const, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, hcard]

section ChoiceLaw

variable {m N : ℕ} {l h : Fin (m + 1) → ℕ} (hN : 0 < N)
  (hl : ∀ t, 0 < l t) (hh : ∀ t, 0 < h t) (pL pH : Fin (m + 1) → unitInterval)

noncomputable def excursionOutputPartition
    (ω : Fin π.parts.card → ExcursionColumn l h N) : Finpartition (univ : Finset α) :=
  excursionParentPartition π
    (finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1)) (quietTable ω))

theorem choiceLaw_partition_diff_le (hFounder : h (Fin.last m) = 1)
    (σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π) :
    |(choiceLaw (b := π.parts.card) hN hl hh pL pH).real {ω | excursionOutputPartition π ω = σ} -
      capturePartitionEntry π (1 - ∏ t, (1 - (pL t : ℝ))) σ| ≤
      (∑ t : Fin (m + 1), (π.parts.card : ℝ) ^ 2 * (l t : ℝ)⁻¹) +
        (∑ t : Fin (m + 1), if t.val = 0 then 0 else (π.parts.card : ℝ) * (1 - (pH t : ℝ))) +
        (π.parts.card : ℝ) ^ 2 * (N : ℝ)⁻¹ := by
  classical
  by_cases ha : ∃ s ∈ mergeSets π, mergeBlocks π s = σ
  · obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨hsub, hcard⟩ := mem_mergeSets.1 hs
    let I := excursionBlockIndices π s
    have hI : 1 < I.card := by rw [excursionBlockIndices_card π hsub]; omega
    obtain ⟨a, ha, d, hd, had⟩ := one_lt_card.1 hI
    have he : {ω : Fin π.parts.card → ExcursionColumn l h N |
          excursionOutputPartition π ω = mergeBlocks π s} =
        {ω | ∀ i j, (finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
            (quietTable ω) i = finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1))
            (quietTable ω) j) ↔ i = j ∨ (i ∈ I ∧ j ∈ I)} := by
      ext ω
      exact excursionParentPartition_eq_mergeBlocks_iff π _ hsub (card_pos.1 (by omega))
    have H := choiceLaw_exactMerger_diff_le hN hl hh pL pH hFounder I ha hd had
    rw [he, capturePartitionEntry_of_merge π _ hs]
    have hp := prod_excursionBlockIndices π (1 - ∏ t, (1 - (pL t : ℝ))) hsub
    simp only [sub_sub_cancel] at hp
    simpa only [I, hp, sub_sub_cancel] using H
  · have hzero : capturePartitionEntry π (1 - ∏ t, (1 - (pL t : ℝ))) σ = 0 :=
      capturePartitionEntry_eq_zero π _ σ (fun s hs h => ha ⟨s, hs, h⟩)
    rw [hzero, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine (measureReal_mono ?_).trans (choiceLaw_wrongMerger_le hN hl hh pL pH hFounder)
    intro ω hω
    by_contra! hbad
    have ht (i j : Fin π.parts.card) :
        finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1)) (quietTable ω) i =
          finalAssignment (assignment (lowTable ω) (highTable ω) (m + 1)) (quietTable ω) j ↔
          i = j ∨ (Marked (lowTable ω) (m + 1) i ∧ Marked (lowTable ω) (m + 1) j) :=
      not_not.mp (fun hwrong => hbad ⟨i, j, hwrong⟩)
    rcases excursionParentPartition_of_marked_relation π _ _ ht with he | ⟨s, hs, he⟩
    · exact hσ (hω.symm.trans he)
    · exact ha ⟨s, hs, he.symm.trans hω⟩

end ChoiceLaw

end Rhone.Coalescent
