/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.TripleWeightedRates
public import Rhone.MarkovChain.JumpProcesses.PairedResidualRates

/-! # Pair-rate matched Kingman comparison for finite Lambda generators -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory MarkovChain

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem pairedResidual_mergeBlocks_injOn_mergeSets (π : Parts) :
    Set.InjOn (mergeBlocks π) (↑(mergeSets π) : Set (Finset (Finset α))) := by
  have h (s : Finset (Finset α)) (hs : s ∈ mergeSets π) :
      π.parts \ (mergeBlocks π s).parts = s := by
    obtain ⟨hsub, hcard⟩ := mem_mergeSets.1 hs
    have hx := sup_notMem_parts_of_two_le hsub hcard
    rw [parts_mergeBlocks hsub (card_pos.1 (by omega))]
    ext c
    simp only [mem_sdiff, mem_insert, not_or, not_and, not_not]
    exact ⟨fun h => h.2.2 h.1,
      fun hc => ⟨hsub hc, fun h => hx (h ▸ hsub hc), fun _ => hc⟩⟩
  intro s hs t ht he
  rw [← h s hs, ← h t ht, he]

theorem mergeBlocks_ne_self_of_mem_mergeSets {π : Parts} {s : Finset (Finset α)}
    (hs : s ∈ mergeSets π) : mergeBlocks π s ≠ π := by
  intro he
  have hc := card_parts_mergeBlocks_add (mem_mergeSets.1 hs).1 (mem_mergeSets.1 hs).2
  rw [he] at hc
  have := (mem_mergeSets.1 hs).2
  omega

theorem lambdaPartitionQ_mergeBlocks_of_mem_mergeSets (Λ : Measure ℝ) {π : Parts}
    {s : Finset (Finset α)} (hs : s ∈ mergeSets π) :
    lambdaPartitionQ Λ π (mergeBlocks π s) = lambdaRate Λ π.parts.card s.card := by
  rw [lambdaPartitionQ, ite_eq_right (mergeBlocks_ne_self_of_mem_mergeSets hs), sub_zero]
  rw [sum_eq_single_of_mem s hs]
  · rw [ite_eq_left rfl]
  · intro t ht hne
    rw [ite_eq_right fun he => hne (pairedResidual_mergeBlocks_injOn_mergeSets π ht hs he)]

theorem lambdaRate_nonbinary_pair_deficit (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (b : ℕ) :
    (b.choose 2 : ℝ) * (Λ.real (Set.Icc 0 1) - lambdaRate Λ b 2) =
      ∑ k ∈ Icc 3 b, (b.choose k : ℝ) * (k.choose 2 : ℝ) * lambdaRate Λ b k := by
  by_cases hb : 2 ≤ b
  · have h := lambdaRate_weighted_merge_sum Λ hΛ (by decide : 2 ≤ 2) hb
    have h2 : lambdaRate Λ 2 2 = Λ.real (Set.Icc 0 1) := by simp [lambdaRate]
    rw [h2, ← insert_Icc_succ_left_eq_Icc hb, sum_insert (by simp)] at h
    have hc : (2 : ℕ).choose 2 = 1 := by decide
    rw [hc, Nat.cast_one, mul_one] at h
    change _ + (∑ k ∈ Icc 3 b, (b.choose k : ℝ) * (k.choose 2 : ℝ) *
      lambdaRate Λ b k) = _ at h
    linarith
  · have hb' : b < 2 := by omega
    simp [Nat.choose_eq_zero_of_lt hb', Icc_eq_empty_of_lt (by omega : b < 3)]

theorem lambdaRate_pair_le_mass (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) {b : ℕ} (hb : 2 ≤ b) :
    lambdaRate Λ b 2 ≤ Λ.real (Set.Icc 0 1) := by
  have h := lambdaRate_nonbinary_pair_deficit Λ hΛ b
  have hc : 0 < (b.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have hp : 0 ≤ (b.choose 2 : ℝ) * (Λ.real (Set.Icc 0 1) - lambdaRate Λ b 2) := by
    rw [h]
    exact sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (lambdaRate_nonneg _ _)
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hp hc)

theorem lambdaPartition_pairedResidualRate_le_of_binaryRow (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (K : RateChain Parts) (π : Parts)
    (hK : ∀ σ : Parts, σ ≠ π →
      K.Q π σ = if σ ∈ merges π then Λ.real (Set.Icc 0 1) else 0) :
    RateChain.pairedResidualRate (lambdaPartitionChain α Λ) K π ≤
      3 * (π.parts.card.choose 3 : ℝ) * lambdaRate Λ 3 3 := by
  let A := lambdaPartitionChain α Λ
  let b := π.parts.card
  let m := Λ.real (Set.Icc 0 1)
  have hBin (σ : Parts) (hσ : σ ∈ merges π) : A.Q π σ = lambdaRate Λ b 2 := by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hσ
    obtain ⟨hsub, hc⟩ := mem_powersetCard.1 hs
    change lambdaPartitionQ Λ π _ = _
    rw [lambdaPartitionQ_mergeBlocks_of_mem_mergeSets Λ (mem_mergeSets.2 ⟨hsub, hc.ge⟩), hc]
  have hPairBound (σ : Parts) (hσ : σ ∈ merges π) : lambdaRate Λ b 2 ≤ m := by
    apply lambdaRate_pair_le_mass Λ hΛ
    obtain ⟨s, hs, _⟩ := mem_image.1 hσ
    obtain ⟨hsub, hc⟩ := mem_powersetCard.1 hs
    simpa [b, hc] using card_le_card hsub
  have hLeft (σ : Parts) : RateChain.leftResidualRate A K π σ ≤
      ∑ s ∈ mergeSets π,
        if 3 ≤ s.card ∧ mergeBlocks π s = σ then lambdaRate Λ b s.card else 0 := by
    have hSum : 0 ≤ ∑ s ∈ mergeSets π,
        if 3 ≤ s.card ∧ mergeBlocks π s = σ then lambdaRate Λ b s.card else 0 := by
      apply sum_nonneg
      intro s _
      split_ifs
      · exact lambdaRate_nonneg _ _
      · rfl
    by_cases hne : σ = π
    · simpa [RateChain.leftResidualRate, hne] using hSum
    rw [RateChain.leftResidualRate, ite_eq_right hne, hK σ hne]
    by_cases hσ : σ ∈ merges π
    · rw [ite_eq_left hσ, hBin σ hσ, min_eq_left (hPairBound σ hσ), sub_self]
      exact hSum
    · rw [ite_eq_right hσ, min_eq_right (A.off_diag_nonneg π σ (Ne.symm hne)), sub_zero]
      change lambdaPartitionQ Λ π σ ≤ _
      rw [lambdaPartitionQ, ite_eq_right hne, sub_zero]
      apply sum_le_sum
      intro s hs
      by_cases he : mergeBlocks π s = σ
      · have h3 : 3 ≤ s.card := by
          have h2 := (mem_mergeSets.1 hs).2
          by_contra! h
          exact hσ (mem_image.2 ⟨s, mem_powersetCard.2 ⟨(mem_mergeSets.1 hs).1, by omega⟩, he⟩)
        simp [he, h3, b]
      · simp [he]
  have hRight (σ : Parts) : RateChain.leftResidualRate K A π σ =
      if σ ∈ merges π then m - lambdaRate Λ b 2 else 0 := by
    by_cases hne : σ = π
    · subst σ
      simp [RateChain.leftResidualRate, self_notMem_merges]
    rw [RateChain.leftResidualRate, ite_eq_right hne, hK σ hne]
    by_cases hσ : σ ∈ merges π
    · rw [ite_eq_left hσ, ite_eq_left hσ, hBin σ hσ, min_eq_right (hPairBound σ hσ)]
    · rw [ite_eq_right hσ, ite_eq_right hσ,
        min_eq_left (A.off_diag_nonneg π σ (Ne.symm hne)), sub_self]
  have hBound := lambdaRate_pair_weighted_nonbinary_le Λ hΛ b
  change RateChain.pairedResidualRate A K π ≤ _
  unfold RateChain.pairedResidualRate
  apply max_le
  · refine (sum_le_sum fun σ _ => hLeft σ).trans ?_
    rw [sum_comm]
    have hSum : (∑ s ∈ mergeSets π, ∑ σ,
        if 3 ≤ s.card ∧ mergeBlocks π s = σ then lambdaRate Λ b s.card else 0) =
        ∑ k ∈ Icc 3 b, (b.choose k : ℝ) * lambdaRate Λ b k := by
      have hp : ∀ s : Finset (Finset α), (∑ σ : Parts,
          if 3 ≤ s.card ∧ mergeBlocks π s = σ then lambdaRate Λ b s.card else 0) =
          if 3 ≤ s.card then lambdaRate Λ b s.card else 0 := by
        intro s
        by_cases hs : 3 ≤ s.card <;> simp [hs]
      simp_rw [hp]
      rw [sum_mergeSets_card π (fun k => if 3 ≤ k then lambdaRate Λ b k else 0)]
      simp_rw [mul_ite, mul_zero]
      rw [← sum_filter, show (Icc 2 b).filter (fun k => 3 ≤ k) = Icc 3 b by
        ext k
        simp only [mem_filter, mem_Icc]
        omega]
    rw [hSum]
    refine (sum_le_sum fun k hk => ?_).trans hBound
    have h : 1 ≤ k.choose 2 := Nat.choose_pos (by have := (mem_Icc.1 hk).1; omega)
    calc
      _ = (b.choose k : ℝ) * 1 * lambdaRate Λ b k := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _))
        (lambdaRate_nonneg _ _)
  · simp_rw [hRight]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_merges]
    exact (lambdaRate_nonbinary_pair_deficit Λ hΛ b).le.trans hBound

end Rhone.Coalescent
