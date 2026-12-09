/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.NearKingmanRate
public import Rhone.Coalescent.Xi.CanningsRealizationLimit

/-! # Comparing finite Xi generators to Kingman at the same pair rate -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Rhone.MarkovChain MeasureTheory Finset
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" n => Finpartition (univ : Finset (Fin n))

theorem xiPartitionChain_two_pair_eq_mass (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    (xiPartitionChain Ξ).Q (⊥ : Parts 2) ⊤ = Ξ.real Set.univ := by
  change (∫ p, xiPaintboxQ p (⊥ : Parts 2) ⊤ ∂Ξ) = _
  simp [xiPaintboxQ_two_pair]

private theorem top_two_ne_bot : (⊤ : Parts 2) ≠ ⊥ := by
  intro he
  have h := card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin 2)))
  rw [he, Finpartition.card_bot, card_singleton, card_univ, Fintype.card_fin] at h
  omega

private theorem kingmanQ_bot_top_two : (partitionChain (Fin 2)).Q ⊥ ⊤ = 1 := by
  let p := singleFamilyRankedMass (0 : unitInterval)
  have hp : paintboxCollisionMass p = 0 := by
    change paintboxCollisionMass (singleFamilyRankedMass (0 : unitInterval)) = 0
    rw [paintboxCollisionMass_singleFamilyRankedMass]
    simp
  simpa only [xiPaintboxQ, ite_eq_left hp] using xiPaintboxQ_two_pair p

private theorem eq_of_binary_fiber (π σ τ : Finpartition (univ : Finset α))
    (f : Fin 2 → α) (hf : restrictAlong f π = ⊥)
    (hσ : restrictAlong f σ = ⊤) (hτ : restrictAlong f τ = ⊤)
    (hσb : σ ∈ merges π) (hτb : τ ∈ merges π) : σ = τ := by
  classical
  let F := univ.filter fun ρ => restrictAlong f ρ = ⊤
  have hn (ρ) (hρ : ρ ∈ F) : ρ ≠ π := by
    intro he
    have hp := (mem_filter.mp hρ).2
    rw [he, hf] at hp
    exact top_two_ne_bot hp.symm
  have hcount : (∑ ρ ∈ F, if ρ ∈ merges π then (1 : ℝ) else 0) = 1 := by
    have h := partitionChain_lumps_restrictAlong f π (⊤ : Parts 2)
    change (∑ ρ ∈ F, (partitionChain α).Q π ρ) =
      (partitionChain (Fin 2)).Q (restrictAlong f π) ⊤ at h
    rw [hf, kingmanQ_bot_top_two] at h
    refine (sum_congr rfl fun ρ hρ => ?_).trans h
    simp only [partitionChain_Q, partitionQ, ite_eq_right (hn ρ hρ), sub_zero]
  have hc : (F.filter fun ρ => ρ ∈ merges π).card = 1 := by
    rw [sum_boole] at hcount
    exact_mod_cast hcount
  obtain ⟨ρ, hρ⟩ := card_eq_one.mp hc
  have hσ' : σ ∈ (F.filter fun ρ => ρ ∈ merges π) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, hσb⟩
  have hτ' : τ ∈ (F.filter fun ρ => ρ ∈ merges π) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hτ⟩, hτb⟩
  rw [hρ, mem_singleton] at hσ' hτ'
  exact hσ'.trans hτ'.symm

theorem xiBinaryRate_deficit_le_nonbinaryRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (univ : Finset α)) (hb : σ ∈ merges π) :
    0 ≤ Ξ.real Set.univ - (xiPartitionChain Ξ).Q π σ ∧
      Ξ.real Set.univ - (xiPartitionChain Ξ).Q π σ ≤ xiNonbinaryRate Ξ π := by
  classical
  have hne : σ ≠ π := by
    intro he
    have h := card_parts_of_mem_merges hb
    rw [he] at h
    omega
  obtain ⟨f, hf, hσ⟩ := exists_xiPairWitness (le_of_mem_merges hb) hne
  let F := univ.filter fun ρ => restrictAlong f ρ = ⊤
  let q := (xiPartitionChain Ξ).Q π
  have hm : σ ∈ F := mem_filter.mpr ⟨mem_univ _, hσ⟩
  have hv : (∑ ρ ∈ F, q ρ) = Ξ.real Set.univ := by
    have h := xiPartitionChain_lumps_restrictAlong Ξ f π (⊤ : Parts 2)
    rw [hf, xiPartitionChain_two_pair_eq_mass] at h
    exact h
  have hd : Ξ.real Set.univ - q σ = ∑ ρ ∈ F.erase σ, q ρ := by
    have h := sum_erase_add F q hm
    linarith
  have hn (ρ) (hρ : ρ ∈ F) : ρ ≠ π := by
    intro he
    have h := (mem_filter.mp hρ).2
    rw [he, hf] at h
    exact top_two_ne_bot h.symm
  change 0 ≤ Ξ.real Set.univ - q σ ∧ _
  rw [hd]
  constructor
  · exact sum_nonneg fun ρ hρ =>
      (xiPartitionChain Ξ).off_diag_nonneg π ρ (hn ρ (mem_of_mem_erase hρ)).symm
  · unfold xiNonbinaryRate
    apply sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ
      have hF := mem_of_mem_erase hρ
      refine mem_filter.mpr ⟨mem_univ _, hn ρ hF, ?_⟩
      intro hρb
      exact (ne_of_mem_erase hρ) (eq_of_binary_fiber π σ ρ f hf hσ
        (mem_filter.mp hF).2 hb hρb).symm
    · intro ρ hρ _
      exact (xiPartitionChain Ξ).off_diag_nonneg π ρ (mem_filter.mp hρ).2.1.symm

theorem xiNearKingman_generator_offdiag (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (univ : Finset α)) (hne : σ ≠ π) :
    |(xiPartitionChain Ξ).Q π σ - Ξ.real Set.univ * (partitionChain α).Q π σ| ≤
      (Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
        (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ := by
  classical
  apply le_trans _ (xiNonbinaryRate_le_lowSampleRates Ξ π)
  by_cases hb : σ ∈ merges π
  · obtain ⟨h₀, h₁⟩ := xiBinaryRate_deficit_le_nonbinaryRate Ξ π σ hb
    simp only [partitionChain_Q, partitionQ, ite_eq_left hb, ite_eq_right hne, sub_zero, mul_one]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · simp only [partitionChain_Q, partitionQ, ite_eq_right hb, ite_eq_right hne, sub_zero, mul_zero]
    rw [abs_of_nonneg ((xiPartitionChain Ξ).off_diag_nonneg π σ hne.symm)]
    unfold xiNonbinaryRate
    exact single_le_sum (fun τ ht =>
      (xiPartitionChain Ξ).off_diag_nonneg π τ (mem_filter.mp ht).2.1.symm)
      (mem_filter.mpr ⟨mem_univ _, hne, hb⟩)

open Classical in
noncomputable def xiBinaryDeficitRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) : ℝ :=
  ∑ σ ∈ merges π, (Ξ.real Set.univ - (xiPartitionChain Ξ).Q π σ)

theorem xiBinaryDeficitRate_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) :
    0 ≤ xiBinaryDeficitRate Ξ π ∧
      xiBinaryDeficitRate Ξ π ≤ (merges π).card * xiNonbinaryRate Ξ π := by
  classical
  unfold xiBinaryDeficitRate
  constructor
  · exact sum_nonneg fun σ hσ => (xiBinaryRate_deficit_le_nonbinaryRate Ξ π σ hσ).1
  · calc
      _ ≤ ∑ _σ ∈ merges π, xiNonbinaryRate Ξ π :=
        sum_le_sum fun σ hσ => (xiBinaryRate_deficit_le_nonbinaryRate Ξ π σ hσ).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem xiNonbinaryRate_nonneg (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) : 0 ≤ xiNonbinaryRate Ξ π := by
  classical
  unfold xiNonbinaryRate
  exact sum_nonneg fun σ hσ =>
    (xiPartitionChain Ξ).off_diag_nonneg π σ (mem_filter.mp hσ).2.1.symm

theorem xiNearKingman_generator_diag_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) :
    (xiPartitionChain Ξ).Q π π - Ξ.real Set.univ * (partitionChain α).Q π π =
      xiBinaryDeficitRate Ξ π - xiNonbinaryRate Ξ π := by
  classical
  let K := partitionChain α
  let X := xiPartitionChain (α := α) Ξ
  let m := Ξ.real Set.univ
  have hb (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ merges π) : σ ≠ π := by
    intro he
    have h := card_parts_of_mem_merges hσ
    rw [he] at h
    omega
  have hK (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ univ.erase π) :
      K.Q π σ = if σ ∈ merges π then 1 else 0 := by
    simp only [K, partitionChain_Q, partitionQ, ite_eq_right (ne_of_mem_erase hσ), sub_zero]
  have hp : (univ.erase π).filter (fun σ => σ ∈ merges π) = merges π := by
    ext σ
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨And.right, fun h => ⟨hb σ h, h⟩⟩
  have hn : (univ.erase π).filter (fun σ => σ ∉ merges π) =
      univ.filter (fun σ => σ ≠ π ∧ σ ∉ merges π) := by
    ext σ
    simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
  have hs :
      (∑ σ ∈ univ.erase π, (m * K.Q π σ - X.Q π σ)) =
        xiBinaryDeficitRate Ξ π - xiNonbinaryRate Ξ π := by
    calc
      _ = (∑ σ ∈ univ.erase π, if σ ∈ merges π then m - X.Q π σ else 0) -
          ∑ σ ∈ univ.erase π, if σ ∉ merges π then X.Q π σ else 0 := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro σ hσ
        rw [hK σ hσ]
        by_cases h : σ ∈ merges π <;> simp [h]
      _ = _ := by
        simp only [← sum_filter, hp, hn, xiBinaryDeficitRate, xiNonbinaryRate, X, m]
  change X.Q π π - m * K.Q π π = _
  have hx := X.rate_eq_sum π
  have hk := K.rate_eq_sum π
  rw [RateChain.rate] at hx hk
  rw [sum_sub_distrib, ← mul_sum] at hs
  rw [← hx, ← hk, mul_neg] at hs
  linarith

theorem xiNearKingman_generator_diag (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) :
    |(xiPartitionChain Ξ).Q π π - Ξ.real Set.univ * (partitionChain α).Q π π| ≤
      (max 1 ((merges π).card : ℝ)) *
        ((Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
          (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ) := by
  classical
  let E := (Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
    (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ
  have hE : xiNonbinaryRate Ξ π ≤ E := xiNonbinaryRate_le_lowSampleRates Ξ π
  have hN := xiNonbinaryRate_nonneg Ξ π
  have hD := xiBinaryDeficitRate_le Ξ π
  have h1 : xiNonbinaryRate Ξ π ≤ max 1 ((merges π).card : ℝ) * E := by
    calc
      _ ≤ E := hE
      _ = 1 * E := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hN.trans hE)
  have h2 : xiBinaryDeficitRate Ξ π ≤ max 1 ((merges π).card : ℝ) * E := by
    calc
      _ ≤ (merges π).card * xiNonbinaryRate Ξ π := hD.2
      _ ≤ (merges π).card * E := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hN.trans hE)
  rw [xiNearKingman_generator_diag_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Rhone.Coalescent.ExchangeablePartition
