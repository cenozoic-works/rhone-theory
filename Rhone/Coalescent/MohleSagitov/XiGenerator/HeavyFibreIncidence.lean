/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.HeavyFibreIncidence
public import Rhone.Coalescent.Xi.CompleteMergerRate
public import Rhone.Coalescent.Xi.OccupancyRateBound
public import Rhone.Coalescent.LambdaRestriction

/-! # Matching every merging-family occurrence rate under the Lambda projection -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.Coalescent Rhone.MarkovChain MohleSagitov.XiExpansion

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

noncomputable def xiFamilyIncidenceRate (R : RateChain Parts) (π : Parts)
    (s : Finset π.parts) : ℝ :=
  ∑ σ with s ∈ heavyFibreSets (xiOccupancyMap π σ), R.Q π σ

private theorem top_part_eq_univ {X : Type} [Fintype X] [DecidableEq X] (a : X) :
    (⊤ : Finpartition (univ : Finset X)).part a = univ :=
  mem_singleton.1 (Finpartition.parts_top_subset _
    ((⊤ : Finpartition (univ : Finset X)).part_mem.2 (mem_univ a)))

private theorem restrictAlong_blockRep_subset_top_iff (π σ : Parts) (s : Finset π.parts)
    {a : π.parts} (ha : a ∈ s) :
    restrictAlong (blockRep π ∘ (Subtype.val : s → π.parts)) σ =
      (⊤ : Finpartition (univ : Finset s)) ↔
      ∀ b ∈ s, xiOccupancyMap π σ b = xiOccupancyMap π σ a := by
  let f := blockRep π ∘ (Subtype.val : s → π.parts)
  constructor
  · intro he b hb
    have hr : (restrictAlong f σ).part ⟨b, hb⟩ = (restrictAlong f σ).part ⟨a, ha⟩ := by
      rw [he, top_part_eq_univ, top_part_eq_univ]
    exact (restrictAlong_part_eq_iff f σ ⟨b, hb⟩ ⟨a, ha⟩).1 hr
  · intro he
    apply partition_eq_of_rel
    intro b c
    rw [top_part_eq_univ, top_part_eq_univ, restrictAlong_part_eq_iff]
    exact iff_of_true ((he b.val b.property).trans (he c.val c.property).symm) rfl

theorem sum_xiFamilyIncidenceRate_eq (R : RateChain Parts) (π : Parts)
    (s : Finset π.parts) (hs : 2 ≤ s.card) :
    (∑ t with s ⊆ t, xiFamilyIncidenceRate R π t) =
      ∑ σ with restrictAlong (blockRep π ∘ (Subtype.val : s → π.parts)) σ = ⊤, R.Q π σ := by
  classical
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < s.card)
  simp only [xiFamilyIncidenceRate, sum_filter]
  have hs' (t : Finset π.parts) :
      (if s ⊆ t then ∑ σ, if t ∈ heavyFibreSets (xiOccupancyMap π σ) then R.Q π σ else 0
        else 0) =
      ∑ σ, if s ⊆ t then (if t ∈ heavyFibreSets (xiOccupancyMap π σ) then R.Q π σ else 0)
        else 0 := by
    by_cases h : s ⊆ t <;> simp [h]
  simp_rw [hs']
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← sum_filter, sum_superset_heavyFibreSets _ s hs ha]
  exact if_congr (restrictAlong_blockRep_subset_top_iff π σ s ha).symm rfl rfl

theorem xiFamilyIncidenceRate_eq_collisionBiasedLambda (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (π : Parts) (s : Finset π.parts) (hs : 2 ≤ s.card) :
    xiFamilyIncidenceRate (xiPartitionChain Ξ) π s =
      xiFamilyIncidenceRate (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)) π s := by
  classical
  apply eq_of_superset_sums_eq _ _ _ s hs
  intro t ht
  rw [sum_xiFamilyIncidenceRate_eq _ π t ht, sum_xiFamilyIncidenceRate_eq _ π t ht]
  let f : t → α := blockRep π ∘ Subtype.val
  have hbot : restrictAlong f π = ⊥ := by
    rw [show f = blockRep π ∘ Subtype.val from rfl, restrictAlong_comp, restrictAlong_blockRep_bot]
    exact restrictAlong_bot Subtype.val_injective
  have h₁ := xiPartitionChain_lumps_restrictAlong Ξ f π
    (⊤ : Finpartition (univ : Finset t))
  have h₂ := lambdaPartitionChain_lumps_restrictAlong
    (Λ := xiCollisionBiasedLambda Ξ) (measure_ne_top _ _) f π
      (⊤ : Finpartition (univ : Finset t))
  rw [hbot] at h₁ h₂
  exact h₁.trans ((xiCollisionBiasedLambda_Q_completeMerger_eq Ξ
    (by simpa only [Fintype.card_coe] using ht)).trans h₂.symm)

end Rhone.Coalescent.ExchangeablePartition
