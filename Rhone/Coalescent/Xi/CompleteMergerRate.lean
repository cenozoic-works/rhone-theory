/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CollisionBiasedStability
public import Rhone.Coalescent.MohleSagitov.XiGenerator.BridgeBounded

/-! # Complete-merger rates of Xi and collision-weighted Lambda sources -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.Coalescent Rhone.Coalescent.MohleSagitov
open Rhone.Coalescent.MohleSagitov.XiExpansion

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem xiPartitionChain_completeMergerRate_eq_leaf (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hα : 2 ≤ Fintype.card α) (i : ℕ) :
    (xiPartitionChain Ξ).Q (⊥ : Parts) ⊤ =
      xiCentralLeaf Ξ (Finsupp.single i (Fintype.card α)) := by
  classical
  let π : Parts := ⊥
  let σ : Parts := ⊤
  have hne : π ≠ σ := by
    intro h
    have hc := card_le_card (Finpartition.parts_top_subset (univ : Finset α))
    change σ.parts.card ≤ ({univ} : Finset (Finset α)).card at hc
    rw [← h, card_singleton] at hc
    simp only [π, Finpartition.card_bot, card_univ] at hc
    omega
  have hle : π ≤ σ := bot_le
  let k := ancestralMergerProfile hle
  let g := ancestralBlockParentMap hle
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let j := g (blockOf π a)
  have hg (B : π.parts) : g B = j := by
    apply congrArg Fin.val
    apply congrArg σ.parts.equivFin
    apply Subtype.ext
    have hB : (refinementBlockMap hle B).val = univ :=
      mem_singleton.mp (Finpartition.parts_top_subset _ (refinementBlockMap hle B).property)
    have hb : (refinementBlockMap hle (blockOf π a)).val = univ :=
      mem_singleton.mp (Finpartition.parts_top_subset _
        (refinementBlockMap hle (blockOf π a)).property)
    exact hB.trans hb.symm
  have hsupport : k.support = {j} := by
    change (parentMapProfile g).support = {j}
    rw [support_parentMapProfile]
    ext m
    constructor
    · intro hm
      obtain ⟨B, _, he⟩ := mem_image.mp hm
      exact mem_singleton.mpr (he.symm.trans (hg B))
    · intro hm
      obtain rfl := mem_singleton.mp hm
      exact mem_image.mpr ⟨blockOf π a, mem_univ _, rfl⟩
  have hk : k = Finsupp.single j (Fintype.card α) := by
    obtain ⟨_, hsingle⟩ := Finsupp.support_eq_singleton.mp hsupport
    have hsz : profileSize k = Fintype.card α := by
      change profileSize (parentMapProfile g) = _
      rw [profileSize_parentMapProfile, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finpartition.card_bot, card_univ]
    conv_lhs at hsz => rw [hsingle, profileSize_single]
    rw [← hsz]
    exact hsingle
  have hs : (profileSingletons k).card = 0 := by
    have hh : profileSingletons k = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      have hz' := (mem_profileSingletons k z).1 hz
      by_cases hzj : z = j
      · subst z
        rw [hk, Finsupp.single_eq_same] at hz'
        omega
      · rw [hk, Finsupp.single_eq_of_ne hzj] at hz'
        omega
    rw [hh, card_empty]
  change (xiPartitionChain Ξ).Q π σ = _
  rw [xiPartitionChain_Q_eq_expansion Ξ hle hne]
  change xiExpansion Ξ (profileSingletons k).card k = _
  rw [hs, xiExpansion, expansionWith, hk]
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card α = d + 2 := ⟨Fintype.card α - 2, by omega⟩
  rw [hd, ← lambdaRate_collisionBiased_eq_xiCentralLeaf Ξ j d,
    lambdaRate_collisionBiased_eq_xiCentralLeaf Ξ i d]

theorem xiCollisionBiasedLambda_Q_completeMerger_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hα : 2 ≤ Fintype.card α) :
    (xiPartitionChain Ξ).Q (⊥ : Parts) ⊤ =
      (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).Q ⊥ ⊤ := by
  let Λ := xiCollisionBiasedLambda Ξ
  change _ = (lambdaPartitionChain α Λ).Q ⊥ ⊤
  rw [← xiPartitionChain_lambdaRankedMeasure_Q Λ,
    xiPartitionChain_completeMergerRate_eq_leaf Ξ hα 0,
    xiPartitionChain_completeMergerRate_eq_leaf (lambdaRankedMeasure Λ) hα 0]
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card α = d + 2 := ⟨Fintype.card α - 2, by omega⟩
  rw [hd, xiCentralLeaf_lambdaRankedMeasure_single_eq_lambdaRate]
  exact (lambdaRate_collisionBiased_eq_xiCentralLeaf Ξ 0 d).symm

end Rhone.Coalescent.ExchangeablePartition
