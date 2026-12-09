/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.HeavyFibreGeometry
public import Rhone.MarkovChain.JumpProcesses.RateFamilyIncidence
public import Rhone.MarkovChain.JumpProcesses.PairedPathTV
public import Rhone.Probability.ProbabilityTotalVariationMixture

/-! # The four-block bound for the collision-weighted Lambda path comparison -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.Coalescent Rhone.MarkovChain Rhone.Probability
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem xiCollisionBiasedLambda_pairedResidualRate_le (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (π : Parts) :
    RateChain.pairedResidualRate (xiPartitionChain Ξ)
      (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)) π ≤
        6 * ((π.parts.card).choose 4 : ℝ) * xiTwoPairRate Ξ := by
  classical
  let A := xiPartitionChain (α := α) Ξ
  let Λ := xiCollisionBiasedLambda Ξ
  let B := lambdaPartitionChain α Λ
  let F (σ : Parts) := if π ≤ σ then heavyFibreSets (xiOccupancyMap π σ) else ∅
  have hFdef (σ : Parts) : F σ = if π ≤ σ then heavyFibreSets (xiOccupancyMap π σ) else ∅ := rfl
  have hF : F π = ∅ := by simp [F, xiHeavyFibreSets_self]
  have hA (σ : Parts) (hne : σ ≠ π) (h : F σ = ∅) : A.Q π σ = 0 := by
    by_cases hle : π ≤ σ
    · have hEq : σ = π :=
        eq_of_xiHeavyFibreSets_eq hle le_rfl
          ((show heavyFibreSets (xiOccupancyMap π σ) = ∅ by simpa [F, hle] using h).trans
            (xiHeavyFibreSets_self π).symm)
      exact (hne hEq).elim
    · exact xiPartitionChain_Q_zero_of_not_le Ξ π σ hle
  have hB (σ : Parts) (hne : σ ≠ π) (h : (F σ).card ≠ 1) : B.Q π σ = 0 := by
    change lambdaPartitionQ Λ π σ = 0
    rw [lambdaPartitionQ, ite_eq_right hne, sub_zero]
    apply sum_eq_zero
    intro s hs
    apply ite_eq_right
    intro he
    apply h
    rw [← he, hFdef, ite_eq_left (le_mergeBlocks π s)]
    exact xiHeavyFibreSets_card_mergeBlocks π hs
  have hUnique (σ τ : Parts) (hσ : (F σ).card = 1) (hEq : F σ = F τ) : σ = τ := by
    have hτ : (F τ).card = 1 := hEq ▸ hσ
    have hσle : π ≤ σ := by by_contra h; simp [F, h] at hσ
    have hτle : π ≤ τ := by by_contra h; simp [F, h] at hτ
    apply eq_of_xiHeavyFibreSets_eq hσle hτle
    simpa only [F, ite_eq_left hσle, ite_eq_left hτle] using hEq
  have hB0 (σ : Parts) (hle : ¬ π ≤ σ) : B.Q π σ = 0 := by
    have hEq : (xiPartitionChain (α := α) (lambdaRankedMeasure Λ)).Q = B.Q :=
      xiPartitionChain_lambdaRankedMeasure_Q Λ
    rw [← hEq]
    exact xiPartitionChain_Q_zero_of_not_le (lambdaRankedMeasure Λ) π σ hle
  have hInc (s : Finset π.parts) :
      (∑ σ with s ∈ F σ, A.Q π σ) = ∑ σ with s ∈ F σ, B.Q π σ := by
    by_cases hs : 2 ≤ s.card
    · have hInc := xiFamilyIncidenceRate_eq_collisionBiasedLambda Ξ π s hs
      unfold xiFamilyIncidenceRate at hInc
      rw [sum_filter, sum_filter] at hInc ⊢
      apply Eq.trans _ (hInc.trans _)
      · apply sum_congr rfl
        intro σ _
        by_cases hle : π ≤ σ
        · simp [F, hle, A]
        · have hZero := xiPartitionChain_Q_zero_of_not_le Ξ π σ hle
          simp [F, hle, hZero]
      · apply sum_congr rfl
        intro σ _
        by_cases hle : π ≤ σ
        · simp [F, hle, B, Λ]
        · have hZero : (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).Q π σ = 0 :=
            hB0 σ hle
          simp [F, hle, hZero]
    · have hEmpty (σ : Parts) : s ∉ F σ := by
        by_cases hle : π ≤ σ
        · rw [hFdef, ite_eq_left hle]
          rintro h
          obtain ⟨c, hc, he⟩ := mem_heavyFibreSets.1 h
          exact hs (he ▸ hc)
        · simp [F, hle]
      simp [hEmpty]
  calc
    _ ≤ ∑ σ, if 2 ≤ (F σ).card then ((F σ).card : ℝ) * A.Q π σ else 0 :=
      RateChain.pairedResidualRate_le_of_family_incidence A B π F hF hA hB hUnique hInc
    _ = ∑ σ, (xiSimultaneousOccupancy π σ : ℝ) * A.Q π σ := by
      apply sum_congr rfl
      intro σ _
      by_cases hle : π ≤ σ
      · by_cases hσ : σ = π
        · subst σ
          simp [F, xiSimultaneousOccupancy, xiHeavyFibreSets_self]
        · rw [hFdef, ite_eq_left hle, card_heavyFibreSets]
          by_cases h : 2 ≤ Fintype.card (HeavyFamily (xiOccupancyMap π σ))
          · simp [xiSimultaneousOccupancy, hσ, h]
          · simp [xiSimultaneousOccupancy, hσ, h]
      · have hZero : A.Q π σ = 0 := xiPartitionChain_Q_zero_of_not_le Ξ π σ hle
        simp [F, hle, hZero]
    _ ≤ _ := xiSimultaneousOccupancyRate_le Ξ π

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiCollisionBiasedLambda_path_eventTV_le_choose_four [MetricSpace Parts]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)]
    [MeasurableSpace (D T (Parts × Parts))] [BorelSpace (D T (Parts × Parts))]
    (π : Parts) :
    eventTV ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T Parts))
      ((lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).pathProbabilityMeasure π hT :
        Measure (D T Parts)) ≤
          ENNReal.ofReal (1 - Real.exp (-(6 * ((Fintype.card α).choose 4 : ℝ) *
            xiTwoPairRate Ξ) * T)) := by
  have hq := xiTwoPairRate_nonneg Ξ
  apply RateChain.path_eventTV_le_of_pairedResidualRate _ _ π hT
    (by positivity)
  intro σ
  apply (xiCollisionBiasedLambda_pairedResidualRate_le Ξ σ).trans
  gcongr
  exact σ.card_parts_le_card.trans_eq card_univ

theorem xiCollisionBiasedLambda_path_eventTV_le_choose_four_initial [MetricSpace Parts]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)]
    [MeasurableSpace (D T (Parts × Parts))] [BorelSpace (D T (Parts × Parts))]
    (w : PMF Parts) :
    eventTV
      (∑ π, w π • ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T Parts)))
      (∑ π, w π •
        ((lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).pathProbabilityMeasure π hT :
          Measure (D T Parts))) ≤
        ENNReal.ofReal (1 - Real.exp (-(6 * ((Fintype.card α).choose 4 : ℝ) *
          xiTwoPairRate Ξ) * T)) := by
  have hq := xiTwoPairRate_nonneg Ξ
  have hδ : 0 ≤ 6 * ((Fintype.card α).choose 4 : ℝ) * xiTwoPairRate Ξ := by positivity
  have hε : 0 ≤ 1 - Real.exp (-(6 * ((Fintype.card α).choose 4 : ℝ) *
      xiTwoPairRate Ξ) * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hT.le))
  exact eventTV_finiteMixture_le w _ _ hε
    (fun π => xiCollisionBiasedLambda_path_eventTV_le_choose_four Ξ hT π)

end Rhone.Coalescent.ExchangeablePartition
