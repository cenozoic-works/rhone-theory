/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.InitialBlockPullback
public import Rhone.Coalescent.Xi.Uniqueness
public import Rhone.MarkovChain.JumpProcesses.NoJumpLaw

/-! # Identifying an Xi source from compact paths at one horizon -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiPartitionChain_Q_eq_bot_restrict_representatives (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] {n : ℕ} {π σ : XiPrefixState n} (h : π ≤ σ) :
    (xiPartitionChain Ξ).Q π σ = (xiPartitionChain Ξ).Q ⊥
      (restrictAlong (xiInitialRankSection π) σ) := by
  classical
  let e := xiInitialRankSection π
  have hL := xiPartitionChain_lumps_restrictAlong Ξ e π (restrictAlong e σ)
  change (∑ y with restrictAlong e y = restrictAlong e σ,
      (xiPartitionChain Ξ).Q π y) = _ at hL
  rw [show restrictAlong e π = ⊥ from restrictAlong_xiInitialRankSection_self π] at hL
  rw [sum_eq_single σ] at hL
  · exact hL
  · intro y hy hyσ
    apply xiPartitionChain_Q_zero_of_not_le Ξ
    intro hπy
    have he := (mem_filter.1 hy).2
    exact hyσ ((xiInitialBlockPullback_restrict_representatives hπy).symm.trans
      ((congrArg (xiInitialBlockPullback π) he).trans
        (xiInitialBlockPullback_restrict_representatives h)))
  · intro hnot
    exact (hnot (mem_filter.2 ⟨mem_univ σ, rfl⟩)).elim

theorem xiPartitionChain_measure_injective_of_bot_rows (Ξ Ξ' : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ']
    (hQ : ∀ n (σ : XiPrefixState n), (xiPartitionChain Ξ).Q ⊥ σ =
      (xiPartitionChain Ξ').Q ⊥ σ) : Ξ = Ξ' := by
  apply xiPartitionChain_measure_injective_of_fin Ξ Ξ'
  intro n
  funext π σ
  by_cases h : π ≤ σ
  · rw [xiPartitionChain_Q_eq_bot_restrict_representatives Ξ h,
      xiPartitionChain_Q_eq_bot_restrict_representatives Ξ' h]
    exact hQ _ _
  · rw [xiPartitionChain_Q_zero_of_not_le Ξ π σ h, xiPartitionChain_Q_zero_of_not_le Ξ' π σ h]

theorem xiSource_eq_of_path_firstJump_probabilities (Ξ Ξ' : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ'] {T : ℝ} (hT : 0 < T)
    [∀ n, MetricSpace (XiPrefixState n)] [∀ n, MeasurableSpace (D T (XiPrefixState n))]
    [∀ n, BorelSpace (D T (XiPrefixState n))]
    (hStay : ∀ n,
      ((xiPartitionChain (α := Fin n) Ξ).pathProbabilityMeasure ⊥ hT).toMeasure.real
          (noDepartureEvent hT ⊥) =
        ((xiPartitionChain (α := Fin n) Ξ').pathProbabilityMeasure ⊥ hT).toMeasure.real
          (noDepartureEvent hT ⊥))
    (hFirst : ∀ n (σ : XiPrefixState n), σ ≠ ⊥ →
      ((xiPartitionChain Ξ).pathProbabilityMeasure ⊥ hT).toMeasure.real
          (firstDestinationEvent hT ⊥ σ) =
        ((xiPartitionChain Ξ').pathProbabilityMeasure ⊥ hT).toMeasure.real
          (firstDestinationEvent hT ⊥ σ)) :
    Ξ = Ξ' := by
  apply xiPartitionChain_measure_injective_of_bot_rows Ξ Ξ'
  intro n σ
  let A := xiPartitionChain (α := Fin n) Ξ
  let B := xiPartitionChain (α := Fin n) Ξ'
  have hs := hStay n
  rw [A.pathProbabilityMeasure_real_noDeparture,
    B.pathProbabilityMeasure_real_noDeparture] at hs
  have hr : A.rate ⊥ = B.rate ⊥ :=
    mul_right_cancel₀ hT.ne' (neg_injective (Real.exp_injective hs))
  by_cases hσ : σ = ⊥
  · subst σ
    exact neg_injective hr
  have he := hFirst n σ hσ
  rw [A.pathProbabilityMeasure_real_firstDestination ⊥ σ (Ne.symm hσ) hT,
    B.pathProbabilityMeasure_real_firstDestination ⊥ σ (Ne.symm hσ) hT, hr] at he
  have hI : 0 < ∫ u in (0 : ℝ)..T, Real.exp (-(B.rate ⊥ * u)) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(B.rate ⊥ * u)))).intervalIntegrable _ _)
      (fun _ => Real.exp_pos _) hT
  exact mul_right_cancel₀ hI.ne' he

theorem xiSource_eq_of_pathProbabilityMeasure_bot (Ξ Ξ' : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ'] {T : ℝ} (hT : 0 < T)
    [∀ n, MetricSpace (XiPrefixState n)] [∀ n, MeasurableSpace (D T (XiPrefixState n))]
    [∀ n, BorelSpace (D T (XiPrefixState n))]
    (h : ∀ n, (xiPartitionChain (α := Fin n) Ξ).pathProbabilityMeasure ⊥ hT =
      (xiPartitionChain (α := Fin n) Ξ').pathProbabilityMeasure ⊥ hT) :
    Ξ = Ξ' := by
  apply xiSource_eq_of_path_firstJump_probabilities Ξ Ξ' hT
  · intro n
    rw [h n]
  · intro n σ _
    rw [h n]

end Rhone.Coalescent.ExchangeablePartition
