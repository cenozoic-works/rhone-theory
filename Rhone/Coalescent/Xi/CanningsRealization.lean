/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsFiniteRealization
public import Rhone.Coalescent.Xi.RealizationStep
public import Rhone.Coalescent.MohleSagitov.XiGenerator.GeneratorExpansion
public import Rhone.Coalescent.MohleSagitov.FinSampleCriterion

/-! # Exact finite-sample realization of Xi rates by Cannings models -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.MarkovChain Rhone.Combinatorics
open Rhone.Coalescent.MohleSagitov.XiExpansion Rhone.Coalescent.CanningsFiniteRealization

noncomputable section

abbrev SamplePartition (N : ℕ) := Finpartition (univ : Finset (Fin N))

def parentLabel {N : ℕ} (π : SamplePartition N) : Fin N → Fin N :=
  fun i => Fin.castLE (by simpa using π.card_parts_le_card) (π.parts.equivFin (blockOf π i))

private theorem kerPartition_parentLabel {N : ℕ} (π : SamplePartition N) :
    kerPartition (parentLabel π) = π := by
  let h : π.parts.card ≤ N := by simpa using π.card_parts_le_card
  exact kerPartition_blockOf_of_injective (fun B => Fin.castLE h (π.parts.equivFin B))
    ((Fin.castLE_injective h).comp π.parts.equivFin.injective)

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
def xiCanningsModelAtClock (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ) (N : ℕ)
    (hd : 0 ≤ d) (hcap : d * (xiPartitionChain Ξ).rate (⊥ : SamplePartition N) ≤ 1) :
    CanningsModel N (SamplePartition N × Equiv.Perm (Fin N)) :=
  parentMapModel (xiStep Ξ d ⊥)
    (fun π => xiStep_nonneg Ξ hd ⊥ π hcap) (xiStep_row_sum Ξ d ⊥)
    parentLabel

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModelAtClock_fullRow (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ)
    (N : ℕ) (hd : 0 ≤ d) (hcap : d * (xiPartitionChain Ξ).rate (⊥ : SamplePartition N) ≤ 1)
    (q : SamplePartition N) :
    (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix (Fin N) ⊥ q = xiStep Ξ d ⊥ q := by
  classical
  have hq : (∑ a : SamplePartition N with a = q, xiStep Ξ d ⊥ a) =
      xiStep Ξ d ⊥ q := by
    rw [show (univ.filter fun a : SamplePartition N => a = q) = {q} by ext a; simp,
      Finset.sum_singleton]
  unfold xiCanningsModelAtClock
  rw [ancestralMatrix_parentMapModel]
  · simpa only [kerPartition_parentLabel] using hq
  · intro τ
    simp only [kerPartition_parentLabel]
    rw [xiStep_restrictAlong, restrictAlong_bot τ.injective, hq]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModelAtClock_sampleRow (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ)
    {n N : ℕ} (hd : 0 ≤ d) (hcap : d * (xiPartitionChain Ξ).rate (⊥ : SamplePartition N) ≤ 1)
    (hn : n ≤ N) (q : SamplePartition n) :
    (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix (Fin n) ⊥ q = xiStep Ξ d ⊥ q := by
  classical
  let f := Fin.castLEEmb hn
  have hl := (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix_lumps_restrictAlong
    (le_refl N) f ⊥ q
  have hr := xiStep_restrictAlong Ξ d f ⊥ q
  rw [restrictAlong_bot f.injective] at hl hr
  rw [← hl, ← hr]
  simp_rw [xiCanningsModelAtClock_fullRow]

private theorem xiStep_zero_of_not_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (d : ℝ) {n : ℕ} (π σ : SamplePartition n) (hπσ : ¬π ≤ σ) :
    xiStep Ξ d π σ = 0 := by
  have hne : π ≠ σ := fun he => hπσ (he ▸ le_refl π)
  simp [xiStep, hne, xiPartitionChain_Q_zero_of_not_le Ξ π σ hπσ]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModelAtClock_ancestralMatrix (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (d : ℝ) {n N : ℕ} (hd : 0 ≤ d)
    (hcap : d * (xiPartitionChain Ξ).rate (⊥ : SamplePartition N) ≤ 1)
    (hn : n ≤ N) (π σ : SamplePartition n) :
    (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix (Fin n) π σ = xiStep Ξ d π σ := by
  classical
  by_cases hπσ : π ≤ σ
  · let e := π.parts.equivFin.symm
    have hrep : Function.Injective (blockRep π) := by
      intro a b h
      simpa only [blockOf_blockRep] using congrArg (blockOf π) h
    let f : Fin π.parts.card ↪ Fin n := ⟨blockRep π ∘ e, hrep.comp e.injective⟩
    let q := restrictAlong f σ
    have hbot : restrictAlong f π = ⊥ := by
      change restrictAlong (blockRep π ∘ e) π = ⊥
      rw [restrictAlong_comp, restrictAlong_blockRep_bot, restrictAlong_bot e.injective]
    have huniq (y : SamplePartition n) (h : π ≤ y) (he : restrictAlong f y = q) : y = σ := by
      apply eq_of_restrict_blockRep h hπσ
      apply restrictAlong_equiv_injective e
      change restrictAlong (blockRep π ∘ e) y = restrictAlong (blockRep π ∘ e) σ at he
      simpa only [restrictAlong_comp] using he
    have hN : π.parts.card ≤ N :=
      CanningsModel.card_parts_le_of_card_le (N := N) (by simpa using hn) π
    have hl := (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix_lumps_restrictAlong hn f π q
    have hr := xiStep_restrictAlong Ξ d f π q
    rw [hbot] at hl hr
    have hs : σ ∈ univ.filter (fun y => restrictAlong f y = q) := by simp [q]
    rw [sum_eq_single_of_mem σ hs] at hl hr
    · rw [hl, hr, xiCanningsModelAtClock_sampleRow Ξ d hd hcap hN]
    · intro y hy hne
      exact xiStep_zero_of_not_le Ξ _ π y
        (fun h => hne (huniq y h (mem_filter.mp hy).2))
    · intro y hy hne
      exact (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix_eq_zero_of_not_refines
        (fun h => hne (huniq y h (mem_filter.mp hy).2))
  · rw [(xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix_eq_zero_of_not_refines hπσ,
      xiStep_zero_of_not_le Ξ _ π σ hπσ]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModelAtClock_ancestralMatrix_fintype
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ) {N : ℕ} (hd : 0 ≤ d)
    (hcap : d * (xiPartitionChain Ξ).rate (⊥ : SamplePartition N) ≤ 1)
    {α : Type*} [Fintype α] [DecidableEq α] (hN : Fintype.card α ≤ N)
    (π σ : Finpartition (univ : Finset α)) :
    (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix α π σ = xiStep Ξ d π σ := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hr := xiStep_restrictAlong Ξ d e π (restrictAlong e σ)
  rw [sum_eq_single_of_mem σ (by simp)] at hr
  · rw [← (xiCanningsModelAtClock Ξ d N hd hcap).ancestralMatrix_restrictAlong_equiv e π σ,
      xiCanningsModelAtClock_ancestralMatrix Ξ d hd hcap hN, ← hr]
  · intro τ hτ hτσ
    exact False.elim (hτσ (restrictAlong_equiv_injective e (mem_filter.mp hτ).2))

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
def xiCanningsModel (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ] (N : ℕ) :
    CanningsModel N (SamplePartition N × Equiv.Perm (Fin N)) :=
  xiCanningsModelAtClock Ξ (finiteXiClock N) N (finiteXiClock_pos N).le
    (finiteXiClock_mul_rate_le Ξ ⊥ (by simp))

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModel_fullRow (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ]
    (N : ℕ) (q : SamplePartition N) :
    (xiCanningsModel Ξ N).ancestralMatrix (Fin N) ⊥ q = xiStep Ξ (finiteXiClock N) ⊥ q :=
  xiCanningsModelAtClock_fullRow Ξ _ _ _ _ q

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModel_sampleRow (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ]
    {n N : ℕ} (hn : n ≤ N) (q : SamplePartition n) :
    (xiCanningsModel Ξ N).ancestralMatrix (Fin n) ⊥ q = xiStep Ξ (finiteXiClock N) ⊥ q :=
  xiCanningsModelAtClock_sampleRow Ξ _ _ _ hn q

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModel_ancestralMatrix (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ]
    {n N : ℕ} (hn : n ≤ N) (π σ : SamplePartition n) :
    (xiCanningsModel Ξ N).ancestralMatrix (Fin n) π σ = xiStep Ξ (finiteXiClock N) π σ :=
  xiCanningsModelAtClock_ancestralMatrix Ξ _ _ _ hn π σ

end

end Rhone.Coalescent.ExchangeablePartition
