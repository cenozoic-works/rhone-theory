/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshDyadic
public import Rhone.Coalescent.Xi.SharedClock.MeshFiniteLaw
public import Rhone.Coalescent.Xi.SharedClock.MeshRightConst

/-! # The shared independent graphical clocks have the Xi path law -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.MarkovChain Set Topology
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace
local instance (n : ℕ) : MeasurableSpace (xiSharedClockPrefix n) := ⊤

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (hκ : 0 < κ) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ univ ≠ ∞)
    {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0) :
    (xiPartitionChain (α := Fin n) (Ξ + κ • Measure.dirac p₀)).HasFDD ⊥
      (xiSharedGraphicalClockInputLaw Ξ κ) (fun t u => xiSharedGraphicalPrefix u n t) := by
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let Q := xiSharedTaggedDriver Ξ κ n
  let R := xiHybridRate Ξ κ n
  let _ : IsProbabilityMeasure P := xiSharedGraphicalClockInputLaw_probability Ξ κ h₀ hfin
  let _ : IsProbabilityMeasure Q := xiSharedTaggedDriver_probability Ξ κ n h₀ hfin
  have hQ := xiSharedTaggedDriver_hasFDD Ξ κ n h₀ hfin hzero
  refine ⟨fun s => measurable_xiSharedGraphicalPrefix n s, fun k t ht => ?_⟩
  rw [← hQ.map_fdd k t ht]
  let T := ((∑ i, t i) : ℝ≥0)
  have hT : 0 ≤ (T : ℝ) := T.property
  let s (i : Fin k) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨t i, (t i).property, NNReal.coe_le_coe.mpr
      (Finset.single_le_sum (f := t) (fun j _ => (zero_le : 0 ≤ t j)) (Finset.mem_univ i))⟩
  let z (v : Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 := ⟨v.val, v.property.1⟩
  let X (v : Icc (0 : ℝ) (T : ℝ)) (u : XiSharedClockInput) :=
    xiSharedGraphicalPrefix u n (z v)
  let Y (v : Icc (0 : ℝ) (T : ℝ)) (u : XiSharedTaggedInput n) :=
    xiGenerationPrefix n (fun j => xiRenderVisibleClock (u.2 j))
      (poissonClockRightContinuous u.1 (z v))
  have hX (v) : Measurable (X v) := measurable_xiSharedGraphicalPrefix n (z v)
  have hY (v) : Measurable (Y v) := hQ.measurable (z v)
  have hXr (v) : ∀ᵐ u ∂P, ∀ᶠ j in atTop,
      X (dyadicGridTime hT j (dyadicTimeIndex j v)) u = X v u := by
    apply Eventually.of_forall
    intro u
    obtain ⟨b, hb, hlocal⟩ := xiSharedGraphicalPrefix_const_right u n (z v)
    exact (xiDyadicClockGrid_eventually_Ico hT v hb).mono fun _ h => hlocal _ h
  have hYr (v) : ∀ᵐ u ∂Q, ∀ᶠ j in atTop,
      Y (dyadicGridTime hT j (dyadicTimeIndex j v)) u = Y v u := by
    apply Eventually.of_forall
    intro u
    obtain ⟨b, hb, hlocal⟩ := poissonClockRightContinuous_const_right u.1 (z v)
    exact (xiDyadicClockGrid_eventually_Ico hT v hb).mono fun _ h =>
      congrArg (xiGenerationPrefix n (fun l => xiRenderVisibleClock (u.2 l))) (hlocal _ h)
  let ε (j : ℕ) : ℝ := ((R : ℝ) ^ 2 * (T : ℝ)) * (1 / 2 : ℝ) ^ j
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((R : ℝ) ^ 2 * (T : ℝ))
  change P.map (fun u i => X (s i) u) = Q.map (fun u i => Y (s i) u)
  apply map_observations_eq_of_dyadic_mesh_bound P Q hT X Y hX hY hXr hYr ε hε _ s
  intro j A
  refine (xiSharedGraphical_mesh_compare Ξ κ hκ n h₀ hfin hzero
    (xiDyadicClockGrid hT j) (xiDyadicClockGrid_mono hT j) A).trans ?_
  dsimp only [ε]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (xiDyadicClockGrid_sq_sum_le hT j) (sq_nonneg _)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPath_map_eq_xiProcessLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (hκ : 0 < κ)
    (h₀ : xiEventIntensityMeasure Ξ univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ univ ≠ ∞)
    {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0) :
    (xiSharedGraphicalClockInputLaw Ξ κ).map xiSharedGraphicalPath =
      xiProcessLaw (Ξ + κ • Measure.dirac p₀) := by
  let Ξ' := Ξ + κ • Measure.dirac p₀
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let _ : IsProbabilityMeasure P := xiSharedGraphicalClockInputLaw_probability Ξ κ h₀ hfin
  have : IsFiniteMeasure Ξ' := by dsimp [Ξ']; infer_instance
  change P.map xiSharedGraphicalPath = xiProcessLaw Ξ'
  apply (xiProcessLaw_existsUnique Ξ').unique
  · refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_xiSharedGraphicalPath.aemeasurable).mpr
      inferInstance, ?_⟩
    intro n
    let f (t : ℝ≥0) (p : ℝ≥0 → EInf) := finitePartitionOfSetoid (restrictInf n (p t))
    have hf (t) : Measurable (f t) :=
      (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf n).comp (measurable_pi_apply t))
    refine ⟨hf, fun k t ht => ?_⟩
    have hF : Measurable (fun p i => f (t i) p) := Measurable.of_eval fun i => hf (t i)
    change (P.map xiSharedGraphicalPath).map (fun p i => f (t i) p) = _
    rw [Measure.map_map hF measurable_xiSharedGraphicalPath]
    have he : (fun p i => f (t i) p) ∘ xiSharedGraphicalPath =
        fun u i => xiSharedGraphicalPrefix u n (t i) := by
      funext u i
      exact (congrArg finitePartitionOfSetoid (restrictInf_xiSharedGraphicalPath u n (t i))).trans
        (finitePartitionOfSetoid_finpartitionSetoid _)
    rw [he]
    exact (xiSharedGraphicalPrefix_hasFDD Ξ κ hκ n h₀ hfin hzero).map_fdd k t ht
  · exact ⟨inferInstance, fun n => xiProcessLaw_hasFDD_sampling Ξ' ⟨Fin.val, Fin.val_injective⟩⟩

end Rhone.Coalescent.ExchangeablePartition
