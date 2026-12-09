/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.PureKingman
public import Rhone.Coalescent.Xi.Annular.Skorokhod

/-! # The annular graphical Xi law for every finite source measure -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.MarkovChain Topology
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPrefix_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ))
      (fun t u => xiAnnularGraphicalPrefix u n t) := by
  by_cases h : Ξ {p | 0 < paintboxCollisionMass p} = 0
  · exact xiAnnularGraphicalPrefix_hasFDD_of_noPainting Ξ n h
  · exact xiAnnularGraphicalPrefix_hasFDD_of_painting Ξ n h

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_map_eq_xiProcessLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map xiAnnularGraphicalPath =
      xiProcessLaw Ξ := by
  let P := xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)
  change P.map xiAnnularGraphicalPath = xiProcessLaw Ξ
  apply (xiProcessLaw_existsUnique Ξ).unique
  · refine ⟨(Measure.isProbabilityMeasure_map_iff
      measurable_xiAnnularGraphicalPath.aemeasurable).mpr inferInstance, ?_⟩
    intro n
    let f (t : ℝ≥0) (p : ℝ≥0 → EInf) := finitePartitionOfSetoid (restrictInf n (p t))
    have hf (t) : Measurable (f t) :=
      (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf n).comp (measurable_pi_apply t))
    refine ⟨hf, fun k t ht => ?_⟩
    have hF : Measurable (fun p i => f (t i) p) := Measurable.of_eval fun i => hf (t i)
    change (P.map xiAnnularGraphicalPath).map (fun p i => f (t i) p) = _
    rw [Measure.map_map hF measurable_xiAnnularGraphicalPath]
    have he : (fun p i => f (t i) p) ∘ xiAnnularGraphicalPath =ᵐ[P]
        fun u i => xiAnnularGraphicalPrefix u n (t i) := by
      filter_upwards [xiAnnularGraphicalInputLaw_ae_restrict Ξ (xiKingmanRate Ξ)] with u hu
      funext i
      exact (congrArg finitePartitionOfSetoid ((hu n (t i)).2 (t i) le_rfl)).trans
        (finitePartitionOfSetoid_finpartitionSetoid _)
    rw [Measure.map_congr he]
    exact (xiAnnularGraphicalPrefix_hasFDD Ξ n).map_fdd k t ht
  · exact ⟨inferInstance, fun n => xiProcessLaw_hasFDD_sampling Ξ ⟨Fin.val, Fin.val_injective⟩⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_map_eq_xiInfinitePartitionPathLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] [∀ n, MetricSpace (XiPrefixState n)] :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
      (xiInfinitePartitionPathFamily Ξ ∘ xiAnnularGraphicalPath) =
      xiInfinitePartitionPathLaw Ξ := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  change (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
    (xiInfinitePartitionPathFamily Ξ ∘ xiAnnularGraphicalPath) = _
  rw [← Measure.map_map (measurable_xiInfinitePartitionPathFamily Ξ)
    measurable_xiAnnularGraphicalPath, xiAnnularGraphicalPath_map_eq_xiProcessLaw Ξ]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_ae_eq_regularized
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ), ∀ t,
      xiProcess Ξ t (xiAnnularGraphicalPath u) = xiAnnularGraphicalPath u t :=
  xiAnnularGraphicalPath_ae_eq_regularized_of_map_eq Ξ
    (xiAnnularGraphicalPath_map_eq_xiProcessLaw Ξ)

end Rhone.Coalescent.ExchangeablePartition
