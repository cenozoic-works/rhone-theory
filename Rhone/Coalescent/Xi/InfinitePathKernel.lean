/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyInitial
public import Rhone.Coalescent.Xi.InfinitePathStopping

/-! # The infinite Xi path kernel from arbitrary initial partitions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Finset
open Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]
variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiPathKernel : Kernel EInf GlobalPartitionPath where
  toFun R := (processLaw_from (xiPartitionFamily Ξ) R).map (xiGlobalPartitionPath Ξ)
  measurable' := (Measure.measurable_map _ (measurable_xiGlobalPartitionPath Ξ)).comp
    (measurable_processLaw_from (xiPartitionFamily Ξ))

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
instance isMarkovKernel_xiPathKernel : IsMarkovKernel (xiPathKernel Ξ) :=
  ⟨fun R => (Measure.isProbabilityMeasure_map_iff
    (measurable_xiGlobalPartitionPath Ξ).aemeasurable).mpr
      (processLaw_probability_from (xiPartitionFamily Ξ) R)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiPathKernel_finiteTimeSample (R : EInf) (T : Finset ℝ≥0) (n : ℕ) :
    ((xiPathKernel Ξ) R).map (fun (p : GlobalPartitionPath) (t : T) =>
        transitionPrefix n (p.val t)) =
      ((xiPartitionFamily Ξ).chains n).fddFinset (transitionPrefix n R) T := by
  let F := xiPartitionFamily Ξ
  let μ := processLaw_from F R
  let f (p : GlobalPartitionPath) (t : T) := transitionPrefix n (p.val t)
  have hf : Measurable f := measurable_pi_iff.2 fun t =>
    (measurable_transitionPrefix n).comp (measurable_globalPartitionPath_eval t)
  change (μ.map (xiGlobalPartitionPath Ξ)).map f = _
  rw [Measure.map_map hf (measurable_xiGlobalPartitionPath Ξ)]
  have he : f ∘ xiGlobalPartitionPath Ξ =ᵐ[μ]
      fun (p : ℝ≥0 → EInf) (t : T) => transitionPrefix n (p t) := by
    have hall : ∀ᵐ p ∂μ, ∀ t : T, regularizedProcess F t p = p t :=
      ae_all_iff.mpr fun t => regularizedProcess_ae_eq_from F R
        (xiPartitionFamily_coarsens Ξ) t
    filter_upwards [hall] with p hp
    funext t
    change transitionPrefix n ((xiGlobalPartitionPath Ξ p).val t) = _
    rw [xiGlobalPartitionPath_apply]
    exact congrArg (transitionPrefix n) (hp t)
  rw [Measure.map_congr he]
  exact processLaw_finiteTimeSample_from F R T n

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPathKernel_bot :
    (xiPathKernel Ξ) ⊥ = xiGlobalPartitionPathLaw Ξ := by
  let F := xiPartitionFamily Ξ
  change (processLaw_from F ⊥).map (xiGlobalPartitionPath Ξ) =
    (processLaw F).map (xiGlobalPartitionPath Ξ)
  congr 1
  apply processLaw_unique F
  intro T n
  have he : transitionPrefix n (⊥ : EInf) = ⊥ := by
    classical
    apply Rhone.Coalescent.eq_of_part_eq
    intro a
    ext b
    unfold transitionPrefix
    rw [Rhone.Coalescent.finitePartitionOfSetoid_mem_part, Rhone.Coalescent.part_bot,
      Finset.mem_singleton]
    exact Fin.val_injective.eq_iff.trans eq_comm
  simpa only [he] using processLaw_finiteTimeSample_from F ⊥ T n

end Rhone.Coalescent.ExchangeablePartition
