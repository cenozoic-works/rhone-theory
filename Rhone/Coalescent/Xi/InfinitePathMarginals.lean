/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePathKernel

/-! # Endpoint marginals of the Xi path kernel -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]
variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiPathKernel_eval (R : EInf) (t : ℝ≥0) :
    ((xiPathKernel Ξ) R).map (fun p => p.val t) =
      transitionKernel (xiPartitionFamily Ξ) t R := by
  let F := xiPartitionFamily Ξ
  let μ := (xiPathKernel Ξ) R
  change (μ.map (fun p => p.val t)) = transitionLaw F t R
  apply transitionLaw_unique
  intro n
  rw [Measure.map_map (measurable_transitionPrefix n) (measurable_globalPartitionPath_eval t)]
  have hm (s : ℝ≥0) : Measurable (fun p : GlobalPartitionPath =>
      transitionPrefix n (p.val s)) :=
    (measurable_transitionPrefix n).comp (measurable_globalPartitionPath_eval s)
  have hF := Rhone.Coalescent.finiteChain_hasFDD_of_fddFinset (F.chains n) (transitionPrefix n R)
    μ (fun s p => transitionPrefix n (p.val s)) hm
    (fun T => map_xiPathKernel_finiteTimeSample Ξ R T n)
  apply Measure.ext_of_singleton
  intro y
  let z : Fin 1 → XiPrefixState n := fun _ => y
  have hmass := congrArg (fun m : Measure (Fin 1 → XiPrefixState n) => m {z})
    (hF.map_fdd 1 (fun _ => t) (fun _ _ _ => le_rfl))
  rw [Measure.map_apply (measurable_pi_iff.2 fun _ => hm t) (measurableSet_singleton _),
    RateChain.fdd_apply_singleton, RateChain.fddMass_one] at hmass
  have hpre : (fun p : GlobalPartitionPath => fun _ : Fin 1 => transitionPrefix n (p.val t)) ⁻¹'
      {z} = (fun p => transitionPrefix n (p.val t)) ⁻¹' {y} := by
    ext p
    change (fun _ : Fin 1 => transitionPrefix n (p.val t)) = z ↔ transitionPrefix n (p.val t) = y
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [hpre] at hmass
  change (μ.map (fun p => transitionPrefix n (p.val t))) {y} = _
  rw [Measure.map_apply (hm t) (measurableSet_singleton _), hmass, FinChain.kernel_apply_singleton]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiPathKernel_eval_zero (R : EInf) :
    ((xiPathKernel Ξ) R).map (fun p => p.val 0) = Measure.dirac R := by
  rw [map_xiPathKernel_eval Ξ R 0, transitionKernel_zero, Kernel.id_apply]

end Rhone.Coalescent.ExchangeablePartition
