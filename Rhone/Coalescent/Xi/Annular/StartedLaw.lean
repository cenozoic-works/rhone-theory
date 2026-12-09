/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.StartedFDD

/-! # The law of the started annular coupling -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Coalescent Rhone.Coalescent.PartitionRateFamily Rhone.MarkovChain
open scoped NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem processLaw_from_eq_of_prefix_fdd (F : PartitionRateFamily) (R : EInf)
    (μ : Measure (ℝ≥0 → EInf))
    (hμ : ∀ n, (F.chains n).HasFDD (transitionPrefix n R) μ
      (fun t p => transitionPrefix n (p t))) :
    μ = processLaw_from F R := by
  have hjoint : IsProjectiveLimit (μ.map lambdaProcessObservation)
      (observationFamily_from F R) := by
    intro I
    let T := lambdaObservationTimes I
    let n := lambdaObservationSize I
    let f (p : ℝ≥0 → EInf) (t : T) := transitionPrefix n (p t.val)
    have hf : Measurable f := Measurable.of_eval fun t =>
      (measurable_transitionPrefix n).comp (measurable_pi_apply t.val)
    have hmap : μ.map f = (F.chains n).fddFinset (transitionPrefix n R) T := by
      have he := (hμ n).map_restrict T
      have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : ℝ≥0) => transitionPrefix n (p t)) :=
        Measurable.of_eval fun t => (measurable_transitionPrefix n).comp (measurable_pi_apply t)
      rw [Measure.map_map (Finset.measurable_restrict T) hm] at he
      exact he
    have h := congrArg (fun ν => ν.map (lambdaObservationMap I)) hmap
    rw [Measure.map_map (Measurable.of_discrete (f := lambdaObservationMap I)) hf] at h
    have he : lambdaObservationMap I ∘ f = I.restrict ∘ lambdaProcessObservation := by
      funext p i
      change restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) i.property))
        (transitionPrefix n (p i.val.1)) = _
      exact restrictAlong_transitionPrefix (Finset.le_sup (f := Prod.snd) i.property) (p i.val.1)
    rw [he, ← Measure.map_map (Finset.measurable_restrict I) measurable_lambdaProcessObservation]
      at h
    exact h
  have hm : μ.map lambdaProcessObservation = observationLaw_from F R :=
    hjoint.unique (observationLaw_projective_from F R)
  have he := congrArg (fun ν => ν.map (fun y t => infiniteLambdaProcess t y)) hm
  rw [Measure.map_map (Measurable.of_eval measurable_infiniteLambdaProcess)
    measurable_lambdaProcessObservation] at he
  have hi : (fun y t => infiniteLambdaProcess t y) ∘ lambdaProcessObservation = id :=
    funext infiniteLambdaProcess_observe
  rw [hi, Measure.map_id] at he
  exact he

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalPathLawFrom (Ξ : Measure RankedMass) (R : EInf) :
    Measure (ℝ≥0 → EInf) :=
  (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map (xiAnnularGraphicalPathFrom R)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPathLawFrom_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (R : EInf) : xiAnnularGraphicalPathLawFrom Ξ R = processLaw_from (xiPartitionFamily Ξ) R := by
  let μ := xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)
  let P := xiAnnularGraphicalPathFrom R
  have hP : Measurable P := measurable_xiAnnularGraphicalPathFrom_fixed R
  apply processLaw_from_eq_of_prefix_fdd
  intro n
  let X (t : ℝ≥0) (p : ℝ≥0 → EInf) := transitionPrefix n (p t)
  have hX (t : ℝ≥0) : Measurable (X t) :=
    (measurable_transitionPrefix n).comp (measurable_pi_apply t)
  refine ⟨hX, fun k t ht => ?_⟩
  let g (p : ℝ≥0 → EInf) (i : Fin k) := X (t i) p
  have hg : Measurable g := Measurable.of_eval fun i => hX (t i)
  change (μ.map P).map g = _
  rw [Measure.map_map hg hP]
  exact (xiAnnularGraphicalPathFrom_hasFDD Ξ R n).map_fdd k t ht

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiAnnularGraphicalPathLawFrom (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Measurable (xiAnnularGraphicalPathLawFrom Ξ) := by
  have he : xiAnnularGraphicalPathLawFrom Ξ = processLaw_from (xiPartitionFamily Ξ) :=
    funext (xiAnnularGraphicalPathLawFrom_eq Ξ)
  rw [he]
  exact measurable_processLaw_from (xiPartitionFamily Ξ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPathFrom_map_xiInfinitePartitionPathFamily
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] [∀ n, MetricSpace (XiPrefixState n)] (R : EInf) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
      (xiInfinitePartitionPathFamily Ξ ∘ xiAnnularGraphicalPathFrom R) =
      (processLaw_from (xiPartitionFamily Ξ) R).map (xiInfinitePartitionPathFamily Ξ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  have hf := measurable_xiAnnularGraphicalPathFrom_fixed R
  change (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
    (xiInfinitePartitionPathFamily Ξ ∘ xiAnnularGraphicalPathFrom R) = _
  rw [← Measure.map_map (measurable_xiInfinitePartitionPathFamily Ξ) hf]
  exact congrArg (Measure.map (xiInfinitePartitionPathFamily Ξ))
    (xiAnnularGraphicalPathLawFrom_eq Ξ R)

end Rhone.Coalescent.ExchangeablePartition
