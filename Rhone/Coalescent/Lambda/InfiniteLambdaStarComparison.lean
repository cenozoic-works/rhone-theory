/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaProcess
public import Rhone.Coalescent.Lambda.StarFiniteDimLaw

/-! # The projective infinite Lambda law agrees with the exponential star clock -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain ExchangeablePartition
open scoped NNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem infiniteLambdaProcessLaw_dirac_one :
    infiniteLambdaProcessLaw (Λ := Measure.dirac 1) (measure_ne_top _ _) =
      starProcessLaw.map (fun (p : ℝ → EInf) (t : ℝ≥0) => p (t : ℝ)) := by
  classical
  symm
  apply infiniteLambdaProcessLaw_unique
  intro T n
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (p t.val))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t.val))
  have hmr : Measurable (fun (p : ℝ → EInf) (t : ℝ≥0) => p (t : ℝ)) :=
    measurable_pi_iff.2 fun t => measurable_pi_apply (t : ℝ)
  rw [Measure.map_map hm hmr]
  have h := (starProcessLaw_hasFDD n).map_restrict T
  have hmf : Measurable (fun (p : ℝ → EInf) (t : ℝ≥0) =>
      finitePartitionOfSetoid (restrictInf n (p (t : ℝ)))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply (t : ℝ)))
  change ((starProcessLaw.map (fun (p : ℝ → EInf) (t : ℝ≥0) =>
    finitePartitionOfSetoid (restrictInf n (p (t : ℝ))))).map T.restrict) = _ at h
  rw [Measure.map_map (Finset.measurable_restrict T) hmf] at h
  exact h

end Rhone.Coalescent
