/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumForwardPath
public import Rhone.MarkovChain.SamplingLaws.PoissonKernel

/-! # Transition semigroup on realized forward SLFV histories -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open scoped ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def forwardTraceSemigroup (p : X → ℝ) (r t : ℝ≥0) :
    Kernel (ForwardTraceState X) (ForwardTraceState X) :=
  poissonizedKernel (forwardTraceStep μ ν p) (r * t)

theorem forwardTraceSemigroup_isMarkov (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (r t : ℝ≥0) :
    IsMarkovKernel (forwardTraceSemigroup μ ν p r t) := by
  let _ := forwardTraceStep_isMarkov μ ν p hp hp01
  unfold forwardTraceSemigroup
  infer_instance

omit [BorelSpace X] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
@[simp] theorem forwardTraceSemigroup_zero (p : X → ℝ) (r : ℝ≥0) :
    forwardTraceSemigroup μ ν p r 0 = Kernel.id := by
  simp [forwardTraceSemigroup]

theorem forwardTraceSemigroup_add (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (r s t : ℝ≥0) :
    forwardTraceSemigroup μ ν p r (s + t) =
      forwardTraceSemigroup μ ν p r t ∘ₖ forwardTraceSemigroup μ ν p r s := by
  let _ := forwardTraceStep_isMarkov μ ν p hp hp01
  simp only [forwardTraceSemigroup, mul_add]
  exact poissonizedKernel_add (forwardTraceStep μ ν p) (r * s) (r * t)

theorem forwardTraceSemigroup_empty_map_read {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) (r t : ℝ≥0) :
    (forwardTraceSemigroup μ ν p r t (emptyForwardTrace X)).map (readForwardTrace p loc) =
      forwardObservation μ ν p loc r t := by
  have hread := measurable_readForwardTrace p hp loc
  have hpower (n : ℕ) :
      ((forwardTraceStep μ ν p) ^ n) (emptyForwardTrace X) =
        (forwardHistory μ ν p n).map (Sigma.mk n) := by
    have he := (forwardTraceProcess μ ν p hp hp01).map_eval_eq_power (emptyForwardTrace X) n
    rw [forwardTraceProcess_map_eval μ ν p hp hp01] at he
    exact he.symm
  unfold forwardTraceSemigroup forwardObservation
  ext A hA
  rw [Measure.map_apply hread hA, poissonizedKernel_apply_set _ _ _ (hread hA),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro n
  have hmk : Measurable (Sigma.mk n : Trace X n → ForwardTraceState X) := by
    rw [measurable_iff_le_map]
    exact iInf_le _ n
  rw [hpower, Measure.map_apply hmk (hread hA)]
  exact (Measure.map_apply (hread.comp hmk) hA).symm

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [BorelSpace X] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
theorem ancestorAfter_eq_kernel_power (n : ℕ) :
    ancestorAfter (L := L) μ ν n = (ancestorStep μ ν) ^ n := by
  induction n with
  | zero =>
    rw [ancestorAfter, pow_zero]
    rfl
  | succ n ih =>
    rw [ancestorAfter, ih, pow_succ]
    rfl

omit [BorelSpace X] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
theorem ancestryAt_eq_poissonizedKernel (x : AncestorState L X) (r t : ℝ≥0) :
    ancestryAt μ ν x r t = poissonizedKernel (ancestorStep μ ν) (r * t) x := by
  simp only [ancestryAt, ancestorAfter_eq_kernel_power, poissonizedKernel_apply, kernelPowerAt]

theorem ancestryAt_add (x : AncestorState L X) (r s t : ℝ≥0) :
    ancestryAt μ ν x r (s + t) =
      (ancestryAt μ ν x r s).bind (poissonizedKernel (ancestorStep μ ν) (r * t)) := by
  rw [ancestryAt_eq_poissonizedKernel, ancestryAt_eq_poissonizedKernel, mul_add,
    poissonizedKernel_add, Kernel.comp_apply]

end Rhone.Probability.SpatialLambda
