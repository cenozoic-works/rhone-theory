/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumSemigroup
public import Rhone.MarkovChain.SamplingLaws.PoissonKernelPairLaw

/-! # Two-time laws of the finite-activity continuum SLFV paths -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open scoped ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

theorem forwardCadlagLaw_map_eval_pair {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) {r : ℝ≥0} (hr : 0 < r) (t d : ℝ≥0) :
    (forwardCadlagLaw μ ν p hp hp01 loc r).map (fun path ↦ (path.eval t, path.eval (t + d))) =
      ((forwardTraceSemigroup μ ν p r t (emptyForwardTrace X)) ⊗ₘ
        forwardTraceSemigroup μ ν p r d).map
        (Prod.map (readForwardTrace p loc) (readForwardTrace p loc)) := by
  let P := forwardTraceProcess μ ν p hp hp01
  let F := readForwardTrace p loc
  let obs : ForwardTimedTrace X → ForwardTraceState X × ForwardTraceState X :=
    fun q ↦ (q.1 (Rhone.Probability.exponentialArrivalCount t q.2),
      q.1 (Rhone.Probability.exponentialArrivalCount ((t : ℝ) + d) q.2))
  have hF := measurable_readForwardTrace p hp loc
  have hev : Measurable (fun q : (ℕ → ForwardTraceState X) × ℕ ↦ q.1 q.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  have hobs : Measurable obs := by
    apply Measurable.prodMk
    all_goals exact hev.comp (measurable_fst.prodMk
      ((Rhone.Probability.measurable_exponentialArrivalCount _).comp measurable_snd))
  have ht := HalfLineCadlag.measurable_eval (E := L → ℝ) t
  have hu := HalfLineCadlag.measurable_eval (E := L → ℝ) (t + d)
  rw [forwardCadlagLaw, Measure.map_map (ht.prodMk hu) (measurable_forwardCadlagPath p hp loc)]
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hgood : ∀ᵐ q ∂forwardTimedTraceLaw μ ν p hp hp01 r, pairClockGood q.2 := by
    unfold forwardTimedTraceLaw
    exact Measure.quasiMeasurePreserving_snd.ae (exponentialClock_ae_pairClockGood hr)
  calc
    _ = (forwardTimedTraceLaw μ ν p hp hp01 r).map (Prod.map F F ∘ obs) := by
      apply Measure.map_congr
      filter_upwards [hgood] with q h
      simp [forwardCadlagPath, HalfLineCadlag.eval, h, obs, F, forwardTraceAtArrivalTime]
    _ = _ := by
      rw [← Measure.map_map (hF.prodMap hF) hobs]
      have h := P.map_exponential_time_pair (emptyForwardTrace X) hr t d
      change (forwardTimedTraceLaw μ ν p hp hp01 r).map obs =
        (forwardTraceSemigroup μ ν p r t (emptyForwardTrace X)) ⊗ₘ
          forwardTraceSemigroup μ ν p r d at h
      rw [h]

variable [TopologicalSpace (AncestorState (Fin 2) X)]

theorem pairCadlagLaw_map_eval_pair (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) (t d : ℝ≥0) :
    (pairCadlagLaw μ ν s r).map (fun path ↦ (path.eval t, path.eval (t + d))) =
      (ancestryAt μ ν s r t) ⊗ₘ (poissonizedKernel (ancestorStep μ ν) (r * d)) := by
  have ht := HalfLineCadlag.measurable_eval (E := AncestorState (Fin 2) X) t
  have hu := HalfLineCadlag.measurable_eval (E := AncestorState (Fin 2) X) (t + d)
  rw [pairCadlagLaw, Measure.map_map (ht.prodMk hu) measurable_pairCadlagPath,
    ancestryAt_eq_poissonizedKernel]
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hgood : ∀ᵐ q ∂pairTimedPathLaw μ ν s (r : ℝ), pairClockGood q.2 := by
    change ∀ᵐ q ∂(((pairAncestorProcess μ ν).pathLaw s).prod (Rhone.Probability.exponentialClock r)), _
    exact Measure.quasiMeasurePreserving_snd.ae (exponentialClock_ae_pairClockGood hr)
  calc
    _ = (pairTimedPathLaw μ ν s (r : ℝ)).map
        (fun q ↦ (pairAtArrivalTime t q, pairAtArrivalTime (t + d) q)) := by
      apply Measure.map_congr
      filter_upwards [hgood] with q h
      simp [pairCadlagPath, HalfLineCadlag.eval, h]
    _ = _ := (pairAncestorProcess μ ν).map_exponential_time_pair s hr t d

end Rhone.Probability.SpatialLambda
