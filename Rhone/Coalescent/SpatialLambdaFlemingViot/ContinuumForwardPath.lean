/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumHistory
public import Rhone.Probability.ExponentialArrivalCount
public import Rhone.MarkovChain.Process
public import Rhone.Coalescent.FiniteIntervalGenealogy.MaterialArrays
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCadlag

/-! # Forward SLFV trajectories on realized update histories -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open Rhone.MarkovChain (HalfLineCadlag)
open Rhone.Coalescent.IntervalProcess (measurable_sigma_of_fibers)
open scoped NNReal ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

abbrev ForwardTraceState (X : Type*) := Σ n : ℕ, Trace X n

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_traceState_mk (n : ℕ) :
    Measurable (Sigma.mk n : Trace X n → ForwardTraceState X) := by
  rw [measurable_iff_le_map]
  exact iInf_le _ n

noncomputable def forwardTraceStep (p : X → ℝ) :
    Kernel (ForwardTraceState X) (ForwardTraceState X) where
  toFun h := ((traceStep μ ν p h.1).map (Sigma.mk (h.1 + 1))) h.2
  measurable' := by
    apply measurable_sigma_of_fibers
    intro n
    exact Kernel.measurable ((traceStep μ ν p n).map (Sigma.mk (n + 1)))

theorem forwardTraceStep_isMarkov (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    IsMarkovKernel (forwardTraceStep μ ν p) := by
  constructor
  rintro ⟨n, h⟩
  let _ := traceStep_isMarkov μ ν p hp hp01 n
  let _ := Kernel.IsMarkovKernel.map (κ := traceStep μ ν p n)
    (measurable_traceState_mk (X := X) (n + 1))
  change IsProbabilityMeasure (((traceStep μ ν p n).map (Sigma.mk (n + 1))) h)
  infer_instance

noncomputable def forwardTraceProcess (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    Rhone.MarkovChain.DiscreteProcess (ForwardTraceState X) where
  step := forwardTraceStep μ ν p
  isMarkov := forwardTraceStep_isMarkov μ ν p hp hp01

def emptyForwardTrace (X : Type*) [PseudoMetricSpace X] : ForwardTraceState X :=
  ⟨0, fun i ↦ Fin.elim0 i⟩

theorem forwardTraceProcess_map_eval (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) :
    (((forwardTraceProcess μ ν p hp hp01).pathLaw (emptyForwardTrace X)).map (fun ω ↦ ω n)) =
      (forwardHistory μ ν p n).map (Sigma.mk n) := by
  induction n with
  | zero =>
    rw [Rhone.MarkovChain.DiscreteProcess.map_eval_zero, forwardHistory,
      Measure.map_dirac' (measurable_traceState_mk 0)]
    rfl
  | succ n ih =>
    rw [Rhone.MarkovChain.DiscreteProcess.map_eval_succ, ih, forwardHistory]
    have hm := measurable_traceState_mk (X := X) n
    have hms := measurable_traceState_mk (X := X) (n + 1)
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.map_apply hms hA,
      Measure.bind_apply (hms hA) (Kernel.aemeasurable _)]
    have hmass : Measurable (fun h : ForwardTraceState X ↦ forwardTraceStep μ ν p h A) :=
      Kernel.measurable_coe _ hA
    rw [show (forwardTraceProcess μ ν p hp hp01).step = forwardTraceStep μ ν p from rfl,
      lintegral_map hmass hm]
    apply lintegral_congr
    intro h
    change ((traceStep μ ν p n).map (Sigma.mk (n + 1))) h A = _
    rw [Kernel.map_apply _ hms, Measure.map_apply hms hA]

noncomputable def readForwardTrace {L : Type*} (p : X → ℝ) (loc : L → X)
    (h : ForwardTraceState X) : L → ℝ :=
  fun i ↦ traceProfile p h.1 h.2 (loc i)

theorem measurable_readForwardTrace {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (loc : L → X) : Measurable (readForwardTrace p loc) := by
  apply measurable_sigma_of_fibers
  intro n
  apply Measurable.of_eval
  intro i
  exact (measurable_traceProfile p hp n).comp (measurable_id.prodMk measurable_const)

abbrev ForwardTimedTrace (X : Type*) := (ℕ → ForwardTraceState X) × (ℕ → ℝ)

noncomputable def forwardTimedTraceLaw (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (rate : ℝ≥0) : Measure (ForwardTimedTrace X) :=
  ((forwardTraceProcess μ ν p hp hp01).pathLaw (emptyForwardTrace X)).prod (exponentialClock rate)

theorem isProbabilityMeasure_forwardTimedTraceLaw (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) {rate : ℝ≥0} (hrate : 0 < rate) :
    IsProbabilityMeasure (forwardTimedTraceLaw μ ν p hp hp01 rate) := by
  let _ : IsProbabilityMeasure (expMeasure (rate : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hrate)
  unfold forwardTimedTraceLaw
  infer_instance

noncomputable def forwardTraceAtArrivalTime {L : Type*} (p : X → ℝ) (loc : L → X)
    (t : ℝ≥0) (q : ForwardTimedTrace X) : L → ℝ :=
  readForwardTrace p loc (q.1 (exponentialArrivalCount (t : ℝ) q.2))

theorem measurable_forwardTraceAtArrivalTime {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (loc : L → X) (t : ℝ≥0) : Measurable (forwardTraceAtArrivalTime p loc t) := by
  have heval : Measurable (fun q : (ℕ → ForwardTraceState X) × ℕ ↦ q.1 q.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  exact (measurable_readForwardTrace p hp loc).comp (heval.comp
    (measurable_fst.prodMk ((measurable_exponentialArrivalCount _).comp measurable_snd)))

theorem forwardTimedTraceLaw_map_arrivalTime {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) {rate : ℝ≥0} (hrate : 0 < rate)
    (t : ℝ≥0) :
    (forwardTimedTraceLaw μ ν p hp hp01 rate).map (forwardTraceAtArrivalTime p loc t) =
      forwardObservation μ ν p loc rate t := by
  let _ : IsProbabilityMeasure (expMeasure (rate : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hrate)
  let law := (forwardTraceProcess μ ν p hp hp01).pathLaw (emptyForwardTrace X)
  let eval : (ℕ → ForwardTraceState X) × ℕ → (L → ℝ) :=
    fun q ↦ readForwardTrace p loc (q.1 q.2)
  have hread := measurable_readForwardTrace p hp loc
  have heval : Measurable eval := hread.comp
    (measurable_from_prod_countable_left measurable_pi_apply)
  have hcount := measurable_exponentialArrivalCount (t : ℝ)
  change (law.prod (exponentialClock rate)).map
    (eval ∘ Prod.map id (exponentialArrivalCount (t : ℝ))) = _
  rw [← Measure.map_map heval (measurable_id.prodMap hcount),
    ← Measure.map_prod_map _ _ measurable_id hcount, Measure.map_id,
    map_exponentialArrivalCount hrate, forwardObservation]
  ext A hA
  rw [Measure.map_apply heval hA, Measure.prod_apply_symm (heval hA),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro n
  have hn : Measurable (fun ω : ℕ → ForwardTraceState X ↦ ω n) := measurable_pi_apply n
  have hsection :
      law ((fun ω ↦ (ω, n)) ⁻¹' eval ⁻¹' A) =
        ((law.map (fun ω ↦ ω n)).map (readForwardTrace p loc)) A := by
    rw [Measure.map_map hread hn, Measure.map_apply (hread.comp hn) hA]
    rfl
  rw [hsection, forwardTraceProcess_map_eval,
    Measure.map_map hread (measurable_traceState_mk n)]
  rfl

noncomputable def forwardCadlagPath {L : Type*} (p : X → ℝ) (loc : L → X)
    (q : ForwardTimedTrace X) : HalfLineCadlag (L → ℝ) := by
  classical
  exact if h : pairClockGood q.2 then
    ⟨fun t ↦ forwardTraceAtArrivalTime p loc t q,
      clockedEventPath_isCadlag (fun n ↦ readForwardTrace p loc (q.1 n)) q.2 h⟩
  else ⟨fun _ ↦ readForwardTrace p loc (q.1 0), IsCadlag.const⟩

theorem measurable_forwardCadlagPath {L : Type*} (p : X → ℝ) (hp : Measurable p) (loc : L → X) :
    Measurable (forwardCadlagPath p loc) := by
  classical
  apply HalfLineCadlag.measurable_iff_eval.mpr
  intro t
  have hm := measurableSet_pairClockGood.preimage
    (measurable_snd : Measurable (Prod.snd : ForwardTimedTrace X → (ℕ → ℝ)))
  have he : (fun q : ForwardTimedTrace X ↦ (forwardCadlagPath p loc q).eval t) =
      fun q ↦ if pairClockGood q.2 then forwardTraceAtArrivalTime p loc t q
        else readForwardTrace p loc (q.1 0) := by
    funext q
    by_cases h : pairClockGood q.2 <;> simp [forwardCadlagPath, HalfLineCadlag.eval, h]
  rw [he]
  exact Measurable.ite hm (measurable_forwardTraceAtArrivalTime p hp loc t)
    ((measurable_readForwardTrace p hp loc).comp ((measurable_pi_apply 0).comp measurable_fst))

noncomputable def forwardCadlagLaw {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) (rate : ℝ≥0) :
    Measure (HalfLineCadlag (L → ℝ)) :=
  (forwardTimedTraceLaw μ ν p hp hp01 rate).map (forwardCadlagPath p loc)

theorem isProbabilityMeasure_forwardCadlagLaw {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) {rate : ℝ≥0} (hrate : 0 < rate) :
    IsProbabilityMeasure (forwardCadlagLaw μ ν p hp hp01 loc rate) := by
  let _ := isProbabilityMeasure_forwardTimedTraceLaw μ ν p hp hp01 hrate
  exact (Measure.isProbabilityMeasure_map_iff (measurable_forwardCadlagPath p hp loc).aemeasurable).mpr
    inferInstance

theorem forwardCadlagLaw_map_eval {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) {rate : ℝ≥0} (hrate : 0 < rate)
    (t : ℝ≥0) :
    (forwardCadlagLaw μ ν p hp hp01 loc rate).map (HalfLineCadlag.eval t) =
      forwardObservation μ ν p loc rate t := by
  rw [forwardCadlagLaw, Measure.map_map (HalfLineCadlag.measurable_eval t)
    (measurable_forwardCadlagPath p hp loc), ← forwardTimedTraceLaw_map_arrivalTime μ ν p hp hp01 loc hrate t]
  apply Measure.map_congr
  let _ : IsProbabilityMeasure (expMeasure (rate : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hrate)
  have hgood : ∀ᵐ q ∂forwardTimedTraceLaw μ ν p hp hp01 rate, pairClockGood q.2 := by
    unfold forwardTimedTraceLaw
    exact Measure.quasiMeasurePreserving_snd.ae (exponentialClock_ae_pairClockGood hrate)
  filter_upwards [hgood] with q h
  simp [forwardCadlagPath, HalfLineCadlag.eval, h]

end Rhone.Probability.SpatialLambda
