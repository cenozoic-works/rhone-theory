/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumEvent
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Forward finite-activity histories on continuous locations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

abbrev Trace (X : Type*) (n : ℕ) := Fin n → EventSpec X × Bool

noncomputable def traceProfile (p : X → ℝ) : (n : ℕ) → Trace X n → X → ℝ
  | 0, _, x => p x
  | n + 1, h, x =>
    update (traceProfile p n (h ∘ Fin.castSucc)) (h (Fin.last n)).1 (h (Fin.last n)).2 x

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem traceProfile_mem (p : X → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1)
    (n : ℕ) (h : Trace X n) (x : X) : traceProfile p n h x ∈ Set.Icc 0 1 := by
  induction n generalizing x with
  | zero => exact hp x
  | succ n ih =>
    exact update_mem _ (ih (h ∘ Fin.castSucc)) _ _ x

theorem measurable_traceProfile (p : X → ℝ) (hp : Measurable p) (n : ℕ) :
    Measurable fun q : Trace X n × X ↦ traceProfile p n q.1 q.2 := by
  induction n with
  | zero => exact hp.comp measurable_snd
  | succ n ih =>
    have hpref : Measurable fun q : Trace X (n + 1) × X ↦ (q.1 ∘ Fin.castSucc : Trace X n) := by
      apply Measurable.of_eval
      intro i
      simpa only [Function.comp_def] using
        (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ EventSpec X × Bool)
          (Fin.castSucc i)).comp
          (measurable_fst : Measurable (Prod.fst : Trace X (n + 1) × X → Trace X (n + 1)))
    have hprefix : Measurable fun q : Trace X (n + 1) × X ↦ (q.1 ∘ Fin.castSucc, q.2) :=
      hpref.prodMk measurable_snd
    have hlast : Measurable fun q : Trace X (n + 1) × X ↦ q.1 (Fin.last n) :=
      (measurable_pi_apply (Fin.last n)).comp measurable_fst
    have hHit : Measurable fun q : Trace X (n + 1) × X ↦ hit (q.1 (Fin.last n)).1 q.2 :=
      measurable_hit_comp hlast.fst measurable_snd
    have hType : Measurable fun q : Trace X (n + 1) × X ↦
        (if (q.1 (Fin.last n)).2 then 1 else 0 : ℝ) := by
      have hb : Measurable (fun b : Bool ↦ (if b then 1 else 0 : ℝ)) := Measurable.of_discrete
      simpa only [Function.comp_def] using hb.comp hlast.snd
    change Measurable fun q : Trace X (n + 1) × X ↦
      (1 - hit (q.1 (Fin.last n)).1 q.2) * traceProfile p n (q.1 ∘ Fin.castSucc) q.2 +
        hit (q.1 (Fin.last n)).1 q.2 * (if (q.1 (Fin.last n)).2 then 1 else 0)
    exact ((measurable_const.sub hHit).mul (ih.comp hprefix)).add (hHit.mul hType)

variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X))

noncomputable def proposal : Measure (EventSpec X × X) :=
  ν ⊗ₘ parentKernel μ

instance proposal_isProbability [IsProbabilityMeasure ν] : IsProbabilityMeasure (proposal μ ν) := by
  unfold proposal
  infer_instance

noncomputable def traceAlleleMass (p : X → ℝ) (n : ℕ)
    (q : Trace X n × (EventSpec X × X)) (b : Bool) : ℝ :=
  if b then traceProfile p n q.1 q.2.2 else 1 - traceProfile p n q.1 q.2.2

theorem measurable_traceAlleleMass (p : X → ℝ) (hp : Measurable p) (n : ℕ) :
    Measurable (Function.uncurry (traceAlleleMass p n)) := by
  apply measurable_from_prod_countable_left
  intro b
  have h : Measurable fun q : Trace X n × (EventSpec X × X) ↦ traceProfile p n q.1 q.2.2 :=
    (measurable_traceProfile p hp n).comp (measurable_fst.prodMk measurable_snd.snd)
  cases b
  · exact measurable_const.sub h
  · exact h

theorem traceAlleleKernel_isMarkov (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) :
    IsMarkovKernel (finiteOutcomeKernel (traceAlleleMass p n)) := by
  apply finiteOutcomeKernel_isMarkov _ (measurable_traceAlleleMass p hp n)
  · intro q b
    have h := traceProfile_mem p hp01 n q.1 q.2.2
    cases b
    · exact sub_nonneg.mpr h.2
    · exact h.1
  · intro q
    rw [Fintype.sum_bool]
    simp [traceAlleleMass]

noncomputable def traceStep (p : X → ℝ) (n : ℕ) : Kernel (Trace X n) (Trace X (n + 1)) :=
  (Kernel.id.prod ((Kernel.const (Trace X n) (proposal μ ν)).compProd
      (finiteOutcomeKernel (traceAlleleMass p n)))).map
    (fun q ↦ Fin.snoc q.1 (q.2.1.1, q.2.2))

theorem traceStep_isMarkov [IsProbabilityMeasure ν] (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) : IsMarkovKernel (traceStep μ ν p n) := by
  let _ := traceAlleleKernel_isMarkov p hp hp01 n
  unfold traceStep
  apply Kernel.IsMarkovKernel.map
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (measurable_snd.fst.fst.prodMk measurable_snd.snd :
      Measurable fun q : Trace X n × ((EventSpec X × X) × Bool) ↦ (q.2.1.1, q.2.2))
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (measurable_pi_apply (X := fun _ ↦ EventSpec X × Bool) j).comp
        (measurable_fst : Measurable (Prod.fst : Trace X n × ((EventSpec X × X) × Bool) → Trace X n))

noncomputable def forwardHistory (p : X → ℝ) : (n : ℕ) → Measure (Trace X n)
  | 0 => Measure.dirac (fun i ↦ Fin.elim0 i)
  | n + 1 => traceStep μ ν p n ∘ₘ forwardHistory p n

theorem forwardHistory_isProbability [IsProbabilityMeasure ν] (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) :
    IsProbabilityMeasure (forwardHistory μ ν p n) := by
  induction n with
  | zero =>
    rw [forwardHistory]
    infer_instance
  | succ n ih =>
    let _ := ih
    let _ := traceStep_isMarkov μ ν p hp hp01 n
    rw [forwardHistory]
    infer_instance

noncomputable def observeAtCount {L : Type*} (p : X → ℝ) (loc : L → X) :
    Kernel ℕ (L → ℝ) where
  toFun n := (forwardHistory μ ν p n).map (fun h i ↦ traceProfile p n h (loc i))
  measurable' := Measurable.of_discrete

theorem observeAtCount_isMarkov [IsProbabilityMeasure ν] {L : Type*}
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) :
    IsMarkovKernel (observeAtCount μ ν p loc) := by
  refine ⟨fun n ↦ ?_⟩
  let _ := forwardHistory_isProbability μ ν p hp hp01 n
  change IsProbabilityMeasure ((forwardHistory μ ν p n).map (fun h i ↦ traceProfile p n h (loc i)))
  have hm : Measurable fun h i ↦ traceProfile p n h (loc i) :=
    Measurable.of_eval fun i ↦
      (measurable_traceProfile p hp n).comp (measurable_id.prodMk measurable_const)
  exact Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.2 inferInstance

noncomputable def forwardObservation {L : Type*} (p : X → ℝ) (loc : L → X)
    (rate t : ℝ≥0) : Measure (L → ℝ) :=
  observeAtCount μ ν p loc ∘ₘ poissonMeasure (rate * t)

theorem forwardObservation_isProbability [IsProbabilityMeasure ν] {L : Type*}
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X)
    (rate t : ℝ≥0) : IsProbabilityMeasure (forwardObservation μ ν p loc rate t) := by
  let _ := observeAtCount_isMarkov μ ν p hp hp01 loc
  unfold forwardObservation
  infer_instance

omit [BorelSpace X] [IsOpenPosMeasure μ] in
theorem forwardObservation_eq_sum {L : Type*} (p : X → ℝ) (loc : L → X) (rate t : ℝ≥0) :
    forwardObservation μ ν p loc rate t = Measure.sum (fun n ↦
      poissonMeasure (rate * t) {n} • (forwardHistory μ ν p n).map
        (fun h i ↦ traceProfile p n h (loc i))) :=
  Measure.comp_eq_sum_of_countable

end Rhone.Probability.SpatialLambda
