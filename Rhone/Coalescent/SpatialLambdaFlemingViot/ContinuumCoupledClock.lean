/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCoupledMeasurable
public import Rhone.Probability.ExponentialArrivalCount
public import Rhone.Probability.FinitePoissonCounts
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.List.OfFn

/-! # Error bounds along finite actual spatial event clocks -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.Probability Finset
open scoped ENNReal NNReal BigOperators

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def eventRetentionFlag (E : Set (EventSpec X)) (e : EventSpec X) :
    EventSpec X × Bool := by
  classical
  exact (e, decide (e ∈ E))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_eventRetentionFlag (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    Measurable (eventRetentionFlag E) := by
  classical
  apply measurable_id.prodMk
  have h : Measurable (fun e : EventSpec X ↦ if e ∈ E then true else false) :=
    Measurable.ite hE measurable_const measurable_const
  simpa [eventRetentionFlag, decide_eq_true_eq] using h

noncomputable def omittedEventMass (E : Set (EventSpec X)) (e : EventSpec X) : ℝ :=
  Eᶜ.indicator (fun e ↦ ∫ x, hit e x ∂μ) e

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem omittedEventMass_nonneg (E : Set (EventSpec X)) (e : EventSpec X) :
    0 ≤ omittedEventMass μ E e := by
  by_cases he : e ∈ Eᶜ
  · simp only [omittedEventMass, Set.indicator_of_mem he]
    exact integral_nonneg fun x ↦ (hit_mem e x).1
  · simp [omittedEventMass, he]

omit [IsOpenPosMeasure μ] in
private theorem integrable_omittedEventMass (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    Integrable (omittedEventMass μ E) ν := by
  have hM : Measurable (fun e : EventSpec X ↦ ∫ x, hit e x ∂μ) :=
    (measurable_hit (X := X)).stronglyMeasurable.integral_prod_right'.measurable
  have hB (e : EventSpec X) : ∫ x, hit e x ∂μ ≤ (μ Set.univ).toReal := by
    have hm : Measurable (hit e) := measurable_hit_comp measurable_const measurable_id
    have hi : Integrable (hit e) μ := Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hit_mem e x).1).trans_le (hit_mem e x).2)
    simpa only [integral_const, measureReal_def, smul_eq_mul, mul_one] using
      (integral_mono hi (integrable_const (1 : ℝ)) fun x ↦ (hit_mem e x).2)
  apply Integrable.of_bound (hM.indicator hE.compl).aestronglyMeasurable (μ Set.univ).toReal
  refine Filter.Eventually.of_forall fun e ↦ ?_
  change ‖omittedEventMass μ E e‖ ≤ (μ Set.univ).toReal
  rw [Real.norm_of_nonneg (omittedEventMass_nonneg μ E e)]
  by_cases he : e ∈ Eᶜ
  · simpa [omittedEventMass, he] using hB e
  · simp [omittedEventMass, he, ENNReal.toReal_nonneg]

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem scheduledOmittedWeight_ofFn (E : Set (EventSpec X)) (n : ℕ)
    (ee : Fin n → EventSpec X) :
    scheduledOmittedWeight μ (List.ofFn fun i ↦ eventRetentionFlag E (ee i)) =
      ∑ i, omittedEventMass μ E (ee i) := by
  classical
  induction n with
  | zero => simp [scheduledOmittedWeight, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, scheduledOmittedWeight, Fin.sum_univ_succ, ih]
    by_cases h : ee 0 ∈ E <;> simp [eventRetentionFlag, omittedEventMass, h]

noncomputable def iidScheduleDiscrepancy (E : Set (EventSpec X)) (p : X → ℝ) (n : ℕ) : ℝ :=
  ∫ ee : Fin n → EventSpec X,
    scheduledDiscrepancy μ (List.ofFn fun i ↦ eventRetentionFlag E (ee i)) p p
      ∂Measure.pi (fun _ => ν)

theorem iidScheduleDiscrepancy_bounds (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p : X → ℝ) (hp : Measurable p) (h : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) :
    iidScheduleDiscrepancy μ ν E p n ∈ Set.Icc 0 (n * ∫ e, omittedEventMass μ E e ∂ν) := by
  let Q := Measure.pi (fun _ : Fin n => ν)
  let F : (Fin n → EventSpec X) → ℝ := fun ee ↦
    scheduledDiscrepancy μ (List.ofFn fun i ↦ eventRetentionFlag E (ee i)) p p
  let G : (Fin n → EventSpec X) → ℝ := fun ee ↦ ∑ i, omittedEventMass μ E (ee i)
  have hF : Measurable F := by
    let events := List.ofFn fun i : Fin n ↦ fun ee : Fin n → EventSpec X ↦ eventRetentionFlag E (ee i)
    have hL : ∀ f ∈ events, Measurable f := by
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact (measurable_eventRetentionFlag E hE).comp (measurable_pi_apply i)
    have h0 : Measurable (Function.uncurry (fun _ : (Fin n → EventSpec X) ↦ p)) :=
      hp.comp measurable_snd
    simpa only [F, events, List.map_ofFn, Function.comp_def] using measurable_scheduledDiscrepancy μ events hL h0 h0
  have hi := integrable_omittedEventMass μ ν E hE
  have hGi : Integrable G Q := integrable_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval hi
  have hFn (ee : Fin n → EventSpec X) : 0 ≤ F ee :=
    scheduledDiscrepancy_nonneg μ _ p p h h
  have hFG (ee : Fin n → EventSpec X) : F ee ≤ G ee := by
    have hh := scheduledDiscrepancy_le μ (List.ofFn fun i ↦ eventRetentionFlag E (ee i)) p p hp hp h h
    simpa [F, G, profileDiscrepancy, scheduledOmittedWeight_ofFn] using hh
  refine ⟨integral_nonneg hFn, ?_⟩
  have hFi := hGi.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall fun ee ↦
    (Real.norm_of_nonneg (hFn ee)).trans_le (hFG ee))
  calc
    _ ≤ ∫ ee, G ee ∂Q := integral_mono hFi hGi hFG
    _ = _ := by
      unfold G Q
      rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_comp_eval hi)]
      have heval (i : Fin n) :
          (∫ ee : Fin n → EventSpec X, omittedEventMass μ E (ee i) ∂Measure.pi (fun _ => ν)) =
            ∫ e, omittedEventMass μ E e ∂ν :=
        integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) hi.aestronglyMeasurable
      simp_rw [heval]
      simp

noncomputable def actualClockCoupledDiscrepancy (E : Set (EventSpec X)) (p : X → ℝ)
    (r t : ℝ≥0) : ℝ :=
  ∫ w, iidScheduleDiscrepancy μ ν E p (exponentialArrivalCount t w) ∂exponentialClock r

theorem actualClockCoupledDiscrepancy_le (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p : X → ℝ) (hp : Measurable p) (h : ∀ x, p x ∈ Set.Icc 0 1)
    (r t : ℝ≥0) (hr : 0 < r) :
    actualClockCoupledDiscrepancy μ ν E p r t ≤
      (r : ℝ) * t * ∫ e, omittedEventMass μ E e ∂ν := by
  let f := iidScheduleDiscrepancy μ ν E p
  let c := ∫ e, omittedEventMass μ E e ∂ν
  have hf : Measurable f := Measurable.of_discrete
  have hB := iidScheduleDiscrepancy_bounds μ ν E hE p hp h
  change (∫ w, f (exponentialArrivalCount t w) ∂exponentialClock r) ≤ (r : ℝ) * t * c
  rw [← integral_map (measurable_exponentialArrivalCount t).aemeasurable hf.aestronglyMeasurable,
    map_exponentialArrivalCount hr t]
  have hdom : Integrable (fun n : ℕ ↦ (n : ℝ) * c) (poissonMeasure (r * t)) :=
    (poisson_integrable_count (r * t)).mul_const _
  have hi : Integrable f (poissonMeasure (r * t)) :=
    hdom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun n ↦
      (Real.norm_of_nonneg (hB n).1).trans_le (hB n).2)
  calc
    _ ≤ ∫ n : ℕ, (n : ℝ) * c ∂poissonMeasure (r * t) := integral_mono hi hdom fun n ↦ (hB n).2
    _ = _ := by rw [integral_mul_const, poisson_integral_count, NNReal.coe_mul]

end Rhone.Probability.SpatialLambda
