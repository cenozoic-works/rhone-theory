/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCoupledTrace
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalFiniteRegionalCompare

/-! # Vanishing omitted impact in coupled finite spatial restrictions -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain Filter
open scoped NNReal ENNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

omit [IsOpenPosMeasure μ] [IsFiniteMeasure μ] in
private theorem hit_integral_eq_regionalHitMass (e : EventSpec X) :
    (∫ x, hit e x ∂μ) = (regionalHitMass μ Set.univ e).toReal := by
  have hM : Measurable (hit e) := measurable_hit_comp measurable_const measurable_id
  rw [regionalHitMass_eq_lintegral μ Set.univ e, Measure.restrict_univ,
    ← integral_toReal hM.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    (ENNReal.toReal_ofReal (hit_mem e x).1).symm)

omit [IsOpenPosMeasure μ] in
private theorem omittedEventMass_bounds (E : Set (EventSpec X)) (e : EventSpec X) :
    omittedEventMass μ E e ∈ Set.Icc 0 (μ Set.univ).toReal := by
  by_cases he : e ∈ Eᶜ
  · rw [omittedEventMass, Set.indicator_of_mem he, hit_integral_eq_regionalHitMass μ,
      regionalHitMass]
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (measure_ne_top μ _) ?_⟩
    have he' : ENNReal.ofReal e.2.2.val ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal e.2.2.property.2
    calc
      _ ≤ 1 * μ (Set.univ ∩ eventBall e) :=
        mul_le_mul_of_nonneg_right he' (bot_le : (0 : ℝ≥0∞) ≤ _)
      _ ≤ _ := by rw [one_mul]; exact measure_mono (Set.subset_univ _)
  · simp [omittedEventMass, he, ENNReal.toReal_nonneg]

omit [IsOpenPosMeasure μ] in
private theorem omittedEventMass_measurable (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    Measurable (omittedEventMass μ E) :=
  ((measurable_hit (X := X)).stronglyMeasurable.integral_prod_right'.measurable).indicator hE.compl

omit [IsOpenPosMeasure μ] in
private theorem integrable_omittedEventMass_of_finite (ν : Measure (EventSpec X)) [IsFiniteMeasure ν]
    (E : Set (EventSpec X)) (hE : MeasurableSet E) : Integrable (omittedEventMass μ E) ν :=
  Integrable.of_bound (omittedEventMass_measurable μ E hE).aestronglyMeasurable (μ Set.univ).toReal
    (Eventually.of_forall fun e ↦
      (Real.norm_of_nonneg (omittedEventMass_bounds μ E e).1).trans_le
        (omittedEventMass_bounds μ E e).2)

omit [IsOpenPosMeasure μ] in
theorem tendsto_omittedEventMass_spanningSets (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R) :
    Tendsto (fun n ↦ ∫ e, omittedEventMass μ (spanningSets ν n) e ∂ν) atTop (𝓝 0) := by
  let g : EventSpec X → ℝ := fun e ↦ (regionalHitMass μ Set.univ e).toReal
  have hg : Integrable g ν := integrable_toReal_of_lintegral_ne_top
    (measurable_regionalHitMass μ Set.univ).aemeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ _))
      (lintegral_regionalHitMass_le μ ν Set.univ R hhit))
  have hfun (n : ℕ) :
      omittedEventMass μ (spanningSets ν n) = (spanningSets ν n)ᶜ.indicator g := by
    funext e
    unfold omittedEventMass
    simp_rw [hit_integral_eq_regionalHitMass μ]
    rfl
  simp_rw [hfun]
  suffices Tendsto (fun n : ℕ ↦ ∫ e, (spanningSets ν n)ᶜ.indicator g e ∂ν)
      atTop (𝓝 (∫ _ : EventSpec X, (0 : ℝ) ∂ν)) by simpa using this
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Eventually.of_forall fun n ↦ hg.aestronglyMeasurable.indicator
      (measurableSet_spanningSets ν n).compl
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun e ↦ ?_
    by_cases he : e ∈ (spanningSets ν n)ᶜ
    · rw [Set.indicator_of_mem he, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    · rw [Set.indicator_of_notMem he, norm_zero]
      exact ENNReal.toReal_nonneg
  · exact hg
  · refine Eventually.of_forall fun e ↦ ?_
    have hm : e ∈ ⋃ n : ℕ, spanningSets ν n := by rw [iUnion_spanningSets]; trivial
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hm
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : e ∉ (spanningSets ν n)ᶜ := by simpa using spanningSets_mono hn hN
    exact (Set.indicator_of_notMem he g).symm

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem finiteIntensity_eq_smul_normalize [Nonempty (EventSpec X)]
    (Q : FiniteMeasure (EventSpec X)) :
    (Q : Measure (EventSpec X)) = (Q.mass : ℝ≥0∞) • (Q.normalize : Measure (EventSpec X)) := by
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ENNReal.coe_mul, ← Q.self_eq_mass_mul_normalize,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

theorem eventually_coupledTraceClockLaw_exhaustion_distance_lt [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m : ℕ, ∀ (p : X → ℝ) (hp : Measurable p)
      (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (t : ℝ≥0), t ≤ T →
      let Q := finiteSpatialIntensityRestriction ν m
      0 < Q.mass →
      let L := (coupledTraceProcess μ (Q.normalize : Measure (EventSpec X))
        (spanningSets ν n) (measurableSet_spanningSets ν n) p p hp hp hp01 hp01).exponentialClockPathLaw
        (emptyCoupledTrace X) Q.mass
      (∫ ω, coupledTraceDistance μ p p (ω t) ∂L) < ε := by
  have hconv :
      Tendsto (fun n ↦ (T : ℝ) * ∫ e, omittedEventMass μ (spanningSets ν n) e ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_omittedEventMass_spanningSets μ ν R hR hhit)
  filter_upwards [hconv.eventually_lt_const hε] with n hn m p hp hp01 t ht Q hr
  let E := spanningSets ν n
  have hE : MeasurableSet E := measurableSet_spanningSets ν n
  have hi := integrable_omittedEventMass_of_finite μ (Q.normalize : Measure (EventSpec X)) E hE
  refine (coupledTraceClockLaw_distance_le_window μ _ E hE Q.mass T hr hi p hp hp01 t ht).trans_lt ?_
  calc
    _ = (T : ℝ) * ∫ e, omittedEventMass μ E e ∂(Q : Measure (EventSpec X)) := by
      rw [finiteIntensity_eq_smul_normalize Q, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
      ring
    _ ≤ (T : ℝ) * ∫ e, omittedEventMass μ E e ∂ν := by
      apply mul_le_mul_of_nonneg_left _ T.coe_nonneg
      have hI : Integrable (omittedEventMass μ E) ν := by
        have hh : Integrable (fun e ↦ (regionalHitMass μ Set.univ e).toReal) ν :=
          integrable_toReal_of_lintegral_ne_top (measurable_regionalHitMass μ Set.univ).aemeasurable
            (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ _))
              (lintegral_regionalHitMass_le μ ν Set.univ R hhit))
        rw [show omittedEventMass μ E = Eᶜ.indicator (fun e ↦
          (regionalHitMass μ Set.univ e).toReal) by
          unfold omittedEventMass
          simp_rw [hit_integral_eq_regionalHitMass μ]]
        exact hh.indicator hE.compl
      apply integral_mono_measure Measure.restrict_le_self _ hI
      exact Eventually.of_forall fun e ↦ (omittedEventMass_bounds μ E e).1
    _ < ε := hn

end Rhone.Probability.SpatialLambda
