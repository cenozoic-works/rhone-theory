/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumPhysicalCauchy

/-! # Uniform finite-dimensional Cauchy estimates for actual physical spatial clocks -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain Filter Finset
open scoped NNReal ENNReal BigOperators

namespace Rhone.Probability.SpatialLambda

variable {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

noncomputable def physicalRegionalReadouts (t : I → ℝ≥0) (D : I → Set X)
    (ω : ℝ≥0 → PhysicalProfile μ) : I → ℝ :=
  fun i ↦ (physicalRegionalMass μ (ω (t i)) (D i)).toReal

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype I]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem measurable_physicalRegionalReadouts (t : I → ℝ≥0) (D : I → Set X)
    (hD : ∀ i, MeasurableSet (D i)) : Measurable (physicalRegionalReadouts μ t D) :=
  Measurable.of_eval fun i ↦ ((measurable_physicalRegionalMass μ (D i) (hD i)).ennreal_toReal).comp
    (measurable_pi_apply (t i))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsOpenPosMeasure μ] in
private theorem norm_physicalRegionalReadouts_le (t : I → ℝ≥0) (D : I → Set X)
    (hD : ∀ i, MeasurableSet (D i)) (ω : ℝ≥0 → PhysicalProfile μ) :
    ‖physicalRegionalReadouts μ t D ω‖ ≤ (μ Set.univ).toReal := by
  apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
  intro i
  change ‖(physicalRegionalMass μ (ω (t i)) (D i)).toReal‖ ≤ _
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  exact (physicalRegionalMass_le μ (ω (t i)) (D i) (hD i)).trans (measure_mono (Set.subset_univ _))

theorem eventually_physicalRegionalGridTest_finiteClock_cauchy [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m →
      let N := finiteSpatialIntensityRestriction ν n
      let M := finiteSpatialIntensityRestriction ν m
      0 < N.mass → 0 < M.mass →
      ∀ (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
        (t : I → ℝ≥0), (∀ i, t i ≤ T) →
        ∀ (D : I → Set X), (∀ i, MeasurableSet (D i)) → ∀ (f : (I → ℝ) → ℝ), LipschitzWith 1 f →
          let init := physicalProfileOfDensity μ p hp hp01
          let F := fun ω ↦ f (physicalRegionalReadouts μ t D ω)
          |(∫ ω, F ω ∂physicalCoordinateLaw μ (N.normalize : Measure (EventSpec X)) init N.mass) -
           (∫ ω, F ω ∂physicalCoordinateLaw μ (M.normalize : Measure (EventSpec X)) init M.mass)| < ε := by
  let δ := ε / ((Fintype.card I : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_coupledTraceClockLaw_exhaustion_distance_lt μ ν R hR hhit T δ hδ]
    with n hn
  intro m hnm N M hnN hmM p hp h01 t ht D hD f hf init F
  let E := spanningSets ν n
  have hE : MeasurableSet E := measurableSet_spanningSets ν n
  let v := (M.normalize : Measure (EventSpec X))
  let L := (coupledTraceProcess μ v E hE p p hp hp h01 h01).exponentialClockPathLaw
    (emptyCoupledTrace X) M.mass
  let _ : IsProbabilityMeasure L :=
    exists_coupledTraceClockLaw μ v E hE p p hp hp h01 h01 M.mass hmM
  let left := fun (ω : ℝ≥0 → CoupledTraceState X) u ↦ encodeCoupledLeft μ p hp h01 (ω u)
  let right := fun (ω : ℝ≥0 → CoupledTraceState X) u ↦ encodeCoupledRight μ p hp h01 (ω u)
  have hleft : Measurable left := Measurable.of_eval fun u ↦
    (measurable_encodeCoupledLeft μ p hp h01).comp (measurable_pi_apply u)
  have hright : Measurable right := Measurable.of_eval fun u ↦
    (measurable_encodeCoupledRight μ p hp h01).comp (measurable_pi_apply u)
  let Q := retainedPhysicalEventMeasure v E
  obtain ⟨hrate, hnmark⟩ := retained_finiteSpatialIntensityRestriction_normalize ν hnm hnN
  have hQ : 0 < Q.mass := by
    by_contra! h
    have hz : Q.mass = 0 := le_antisymm h bot_le
    have hh : M.mass * Q.mass = N.mass := hrate
    rw [hz, mul_zero] at hh
    exact hnN.ne' hh.symm
  have hNl : L.map left = physicalCoordinateLaw μ (N.normalize : Measure (EventSpec X)) init N.mass := by
    have h := coupledTraceClockLaw_encodeLeft_path μ v E hE p p hp hp h01 h01 M.mass hmM hQ
    change L.map left = physicalCoordinateLaw μ (Q.normalize : Measure (EventSpec X)) init
      (M.mass * Q.mass) at h
    rw [hrate] at h
    have hNorm : Q.normalize = N.normalize := Subtype.ext hnmark
    exact h.trans (congrArg (fun U : ProbabilityMeasure (EventSpec X) ↦
      physicalCoordinateLaw μ (U : Measure (EventSpec X)) init N.mass) hNorm)
  have hMr : L.map right = physicalCoordinateLaw μ (M.normalize : Measure (EventSpec X)) init M.mass :=
    coupledTraceClockLaw_encodeRight_path μ v E hE p p hp hp h01 h01 M.mass hmM
  have hF : Measurable F := hf.continuous.measurable.comp (measurable_physicalRegionalReadouts μ t D hD)
  have hb (ω : ℝ≥0 → PhysicalProfile μ) : ‖F ω‖ ≤ ‖f 0‖ + (μ Set.univ).toReal := by
    let a := physicalRegionalReadouts μ t D ω
    have hdist : ‖f a - f 0‖ ≤ ‖a‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul a 0
    change ‖f a‖ ≤ _
    rw [show f a = f 0 + (f a - f 0) by ring]
    exact (norm_add_le _ _).trans
      (add_le_add_right (hdist.trans (norm_physicalRegionalReadouts_le μ t D hD ω)) _)
  have hi {g : (ℝ≥0 → CoupledTraceState X) → (ℝ≥0 → PhysicalProfile μ)} (hg : Measurable g) :
      Integrable (fun ω ↦ F (g ω)) L :=
    Integrable.of_bound (hF.comp hg).aestronglyMeasurable (‖f 0‖ + (μ Set.univ).toReal)
      (Eventually.of_forall fun ω ↦ hb (g ω))
  let d (i : I) (ω : ℝ≥0 → CoupledTraceState X) := coupledTraceDistance μ p p (ω (t i))
  have hdi (i : I) : Integrable (d i) L :=
    Integrable.of_bound ((measurable_coupledTraceDistance μ p p hp hp).comp
      (measurable_pi_apply (t i))).aestronglyMeasurable (μ Set.univ).toReal
      (Eventually.of_forall fun ω ↦ by
        have hh := coupledTraceDistance_bounds μ p p hp hp h01 h01 (ω (t i))
        rw [Real.norm_of_nonneg hh.1]
        exact hh.2)
  have hpoint (ω : ℝ≥0 → CoupledTraceState X) : |F (left ω) - F (right ω)| ≤ ∑ i, d i ω := by
    let a := physicalRegionalReadouts μ t D (left ω)
    let b := physicalRegionalReadouts μ t D (right ω)
    have hn0 : 0 ≤ ∑ i, d i ω := Finset.sum_nonneg fun i _ ↦
      (coupledTraceDistance_bounds μ p p hp hp h01 h01 (ω (t i))).1
    change |f a - f b| ≤ _
    have hlip : |f a - f b| ≤ ‖a - b‖ := by simpa [dist_eq_norm, Real.norm_eq_abs] using hf.dist_le_mul a b
    apply hlip.trans
    apply (pi_norm_le_iff_of_nonneg hn0).mpr
    intro i
    rw [Real.norm_eq_abs]
    suffices hh : |a i - b i| ≤ d i ω by
      exact hh.trans (single_le_sum (fun j _ ↦
        (coupledTraceDistance_bounds μ p p hp hp h01 h01 (ω (t j))).1) (mem_univ i))
    change |(physicalRegionalMass μ (encodeCoupledLeft μ p hp h01 (ω (t i))) (D i)).toReal -
      (physicalRegionalMass μ (encodeCoupledRight μ p hp h01 (ω (t i))) (D i)).toReal| ≤
      coupledTraceDistance μ p p (ω (t i))
    generalize hs : ω (t i) = y
    obtain ⟨k,h⟩ := y
    exact abs_regionalMass_ofDensity_sub_le μ (traceProfile p k h.1) (traceProfile p k h.2)
      (measurable_traceProfile_fixed p hp k h.1) (measurable_traceProfile_fixed p hp k h.2)
      (traceProfile_mem p h01 k h.1) (traceProfile_mem p h01 k h.2) (D i) (hD i)
  rw [← hNl, ← hMr, integral_map hleft.aemeasurable hF.aestronglyMeasurable,
    integral_map hright.aemeasurable hF.aestronglyMeasurable, ← integral_sub (hi hleft) (hi hright)]
  refine abs_integral_le_integral_abs.trans_lt ?_
  calc
    _ ≤ ∫ ω, ∑ i, d i ω ∂L :=
      integral_mono ((hi hleft).sub (hi hright)).abs
        (integrable_finsetSum univ (fun i _ ↦ hdi i)) hpoint
    _ = ∑ i, ∫ ω, d i ω ∂L := integral_finsetSum univ (fun i _ ↦ hdi i)
    _ ≤ ∑ _i : I, δ := Finset.sum_le_sum fun i _ ↦ le_of_lt (hn m p hp h01 (t i) (ht i) hmM)
    _ < ε := by
      simp only [sum_const, card_univ, nsmul_eq_mul, δ]
      have hpos : (0 : ℝ) < ↑(Fintype.card I) + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hpos]
      nlinarith

end Rhone.Probability.SpatialLambda
