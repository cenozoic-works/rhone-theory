/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCoupledExhaustion
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumTraceProjection

/-! # Cauchy estimates for actual physical SLFV finite-intensity marginals -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain Filter
open scoped NNReal ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem normalize_mass_smul {A : Type*} [MeasurableSpace A] [Nonempty A] (M : FiniteMeasure A) :
    (M : Measure A) = (M.mass : ℝ≥0∞) • (M.normalize : Measure A) := by
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ENNReal.coe_mul, ← M.self_eq_mass_mul_normalize, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem retained_finiteSpatialIntensityRestriction_normalize [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] {n m : ℕ} (hnm : n ≤ m)
    (hn : 0 < (finiteSpatialIntensityRestriction ν n).mass) :
    let M := finiteSpatialIntensityRestriction ν m
    let N := finiteSpatialIntensityRestriction ν n
    let Q := retainedPhysicalEventMeasure (M.normalize : Measure (EventSpec X)) (spanningSets ν n)
    M.mass * Q.mass = N.mass ∧
      (Q.normalize : Measure (EventSpec X)) = (N.normalize : Measure (EventSpec X)) := by
  intro M N Q
  have hQ : (N : Measure (EventSpec X)) = (M.mass : ℝ≥0∞) • (Q : Measure (EventSpec X)) := by
    have h :=
      congrArg (fun η : Measure (EventSpec X) ↦ η.restrict (spanningSets ν n))
        (normalize_mass_smul M)
    rw [Measure.restrict_smul] at h
    change ((ν.restrict (spanningSets ν m)).restrict (spanningSets ν n)) =
      (M.mass : ℝ≥0∞) • (Q : Measure (EventSpec X)) at h
    rw [Measure.restrict_restrict_of_subset (spanningSets_mono hnm)] at h
    exact h
  have hm : (N.mass : ℝ≥0∞) = (M.mass : ℝ≥0∞) * (Q.mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass, hQ, Measure.smul_apply, smul_eq_mul, ← FiniteMeasure.ennreal_mass]
  have hm' : M.mass * Q.mass = N.mass := by
    exact_mod_cast hm.symm
  refine ⟨hm', ?_⟩
  ext A hA
  have heq : (N.mass : ℝ≥0∞) * (N.normalize : Measure (EventSpec X)) A =
      (N.mass : ℝ≥0∞) * (Q.normalize : Measure (EventSpec X)) A := by
    have h := congrArg (fun η : Measure (EventSpec X) ↦ η A) hQ
    rw [normalize_mass_smul N, normalize_mass_smul Q, Measure.smul_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hm] at h
    exact h
  have h0 : (N.mass : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := congrArg (fun z : ℝ≥0∞ ↦ (N.mass : ℝ≥0∞)⁻¹ * z) heq
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top, one_mul] using hs.symm

variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

omit [IsOpenPosMeasure μ] [IsFiniteMeasure μ] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem physicalRegionalMass_ofDensity_toReal (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (D : Set X) (hD : MeasurableSet D) :
    (physicalRegionalMass μ (physicalProfileOfDensity μ p hp hp01) D).toReal =
      ∫ x in D, p x ∂μ := by
  have hA : MeasurableSet (D ×ˢ ({true} : Set Bool)) := hD.prod (measurableSet_singleton true)
  change (profileJointMeasure μ p (D ×ˢ {true})).toReal = _
  rw [profileJointMeasure_apply μ p hA]
  have ht : (fun x : X ↦ (x,true)) ⁻¹' (D ×ˢ ({true} : Set Bool)) = D := by ext x; simp
  have hf : (fun x : X ↦ (x,false)) ⁻¹' (D ×ˢ ({true} : Set Bool)) = ∅ := by ext x; simp
  rw [ht, hf, Measure.restrict_empty, lintegral_zero_measure, add_zero, ← integral_toReal hp.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ ENNReal.toReal_ofReal (hp01 x).1)

omit [IsOpenPosMeasure μ] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem abs_regionalMass_ofDensity_sub_le (p q : X → ℝ) (hp : Measurable p)
    (hq : Measurable q) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (D : Set X) (hD : MeasurableSet D) :
    |(physicalRegionalMass μ (physicalProfileOfDensity μ p hp hp01) D).toReal -
      (physicalRegionalMass μ (physicalProfileOfDensity μ q hq hq01) D).toReal| ≤
      profileDiscrepancy μ p q := by
  have hi {f : X → ℝ} (hm : Measurable f) (h01 : ∀ x, f x ∈ Set.Icc 0 1) :
      Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (h01 x).1).trans_le (h01 x).2)
  rw [physicalRegionalMass_ofDensity_toReal μ p hp hp01 D hD,
    physicalRegionalMass_ofDensity_toReal μ q hq hq01 D hD, ← integral_sub (hi hp hp01).restrict
      (hi hq hq01).restrict]
  apply (abs_integral_le_integral_abs).trans
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x ↦ abs_nonneg (p x - q x)) ((hi hp hp01).sub (hi hq hq01)).abs

theorem eventually_physicalRegionalTest_finiteClock_cauchy [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m →
      let N := finiteSpatialIntensityRestriction ν n
      let M := finiteSpatialIntensityRestriction ν m
      0 < N.mass → 0 < M.mass →
      ∀ (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
        (t : ℝ≥0), t ≤ T →
        ∀ (D : Set X), MeasurableSet D → ∀ (f : ℝ → ℝ), LipschitzWith 1 f →
          let init := physicalProfileOfDensity μ p hp hp01
          let mass := fun y : PhysicalProfile μ ↦ f (physicalRegionalMass μ y D).toReal
          |(∫ y, mass y ∂physicalTransition μ (N.normalize : Measure (EventSpec X)) N.mass t init) -
           (∫ y, mass y ∂physicalTransition μ (M.normalize : Measure (EventSpec X)) M.mass t init)| < ε := by
  filter_upwards [eventually_coupledTraceClockLaw_exhaustion_distance_lt μ ν R hR hhit T ε hε]
    with n hn
  intro m hnm N M hnN hmM p hp h01 t ht D hD f hf init mass
  let E := spanningSets ν n
  have hE : MeasurableSet E := measurableSet_spanningSets ν n
  let v := (M.normalize : Measure (EventSpec X))
  let L := (coupledTraceProcess μ v E hE p p hp hp h01 h01).exponentialClockPathLaw
    (emptyCoupledTrace X) M.mass
  let _ : IsProbabilityMeasure L :=
    exists_coupledTraceClockLaw μ v E hE p p hp hp h01 h01 M.mass hmM
  let left := fun ω : ℝ≥0 → CoupledTraceState X ↦ encodeCoupledLeft μ p hp h01 (ω t)
  let right := fun ω : ℝ≥0 → CoupledTraceState X ↦ encodeCoupledRight μ p hp h01 (ω t)
  have hleft : Measurable left := (measurable_encodeCoupledLeft μ p hp h01).comp (measurable_pi_apply t)
  have hright : Measurable right := (measurable_encodeCoupledRight μ p hp h01).comp (measurable_pi_apply t)
  have hM := coupledTraceClockLaw_encodeRight μ v E hE p p hp hp h01 h01 M.mass t hmM
  have hN := coupledTraceClockLaw_encodeLeft μ v E hE p p hp hp h01 h01 M.mass t hmM
  obtain ⟨hrate, hnmark⟩ := retained_finiteSpatialIntensityRestriction_normalize ν hnm hnN
  have hNl : L.map left = physicalTransition μ (N.normalize : Measure (EventSpec X)) N.mass t init := by
    rw [show L.map left = _ from hN]
    rw [hrate, hnmark]
  have hMr : L.map right = physicalTransition μ (M.normalize : Measure (EventSpec X)) M.mass t init := hM
  have hmass : Measurable mass := hf.continuous.measurable.comp
    (measurable_physicalRegionalMass μ D hD).ennreal_toReal
  have hmbnd (y : PhysicalProfile μ) : ‖mass y‖ ≤ ‖f 0‖ + (μ D).toReal := by
    let a := (physicalRegionalMass μ y D).toReal
    have hdist : ‖f a - f 0‖ ≤ a := by
      simpa [Real.dist_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ a from ENNReal.toReal_nonneg)]
        using hf.dist_le_mul a 0
    have hvol : a ≤ (μ D).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ D) (physicalRegionalMass_le μ y D hD)
    change ‖f a‖ ≤ _
    rw [show f a = f 0 + (f a - f 0) by ring]
    exact (norm_add_le _ _).trans (add_le_add_right (hdist.trans hvol) _)
  have hi {g : (ℝ≥0 → CoupledTraceState X) → PhysicalProfile μ} (hg : Measurable g) :
      Integrable (fun ω ↦ mass (g ω)) L :=
    Integrable.of_bound (hmass.comp hg).aestronglyMeasurable (‖f 0‖ + (μ D).toReal)
      (Eventually.of_forall fun ω ↦ hmbnd (g ω))
  have hC : Measurable (fun ω : ℝ≥0 → CoupledTraceState X ↦ coupledTraceDistance μ p p (ω t)) :=
    (measurable_coupledTraceDistance μ p p hp hp).comp (measurable_pi_apply t)
  have hCi : Integrable (fun ω : ℝ≥0 → CoupledTraceState X ↦ coupledTraceDistance μ p p (ω t)) L :=
    Integrable.of_bound hC.aestronglyMeasurable (μ Set.univ).toReal
      (Eventually.of_forall fun ω ↦ by
        have hb := coupledTraceDistance_bounds μ p p hp hp h01 h01 (ω t)
        rw [Real.norm_of_nonneg hb.1]
        exact hb.2)
  rw [← hNl, ← hMr, integral_map hleft.aemeasurable hmass.aestronglyMeasurable,
    integral_map hright.aemeasurable hmass.aestronglyMeasurable, ← integral_sub (hi hleft) (hi hright)]
  refine abs_integral_le_integral_abs.trans_lt ?_
  have hdis : (∫ ω, |mass (left ω) - mass (right ω)| ∂L) ≤
      ∫ ω, coupledTraceDistance μ p p (ω t) ∂L := by
    apply integral_mono ((hi hleft).sub (hi hright)).abs hCi
    intro ω
    change |mass (encodeCoupledLeft μ p hp h01 (ω t)) -
      mass (encodeCoupledRight μ p hp h01 (ω t))| ≤ coupledTraceDistance μ p p (ω t)
    generalize hstate : ω t = j
    obtain ⟨k,h⟩ := j
    let a := (physicalRegionalMass μ (encodeCoupledLeft μ p hp h01 ⟨k,h⟩) D).toReal
    let b := (physicalRegionalMass μ (encodeCoupledRight μ p hp h01 ⟨k,h⟩) D).toReal
    change |f a - f b| ≤ _
    have hLip : |f a - f b| ≤ |a - b| := by simpa [Real.dist_eq] using hf.dist_le_mul a b
    exact hLip.trans (abs_regionalMass_ofDensity_sub_le μ (traceProfile p k h.1) (traceProfile p k h.2)
      (measurable_traceProfile_fixed p hp k h.1) (measurable_traceProfile_fixed p hp k h.2)
      (traceProfile_mem p h01 k h.1) (traceProfile_mem p h01 k h.2) D hD)
  exact hdis.trans_lt (hn m p hp h01 t ht hmM)

end Rhone.Probability.SpatialLambda
