/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalGenerator
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalRegionalTruncation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The integrated regional generator agrees with finite physical clocks -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

theorem physicalRegionalEventGenerator_eq_physicalGenerator (ν : Measure (EventSpec X))
    [IsProbabilityMeasure ν] (r : ℝ≥0) (D : Set X) (hD : MeasurableSet D)
    (p : PhysicalProfile μ) :
    physicalRegionalEventGenerator μ ((r : ℝ≥0∞) • ν) D p =
      physicalGenerator μ ν r (fun q ↦ (physicalRegionalMass μ q D).toReal) p := by
  rw [physicalRegionalEventGenerator, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    physicalGenerator_regional μ ν r D hD p]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun e ↦
    integral_physicalEventStep_regional_drift μ p e D hD)

theorem physicalRegionalEventGenerator_eq_normalized_physicalGenerator [Nonempty (EventSpec X)]
    (ν : FiniteMeasure (EventSpec X)) (D : Set X) (hD : MeasurableSet D) (p : PhysicalProfile μ) :
    physicalRegionalEventGenerator μ (ν : Measure (EventSpec X)) D p =
      physicalGenerator μ (ν.normalize : Measure (EventSpec X)) ν.mass
        (fun q ↦ (physicalRegionalMass μ q D).toReal) p := by
  have hν : (ν : Measure (EventSpec X)) =
      (ν.mass : ℝ≥0∞) • (ν.normalize : Measure (EventSpec X)) := by
    ext s hs
    rw [Measure.smul_apply, smul_eq_mul, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ENNReal.coe_mul, ← ν.self_eq_mass_mul_normalize, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [hν]
  exact physicalRegionalEventGenerator_eq_physicalGenerator μ _ ν.mass D hD p

noncomputable def finiteSpatialIntensityRestriction (ν : Measure (EventSpec X))
    [SigmaFinite ν] (n : ℕ) : FiniteMeasure (EventSpec X) :=
  ⟨ν.restrict (spanningSets ν n), ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_spanningSets_lt_top ν n⟩⟩

theorem physicalRegionalEventGenerator_finite_clock_approximation [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (D : Set X) (hD : MeasurableSet D)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : PhysicalProfile μ,
      ‖physicalRegionalEventGenerator μ ν D p -
        physicalGenerator μ ((finiteSpatialIntensityRestriction ν n).normalize : Measure (EventSpec X))
          (finiteSpatialIntensityRestriction ν n).mass
          (fun q ↦ (physicalRegionalMass μ q D).toReal) p‖ < ε := by
  filter_upwards [regionalEventGenerator_spanningSets_uniform μ ν D hD R hR hhit ε hε]
    with n hn p
  rw [← physicalRegionalEventGenerator_eq_normalized_physicalGenerator μ _ D hD p]
  exact hn p

end Rhone.Probability.SpatialLambda
