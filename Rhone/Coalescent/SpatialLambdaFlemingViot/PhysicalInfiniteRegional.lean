/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalRegional
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Absolute integrability of spatial regional drift for sigma-finite event laws -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ]

noncomputable def regionalHitMass (D : Set X) (e : EventSpec X) : ℝ≥0∞ :=
  ENNReal.ofReal e.2.2.val * μ (D ∩ eventBall e)

omit [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem regionalHitMass_eq_lintegral (D : Set X) (e : EventSpec X) :
    regionalHitMass μ D e = ∫⁻ x, ENNReal.ofReal (hit e x) ∂μ.restrict D := by
  have hh : (fun x ↦ ENNReal.ofReal (hit e x)) =
      (eventBall e).indicator (fun _ ↦ ENNReal.ofReal e.2.2.val) := by
    funext x
    by_cases hx : x ∈ eventBall e <;> simp [hit, hx]
  rw [hh, lintegral_indicator_const (measurableSet_eventBall e),
    Measure.restrict_apply (measurableSet_eventBall e), Set.inter_comm]
  rfl

theorem measurable_regionalHitMass (D : Set X) :
    Measurable (regionalHitMass μ D) := by
  rw [show regionalHitMass μ D = _ from funext (regionalHitMass_eq_lintegral μ D)]
  exact (measurable_hit (X := X)).ennreal_ofReal.lintegral_prod_right

theorem lintegral_regionalHitMass_le (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (D : Set X) (R : ℝ≥0∞)
    (hR : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R) :
    (∫⁻ e, regionalHitMass μ D e ∂ν) ≤ R * μ D := by
  simp_rw [regionalHitMass_eq_lintegral μ D]
  have h : AEMeasurable (Function.uncurry (fun e x ↦ ENNReal.ofReal (hit e x))) (ν.prod (μ.restrict D)) :=
    (measurable_hit (X := X)).ennreal_ofReal.aemeasurable
  rw [lintegral_lintegral_swap h]
  exact (lintegral_mono hR).trans_eq (by simp)

variable [IsOpenPosMeasure μ]

noncomputable def physicalRegionalEventDrift (D : Set X) (p : PhysicalProfile μ)
    (e : EventSpec X) : ℝ :=
  (∫ q, (physicalRegionalMass μ q D).toReal ∂physicalEventStep μ (p, e)) -
    (physicalRegionalMass μ p D).toReal

omit [IsOpenPosMeasure μ] in
theorem measurable_physicalRegionalEventDrift (D : Set X) (hD : MeasurableSet D) :
    Measurable (fun pe : PhysicalProfile μ × EventSpec X ↦
      physicalRegionalEventDrift μ D pe.1 pe.2) := by
  unfold physicalRegionalEventDrift
  have hm := (measurable_physicalRegionalMass μ D hD).ennreal_toReal
  exact (hm.stronglyMeasurable.integral_kernel (κ := physicalEventStep μ)).measurable.sub
    (hm.comp measurable_fst)

theorem norm_physicalRegionalEventDrift_le (D : Set X) (hD : MeasurableSet D)
    (p : PhysicalProfile μ) (e : EventSpec X) :
    ‖physicalRegionalEventDrift μ D p e‖ ≤ (regionalHitMass μ D e).toReal := by
  rw [physicalRegionalEventDrift, integral_physicalEventStep_regional_drift μ p e D hD,
    regionalHitMass, ENNReal.toReal_mul, ENNReal.toReal_ofReal e.2.2.property.1,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg e.2.2.property.1]
  apply mul_le_mul_of_nonneg_left _ e.2.2.property.1
  have hball := measurableSet_eventBall e
  have hfreq_le : (physicalRegionalMass μ p (eventBall e)).toReal /
      (μ (eventBall e)).toReal ≤ 1 := by
    apply div_le_one_of_le₀
    · exact ENNReal.toReal_mono (measure_ne_top μ _) (physicalRegionalMass_le μ p _ hball)
    · positivity
  have hfreq_nonneg : 0 ≤ (physicalRegionalMass μ p (eventBall e)).toReal /
      (μ (eventBall e)).toReal := by positivity
  have hm := ENNReal.toReal_mono (measure_ne_top μ _)
    (physicalRegionalMass_le μ p _ (hD.inter hball))
  have hle := mul_le_of_le_one_right (ENNReal.toReal_nonneg (a := μ (D ∩ eventBall e))) hfreq_le
  have hnonneg := mul_nonneg (a := (μ (D ∩ eventBall e)).toReal) ENNReal.toReal_nonneg hfreq_nonneg
  rw [abs_le]
  constructor <;> linarith only [hm, hle, hnonneg,
    ENNReal.toReal_nonneg (a := physicalRegionalMass μ p (D ∩ eventBall e))]

theorem integrable_physicalRegionalEventDrift (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (D : Set X) (hD : MeasurableSet D) (p : PhysicalProfile μ) (R : ℝ≥0∞)
    (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R) :
    Integrable (physicalRegionalEventDrift μ D p) ν := by
  apply (integrable_toReal_of_lintegral_ne_top (measurable_regionalHitMass μ D).aemeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ D))
      (lintegral_regionalHitMass_le μ ν D R hhit))).mono'
  · exact ((measurable_physicalRegionalEventDrift μ D hD).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall (norm_physicalRegionalEventDrift_le μ D hD p)

noncomputable def physicalRegionalEventGenerator (ν : Measure (EventSpec X))
    (D : Set X) (p : PhysicalProfile μ) : ℝ :=
  ∫ e, physicalRegionalEventDrift μ D p e ∂ν

omit [IsOpenPosMeasure μ] in
theorem measurable_physicalRegionalEventGenerator (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (D : Set X) (hD : MeasurableSet D) :
    Measurable (physicalRegionalEventGenerator μ ν D) :=
  (measurable_physicalRegionalEventDrift μ D hD).stronglyMeasurable.integral_prod_right'.measurable

end Rhone.Probability.SpatialLambda
