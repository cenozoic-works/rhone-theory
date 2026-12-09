/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalMass

/-! # Regional allele mass for physical SLFV profiles -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ]

noncomputable def physicalRegionalMass (p : PhysicalProfile μ) (D : Set X) : ℝ≥0∞ :=
  p.val (D ×ˢ ({true} : Set Bool))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem measurable_physicalRegionalMass (D : Set X) (hD : MeasurableSet D) :
    Measurable (fun p ↦ physicalRegionalMass μ p D) :=
  (Measure.measurable_coe (hD.prod (measurableSet_singleton true))).comp measurable_subtype_coe

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem physicalRegionalMass_le (p : PhysicalProfile μ) (D : Set X) (hD : MeasurableSet D) :
    physicalRegionalMass μ p D ≤ μ D := by
  have h := congrArg (fun m : Measure X ↦ m D) p.property
  rw [Measure.map_apply measurable_fst hD] at h
  rw [← h]
  exact measure_mono (fun _ hq ↦ hq.1)

variable [IsOpenPosMeasure μ]

theorem lintegral_physicalEventStep_regionalMass (p : PhysicalProfile μ) (e : EventSpec X)
    (D : Set X) (hD : MeasurableSet D) :
    (∫⁻ q, physicalRegionalMass μ q D ∂physicalEventStep μ (p, e)) =
      physicalRegionalMass μ p (D ∩ (eventBall e)ᶜ) +
        ENNReal.ofReal (1 - e.2.2.val) * physicalRegionalMass μ p (D ∩ eventBall e) +
        ENNReal.ofReal e.2.2.val * μ (D ∩ eventBall e) *
          ((μ (eventBall e))⁻¹ * physicalRegionalMass μ p (eventBall e)) := by
  let A : Set (X × Bool) := D ×ˢ ({true} : Set Bool)
  let P : Set (X × Bool) := Prod.snd ⁻¹' ({true} : Set Bool)
  let B : Set (X × Bool) := Prod.fst ⁻¹' eventBall e
  let v := μ (D ∩ eventBall e)
  let η : Kernel (PhysicalProfile μ × EventSpec X) Bool := (physicalParent μ).map Prod.snd
  let _ : IsMarkovKernel η := Kernel.IsMarkovKernel.map (κ := physicalParent μ) measurable_snd
  have hA : MeasurableSet A := hD.prod (measurableSet_singleton _)
  have hP : MeasurableSet P := measurable_snd (measurableSet_singleton _)
  have hB : MeasurableSet B := measurable_fst (measurableSet_eventBall e)
  have hBool (b : Bool) :
      ((μ.restrict (eventBall e)).map (fun x : X ↦ (x, b))) A =
        ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞)) b * v := by
    have hb : Measurable (fun x : X ↦ (x, b)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hb hA]
    cases b
    · have he : (fun x : X ↦ (x, false)) ⁻¹' A = ∅ := by ext x; simp [A]
      rw [he, measure_empty]
      simp
    · have he : (fun x : X ↦ (x, true)) ⁻¹' A = D := by ext x; simp [A]
      rw [he, Measure.restrict_apply hD]
      simp [v]
  have hParent : η (p, e) {true} =
      (μ (eventBall e))⁻¹ * physicalRegionalMass μ p (eventBall e) := by
    rw [show η (p,e) = ((((μ (eventBall e))⁻¹) • p.val.restrict B).map Prod.snd) from
      Kernel.map_apply _ measurable_snd _,
      Measure.map_apply measurable_snd (measurableSet_singleton _), Measure.smul_apply,
      Measure.restrict_apply hP, smul_eq_mul]
    change (μ (eventBall e))⁻¹ * p.val (P ∩ B) =
      (μ (eventBall e))⁻¹ * p.val (eventBall e ×ˢ ({true} : Set Bool))
    rw [show P ∩ B = eventBall e ×ˢ ({true} : Set Bool) by
      ext q
      exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩]
  let k := ENNReal.ofReal e.2.2.val
  let l := ENNReal.ofReal (1 - e.2.2.val)
  let c := p.val (A ∩ Bᶜ) + l * p.val (A ∩ B)
  have hu (b : Bool) :
      physicalRegionalMass μ (physicalUpdate μ p e b) D =
        c + (k * v) * ({true} : Set Bool).indicator (fun _ ↦ 1) b := by
    change physicalUpdateMeasure μ p e b A = _
    simp only [physicalUpdateMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, hBool]
    change c + k * (_ * v) = c + (k * v) * _
    rw [mul_comm _ v, mul_assoc]
  have hm : Measurable (fun q : (PhysicalProfile μ × EventSpec X) × Bool ↦
      physicalRegionalMass μ (physicalUpdate μ q.1.1 q.1.2 q.2) D) :=
    (measurable_physicalRegionalMass μ D hD).comp (measurable_physicalUpdate μ)
  change (∫⁻ q, physicalRegionalMass μ q D ∂((Kernel.id.prod η).map
    (fun y : (PhysicalProfile μ × EventSpec X) × Bool ↦ physicalUpdate μ y.1.1 y.1.2 y.2)) (p, e)) = _
  rw [Kernel.lintegral_map _ (measurable_physicalUpdate μ) _ (measurable_physicalRegionalMass μ D hD),
    Kernel.lintegral_id_prod hm]
  simp_rw [hu]
  have hi : Measurable (({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_singleton _)
  have hmul : Measurable (fun b : Bool ↦ (k * v) * ({true} : Set Bool).indicator (fun _ ↦ 1) b) :=
    measurable_const.mul hi
  rw [lintegral_add_right (fun _ ↦ c) hmul, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hi]
  change c + (k * v) * (∫⁻ b, ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞) b ∂η (p,e)) = _
  rw [lintegral_indicator_one (measurableSet_singleton _), hParent]
  have h₁ : A ∩ Bᶜ = (D ∩ (eventBall e)ᶜ) ×ˢ ({true} : Set Bool) := by
    ext q
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have h₂ : A ∩ B = (D ∩ eventBall e) ×ˢ ({true} : Set Bool) := by
    ext q
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  simp only [c, h₁, h₂, physicalRegionalMass, l, k, v]

theorem integral_physicalEventStep_regional_drift (p : PhysicalProfile μ) (e : EventSpec X)
    (D : Set X) (hD : MeasurableSet D) :
    (∫ q, (physicalRegionalMass μ q D).toReal ∂physicalEventStep μ (p, e)) -
        (physicalRegionalMass μ p D).toReal =
      e.2.2.val * ((μ (D ∩ eventBall e)).toReal *
        ((physicalRegionalMass μ p (eventBall e)).toReal / (μ (eventBall e)).toReal) -
        (physicalRegionalMass μ p (D ∩ eventBall e)).toReal) := by
  rw [integral_toReal (measurable_physicalRegionalMass μ D hD).aemeasurable,
    lintegral_physicalEventStep_regionalMass μ p e D hD]
  · have hfin (U : Set X) : physicalRegionalMass μ p U ≠ ⊤ := measure_ne_top p.val _
    have hpos : μ (eventBall e) ≠ 0 := (Metric.measure_ball_pos μ e.1 e.2.1.property).ne'
    have hrep : ENNReal.ofReal e.2.2.val * μ (D ∩ eventBall e) *
        ((μ (eventBall e))⁻¹ * physicalRegionalMass μ p (eventBall e)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
        (ENNReal.mul_ne_top (by simpa using hpos) (hfin _))
    have hkeep : ENNReal.ofReal (1 - e.2.2.val) * physicalRegionalMass μ p (D ∩ eventBall e) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)
    have hsplit :
        physicalRegionalMass μ p D =
          physicalRegionalMass μ p (D ∩ (eventBall e)ᶜ) + physicalRegionalMass μ p (D ∩ eventBall e) := by
      let A : Set (X × Bool) := D ×ˢ ({true} : Set Bool)
      let B : Set (X × Bool) := Prod.fst ⁻¹' eventBall e
      have h := congrArg (fun m : Measure (X × Bool) ↦ m A)
        (Measure.restrict_add_restrict_compl (μ := p.val) (measurable_fst (measurableSet_eventBall e)))
      have hA : MeasurableSet A := hD.prod (measurableSet_singleton true)
      simp only [Measure.add_apply, Measure.restrict_apply hA] at h
      change p.val A = p.val ((D ∩ (eventBall e)ᶜ) ×ˢ ({true} : Set Bool)) +
        p.val ((D ∩ eventBall e) ×ˢ ({true} : Set Bool))
      rw [show (D ∩ (eventBall e)ᶜ) ×ˢ ({true} : Set Bool) = A ∩ Bᶜ by ext q; aesop,
        show (D ∩ eventBall e) ×ˢ ({true} : Set Bool) = A ∩ B by ext q; aesop]
      exact h.symm.trans (add_comm _ _)
    rw [hsplit, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin _, hkeep⟩) hrep,
      ENNReal.toReal_add (hfin _) hkeep, ENNReal.toReal_add (hfin _) (hfin _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (sub_nonneg.mpr e.2.2.property.2),
      ENNReal.toReal_ofReal e.2.2.property.1, div_eq_mul_inv]
    ring
  · exact Filter.Eventually.of_forall fun q ↦ lt_of_le_of_lt (physicalRegionalMass_le μ q D hD)
      (measure_lt_top μ _)

end Rhone.Probability.SpatialLambda
