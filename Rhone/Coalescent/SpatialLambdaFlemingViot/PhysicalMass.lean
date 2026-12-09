/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalProfile

/-! # Neutral total allele mass for physical SLFV profiles -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ]

noncomputable def physicalTrueMass (p : PhysicalProfile μ) : ℝ≥0∞ :=
  p.val (Prod.snd ⁻¹' ({true} : Set Bool))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem measurable_physicalTrueMass : Measurable (physicalTrueMass μ) :=
  (Measure.measurable_coe (measurable_snd (measurableSet_singleton true))).comp measurable_subtype_coe

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem physicalTrueMass_le (p : PhysicalProfile μ) : physicalTrueMass μ p ≤ μ Set.univ := by
  have h := congrArg (fun m : Measure X ↦ m Set.univ) p.property
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  rw [← h]
  exact measure_mono (Set.subset_univ _)

variable [IsOpenPosMeasure μ]

theorem lintegral_physicalEventStep_trueMass (p : PhysicalProfile μ) (e : EventSpec X) :
    (∫⁻ q, physicalTrueMass μ q ∂physicalEventStep μ (p, e)) = physicalTrueMass μ p := by
  let A : Set (X × Bool) := Prod.snd ⁻¹' ({true} : Set Bool)
  let B : Set (X × Bool) := Prod.fst ⁻¹' eventBall e
  let v := μ (eventBall e)
  let η : Kernel (PhysicalProfile μ × EventSpec X) Bool := (physicalParent μ).map Prod.snd
  let _ : IsMarkovKernel η := Kernel.IsMarkovKernel.map (κ := physicalParent μ) measurable_snd
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _)
  have hB : MeasurableSet B := measurable_fst (measurableSet_eventBall e)
  have hV : v ≠ 0 := (Metric.measure_ball_pos μ e.1 e.2.1.property).ne'
  have hV' : v ≠ ⊤ := measure_ne_top μ _
  have hBool (b : Bool) :
      ((μ.restrict (eventBall e)).map (fun x : X ↦ (x, b))) A =
        ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞)) b * v := by
    have hb : Measurable (fun x : X ↦ (x, b)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hb hA]
    cases b
    · have he : (fun x : X ↦ (x, false)) ⁻¹' A = ∅ := by ext x; simp [A]
      rw [he, measure_empty]
      simp
    · have he : (fun x : X ↦ (x, true)) ⁻¹' A = univ := by ext x; simp [A]
      rw [he, Measure.restrict_apply_univ]
      simp [v]
  have hParent : η (p, e) {true} = v⁻¹ * p.val (A ∩ B) := by
    rw [show η (p,e) = ((v⁻¹ • p.val.restrict B).map Prod.snd) from
      Kernel.map_apply _ measurable_snd _,
      Measure.map_apply measurable_snd (measurableSet_singleton _), Measure.smul_apply,
      Measure.restrict_apply hA, smul_eq_mul]
  let k := ENNReal.ofReal e.2.2.val
  let l := ENNReal.ofReal (1 - e.2.2.val)
  have hkl : l + k = 1 := by
    dsimp [l, k]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr e.2.2.property.2) e.2.2.property.1]
    simp
  let c := p.val (A ∩ Bᶜ) + l * p.val (A ∩ B)
  have hu (b : Bool) :
      physicalTrueMass μ (physicalUpdate μ p e b) =
        c + (k * v) * ({true} : Set Bool).indicator (fun _ ↦ 1) b := by
    change physicalUpdateMeasure μ p e b A = _
    simp only [physicalUpdateMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, hBool]
    change c + k * (_ * v) = c + (k * v) * _
    rw [mul_comm _ v, mul_assoc]
  have hm : Measurable (fun q : (PhysicalProfile μ × EventSpec X) × Bool ↦
      physicalTrueMass μ (physicalUpdate μ q.1.1 q.1.2 q.2)) :=
    (measurable_physicalTrueMass μ).comp (measurable_physicalUpdate μ)
  change (∫⁻ q, physicalTrueMass μ q ∂((Kernel.id.prod η).map
    (fun y : (PhysicalProfile μ × EventSpec X) × Bool ↦ physicalUpdate μ y.1.1 y.1.2 y.2)) (p, e)) = _
  rw [Kernel.lintegral_map _ (measurable_physicalUpdate μ) _ (measurable_physicalTrueMass μ),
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
  rw [← mul_assoc (k * v), mul_assoc k v, ENNReal.mul_inv_cancel hV hV', mul_one]
  have hsum := congrArg (fun m : Measure (X × Bool) ↦ m A)
    (Measure.restrict_add_restrict_compl (μ := p.val) hB)
  simp only [Measure.add_apply, Measure.restrict_apply hA] at hsum
  change p.val (A ∩ Bᶜ) + l * p.val (A ∩ B) + k * p.val (A ∩ B) = p.val A
  rwa [add_assoc, ← add_mul, hkl, one_mul, add_comm]

theorem lintegral_physicalStep_trueMass (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]
    (p : PhysicalProfile μ) :
    (∫⁻ q, physicalTrueMass μ q ∂physicalStep μ ν p) = physicalTrueMass μ p := by
  rw [physicalStep, Kernel.lintegral_comp _ _ _ (measurable_physicalTrueMass μ)]
  rw [Kernel.lintegral_id_prod
    ((measurable_physicalTrueMass μ).lintegral_kernel (κ := physicalEventStep μ))]
  simp_rw [lintegral_physicalEventStep_trueMass]
  rw [Kernel.const_apply, lintegral_const, measure_univ, mul_one]

end Rhone.Probability.SpatialLambda
