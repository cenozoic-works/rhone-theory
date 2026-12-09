/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumEvent

/-! # Spatial Lambda–Fleming–Viot reproduction on joint site and allele measures -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

abbrev PhysicalProfile (μ : Measure X) :=
  {m : Measure (X × Bool) // m.map Prod.fst = μ}

variable (μ : Measure X) [IsFiniteMeasure μ]

instance (p : PhysicalProfile μ) : IsFiniteMeasure p.val := by
  constructor
  have h := congrArg (fun m : Measure X ↦ m univ) p.property
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  exact h ▸ measure_lt_top μ univ

private def profileBall (e : EventSpec X) : Set (X × Bool) :=
  Prod.fst ⁻¹' eventBall e

omit [SecondCountableTopology X] in
private theorem measurableSet_profileBall (e : EventSpec X) :
    MeasurableSet (profileBall e) := measurable_fst (measurableSet_eventBall e)

private theorem measurableSet_profileBall_graph :
    MeasurableSet {q : EventSpec X × (X × Bool) | q.2 ∈ profileBall q.1} :=
  (measurable_fst.prodMk measurable_snd.fst) (measurableSet_eventBall_graph (X := X))

private theorem measurable_restrict_profileBall (inside : Bool) :
    Measurable (fun q : PhysicalProfile μ × EventSpec X ↦
      q.1.val.restrict (if inside then profileBall q.2 else (profileBall q.2)ᶜ)) := by
  let K : Kernel (PhysicalProfile μ × EventSpec X) (X × Bool) :=
    ⟨fun q ↦ q.1.val, measurable_subtype_coe.comp measurable_fst⟩
  let _ : IsFiniteKernel K := by
    constructor
    use μ univ, measure_lt_top μ univ
    rintro ⟨p, e⟩
    change p.val univ ≤ μ univ
    have h := congrArg (fun m : Measure X ↦ m univ) p.property
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    exact h.le
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let B : Set ((PhysicalProfile μ × EventSpec X) × (X × Bool)) :=
    {q | q.2 ∈ if inside then profileBall q.1.2 else (profileBall q.1.2)ᶜ}
  have hB : MeasurableSet B := by
    cases inside
    · exact (measurable_fst.snd.prodMk measurable_snd) measurableSet_profileBall_graph.compl
    · exact (measurable_fst.snd.prodMk measurable_snd) measurableSet_profileBall_graph
  have h := Kernel.measurable_kernel_prodMk_left (κ := K) ((measurable_snd hA).inter hB)
  convert h using 1
  funext q
  rw [Measure.restrict_apply hA]
  rfl

omit [SecondCountableTopology X] [IsFiniteMeasure μ] in
private theorem marginal_restrict_profileBall (p : PhysicalProfile μ) (e : EventSpec X)
    (inside : Bool) :
    (p.val.restrict (if inside then profileBall e else (profileBall e)ᶜ)).map Prod.fst =
      μ.restrict (if inside then eventBall e else (eventBall e)ᶜ) := by
  have hm (s : Set X) (hs : MeasurableSet s) :
      (p.val.restrict (Prod.fst ⁻¹' s)).map Prod.fst = μ.restrict s := by
    rw [← Measure.restrict_map_of_aemeasurable measurable_fst.aemeasurable hs, p.property]
  cases inside
  · exact hm _ (measurableSet_eventBall e).compl
  · exact hm _ (measurableSet_eventBall e)

private theorem measurable_restrict_eventBall :
    Measurable (fun e : EventSpec X ↦ μ.restrict (eventBall e)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have h := Kernel.measurable_kernel_prodMk_left (κ := Kernel.const (EventSpec X) μ)
    ((measurable_snd hA).inter (measurableSet_eventBall_graph (X := X)))
  convert h using 1
  funext e
  rw [Measure.restrict_apply hA, Kernel.const_apply]
  rfl

private noncomputable def impact (e : EventSpec X) : ℝ≥0∞ := ENNReal.ofReal e.2.2.val
private noncomputable def retention (e : EventSpec X) : ℝ≥0∞ := ENNReal.ofReal (1 - e.2.2.val)

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem retention_add_impact (e : EventSpec X) : retention e + impact e = 1 := by
  rw [retention, impact, ← ENNReal.ofReal_add (sub_nonneg.mpr e.2.2.property.2) e.2.2.property.1]
  simp

noncomputable def physicalUpdateMeasure (p : PhysicalProfile μ) (e : EventSpec X) (b : Bool) :
    Measure (X × Bool) :=
  p.val.restrict (Prod.fst ⁻¹' eventBall e)ᶜ +
    ENNReal.ofReal (1 - e.2.2.val) • p.val.restrict (Prod.fst ⁻¹' eventBall e) +
    ENNReal.ofReal e.2.2.val • (μ.restrict (eventBall e)).map (fun x ↦ (x, b))

omit [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem physicalUpdateMeasure_marginal (p : PhysicalProfile μ) (e : EventSpec X) (b : Bool) :
    (physicalUpdateMeasure μ p e b).map Prod.fst = μ := by
  have hb : Measurable (fun x : X ↦ (x, b)) := measurable_id.prodMk measurable_const
  rw [physicalUpdateMeasure, Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst hb]
  rw [show Prod.fst ∘ (fun x : X ↦ (x, b)) = id from rfl, Measure.map_id]
  change (p.val.restrict (if false then profileBall e else (profileBall e)ᶜ)).map Prod.fst +
    retention e • (p.val.restrict (if true then profileBall e else (profileBall e)ᶜ)).map Prod.fst +
    impact e • μ.restrict (eventBall e) = μ
  rw [marginal_restrict_profileBall, marginal_restrict_profileBall]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [add_assoc, ← add_smul, retention_add_impact, one_smul, add_comm,
    Measure.restrict_add_restrict_compl (measurableSet_eventBall e)]

noncomputable def physicalUpdate (p : PhysicalProfile μ) (e : EventSpec X) (b : Bool) :
    PhysicalProfile μ := ⟨physicalUpdateMeasure μ p e b, physicalUpdateMeasure_marginal μ p e b⟩

theorem measurable_physicalUpdate :
    Measurable (fun q : (PhysicalProfile μ × EventSpec X) × Bool ↦ physicalUpdate μ q.1.1 q.1.2 q.2) := by
  apply Measurable.subtype_mk
  apply measurable_from_prod_countable_left
  intro b
  have hi : Measurable (fun q : PhysicalProfile μ × EventSpec X ↦ (q.2.2.2.val : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd.snd.snd
  have hmap : Measurable (fun q : PhysicalProfile μ × EventSpec X ↦
      (μ.restrict (eventBall q.2)).map (fun x ↦ (x, b))) :=
    (Measure.measurable_map _ (measurable_id.prodMk measurable_const)).comp
      ((measurable_restrict_eventBall μ).comp measurable_snd)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [physicalUpdateMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact (((Measure.measurable_coe hA).comp (measurable_restrict_profileBall μ false)).add
    ((measurable_const.sub hi).ennreal_ofReal.mul
      ((Measure.measurable_coe hA).comp (measurable_restrict_profileBall μ true)))).add
    (hi.ennreal_ofReal.mul ((Measure.measurable_coe hA).comp hmap))

noncomputable def physicalParent : Kernel (PhysicalProfile μ × EventSpec X) (X × Bool) where
  toFun q := (μ (eventBall q.2))⁻¹ • q.1.val.restrict (Prod.fst ⁻¹' eventBall q.2)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hm := (measurable_eventBall_mass μ).comp
      (measurable_snd : Measurable (Prod.snd : PhysicalProfile μ × EventSpec X → EventSpec X))
    have h := (Measure.measurable_coe hA).comp (measurable_restrict_profileBall μ true)
    exact (ENNReal.inv_strictAnti.antitone.measurable.comp hm).mul h

theorem physicalParent_site_marginal (p : PhysicalProfile μ) (e : EventSpec X) :
    (physicalParent μ (p, e)).map Prod.fst = parentKernel μ e := by
  change ((μ (eventBall e))⁻¹ • p.val.restrict (Prod.fst ⁻¹' eventBall e)).map Prod.fst = _
  rw [Measure.map_smul _ measurable_fst.aemeasurable, parentKernel_apply]
  rw [← Measure.restrict_map_of_aemeasurable measurable_fst.aemeasurable
    (measurableSet_eventBall e), p.property]

variable [IsOpenPosMeasure μ]

instance physicalParent_isMarkov : IsMarkovKernel (physicalParent μ) := by
  refine ⟨fun q ↦ ⟨?_⟩⟩
  have h := congrArg (fun m : Measure X ↦ m Set.univ) (physicalParent_site_marginal μ q.1 q.2)
  have hm : parentKernel μ q.2 Set.univ = 1 := measure_univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, hm] at h
  exact h

noncomputable def physicalEventStep : Kernel (PhysicalProfile μ × EventSpec X) (PhysicalProfile μ) :=
  (Kernel.id.prod ((physicalParent μ).map Prod.snd)).map
    (fun q : (PhysicalProfile μ × EventSpec X) × Bool ↦ physicalUpdate μ q.1.1 q.1.2 q.2)

instance physicalEventStep_isMarkov : IsMarkovKernel (physicalEventStep μ) := by
  let _ := Kernel.IsMarkovKernel.map (κ := physicalParent μ)
    (measurable_snd : Measurable (Prod.snd : X × Bool → Bool))
  unfold physicalEventStep
  apply Kernel.IsMarkovKernel.map
  exact measurable_physicalUpdate μ

noncomputable def physicalStep (ν : Measure (EventSpec X)) :
    Kernel (PhysicalProfile μ) (PhysicalProfile μ) :=
  physicalEventStep μ ∘ₖ Kernel.id.prod (Kernel.const _ ν)

instance physicalStep_isMarkov (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν] :
    IsMarkovKernel (physicalStep μ ν) := by
  unfold physicalStep
  infer_instance

end Rhone.Probability.SpatialLambda
