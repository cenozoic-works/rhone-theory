/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalRegional
public import Rhone.Probability.ProcessConstruction.DominatedContentExtension
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measurable site–allele profile reconstruction from a countable generating algebra -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Rhone.Probability
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [MeasurableSpace X] {C : Set (Set X)}
variable (μ : Measure X) [IsFiniteMeasure μ]

def ValidRegionalValues (hC : IsSetRing C) (x : C → ℝ) : Prop :=
  x ⟨∅, hC.empty_mem⟩ = 0 ∧
    (∀ A : C, 0 ≤ x A ∧ x A ≤ (μ A.1).toReal) ∧
    ∀ A B : C, Disjoint A.1 B.1 →
      x ⟨A.1 ∪ B.1, hC.union_mem A.2 B.2⟩ = x A + x B

omit [IsFiniteMeasure μ] in
theorem measurableSet_validRegionalValues [Countable C] (hC : IsSetRing C) :
    MeasurableSet {x : C → ℝ | ValidRegionalValues μ hC x} := by
  have h0 : MeasurableSet {x : C → ℝ | x ⟨∅, hC.empty_mem⟩ = 0} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hdom : MeasurableSet {x : C → ℝ | ∀ A : C, 0 ≤ x A ∧ x A ≤ (μ A.1).toReal} := by
    rw [show {x : C → ℝ | ∀ A : C, 0 ≤ x A ∧ x A ≤ (μ A.1).toReal} =
      ⋂ A : C, {x : C → ℝ | 0 ≤ x A} ∩ {x : C → ℝ | x A ≤ (μ A.1).toReal} by ext x; simp]
    exact MeasurableSet.iInter fun A ↦
      (measurableSet_le measurable_const (measurable_pi_apply A)).inter
        (measurableSet_le (measurable_pi_apply A) measurable_const)
  have hadd : MeasurableSet {x : C → ℝ | ∀ A B : C, Disjoint A.1 B.1 →
      x ⟨A.1 ∪ B.1, hC.union_mem A.2 B.2⟩ = x A + x B} := by
    rw [show {x : C → ℝ | ∀ A B : C, Disjoint A.1 B.1 →
      x ⟨A.1 ∪ B.1, hC.union_mem A.2 B.2⟩ = x A + x B} =
      ⋂ A : C, ⋂ B : C, {x : C → ℝ | Disjoint A.1 B.1 →
        x ⟨A.1 ∪ B.1, hC.union_mem A.2 B.2⟩ = x A + x B} by ext x; simp]
    refine MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun B ↦ ?_
    by_cases h : Disjoint A.1 B.1
    · have hsum : Measurable (fun x : C → ℝ ↦ x A + x B) :=
        (measurable_pi_apply A).add (measurable_pi_apply B)
      simpa only [h, true_implies] using measurableSet_eq_fun
        (measurable_pi_apply (X := fun _ : C ↦ ℝ) ⟨A.1 ∪ B.1,hC.union_mem A.2 B.2⟩) hsum
    · simp [h]
  exact h0.inter (hdom.inter hadd)

theorem regionalValues_realized (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (x : C → ℝ) (hx : ValidRegionalValues μ hC x) :
    ∃ η : Measure X, η ≤ μ ∧ ∀ A : C, η A.1 = ENNReal.ofReal (x A) := by
  classical
  let f (A : Set X) : ℝ≥0∞ := if hA : A ∈ C then ENNReal.ofReal (x ⟨A,hA⟩) else 0
  have h0 : f ∅ = 0 := by simp [f, hC.empty_mem, hx.1]
  have hadd {A B : Set X} (hA : A ∈ C) (hB : B ∈ C) (hAB : Disjoint A B) :
      f (A ∪ B) = f A + f B := by
    simp only [f, dite_eq_left hA, dite_eq_left hB, dite_eq_left (hC.union_mem hA hB)]
    rw [hx.2.2 ⟨A,hA⟩ ⟨B,hB⟩ hAB,
      ENNReal.ofReal_add (hx.2.1 ⟨A,hA⟩).1 (hx.2.1 ⟨B,hB⟩).1]
  let m := hC.addContent_of_union f h0 hadd
  have hdom (A : Set X) (hA : A ∈ C) : m A ≤ μ A := by
    have he : m A = ENNReal.ofReal (x ⟨A,hA⟩) := by change f A = _; simp [f, hA]
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal (hx.2.1 ⟨A,hA⟩).2
  obtain ⟨η,hη,_⟩ := existsUnique_submeasure_of_dominated_content hC hu hgen μ m hdom
  refine ⟨η,hη.1,fun A ↦ (hη.2 A.1 A.2).trans ?_⟩
  change f A.1 = _
  simp [f, A.2]

noncomputable def regionalValuesSubmeasure (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (x : C → ℝ) : Measure X := by
  classical
  exact if hx : ValidRegionalValues μ hC x then
    (regionalValues_realized μ hC hu hgen x hx).choose else 0

theorem regionalValuesSubmeasure_le (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (x : C → ℝ) :
    regionalValuesSubmeasure μ hC hu hgen x ≤ μ := by
  classical
  by_cases hx : ValidRegionalValues μ hC x
  · simp only [regionalValuesSubmeasure, dite_eq_left hx]
    exact (regionalValues_realized μ hC hu hgen x hx).choose_spec.1
  · simp only [regionalValuesSubmeasure, dite_eq_right hx]
    exact bot_le

theorem regionalValuesSubmeasure_apply (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (x : C → ℝ)
    (hx : ValidRegionalValues μ hC x) (A : C) :
    regionalValuesSubmeasure μ hC hu hgen x A.1 = ENNReal.ofReal (x A) := by
  classical
  simp only [regionalValuesSubmeasure, dite_eq_left hx]
  exact (regionalValues_realized μ hC hu hgen x hx).choose_spec.2 A

theorem measurable_regionalValuesSubmeasure [Countable C] (hC : IsSetRing C)
    (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) :
    Measurable (regionalValuesSubmeasure μ hC hu hgen) := by
  classical
  let _ (x : C → ℝ) : IsFiniteMeasure (regionalValuesSubmeasure μ hC hu hgen x) :=
    ⟨(regionalValuesSubmeasure_le μ hC hu hgen x Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hbasic (A : Set X) (hA : A ∈ C) :
      Measurable (fun x ↦ regionalValuesSubmeasure μ hC hu hgen x A) := by
    have hh : (fun x ↦ regionalValuesSubmeasure μ hC hu hgen x A) =
        fun x ↦ if ValidRegionalValues μ hC x then ENNReal.ofReal (x ⟨A,hA⟩) else 0 := by
      funext x
      by_cases hx : ValidRegionalValues μ hC x
      · rw [ite_eq_left hx]
        exact regionalValuesSubmeasure_apply μ hC hu hgen x hx ⟨A,hA⟩
      · simp [regionalValuesSubmeasure, hx]
    rw [hh]
    exact Measurable.ite (measurableSet_validRegionalValues μ hC)
      (measurable_pi_apply (X := fun _ : C ↦ ℝ) ⟨A,hA⟩).ennreal_ofReal measurable_const
  exact Measurable.measure_of_isPiSystem hgen hC.isSetSemiring.isPiSystem hbasic (hbasic Set.univ hu)

noncomputable def physicalProfileOfSubmeasure (η : Measure X) (hη : η ≤ μ) : PhysicalProfile μ := by
  have _ : IsFiniteMeasure η := ⟨(hη Set.univ).trans_lt (measure_lt_top μ _)⟩
  let f (b : Bool) (x : X) := (x,b)
  have hf (b : Bool) : Measurable (f b) := measurable_id.prodMk measurable_const
  refine ⟨η.map (f true) + (μ-η).map (f false), ?_⟩
  rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst (hf true),
    Measure.map_map measurable_fst (hf false)]
  change η.map id + (μ-η).map id = μ
  rw [Measure.map_id, Measure.map_id, add_comm, Measure.sub_add_cancel_of_le hη]

theorem physicalRegionalMass_ofSubmeasure (η : Measure X) (hη : η ≤ μ)
    (D : Set X) (hD : MeasurableSet D) :
    physicalRegionalMass μ (physicalProfileOfSubmeasure μ η hη) D = η D := by
  have hm (b : Bool) : Measurable (fun x : X ↦ (x,b)) := measurable_id.prodMk measurable_const
  have hA : MeasurableSet (D ×ˢ ({true} : Set Bool)) := hD.prod (measurableSet_singleton true)
  change (η.map (fun x ↦ (x,true)) + (μ-η).map (fun x ↦ (x,false))) (D ×ˢ {true}) = _
  rw [Measure.add_apply, Measure.map_apply (hm true) hA, Measure.map_apply (hm false) hA]
  simp

theorem measurable_physicalProfileOfSubmeasure {A : Type*} [MeasurableSpace A]
    {η : A → Measure X} (hm : Measurable η) (hη : ∀ a, η a ≤ μ) :
    Measurable (fun a ↦ physicalProfileOfSubmeasure μ (η a) (hη a)) := by
  have hsub : Measurable (fun a ↦ μ - η a) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    have hh : (fun a ↦ (μ - η a) D) = fun a ↦ μ D - η a D := by
      funext a
      let _ : IsFiniteMeasure (η a) := ⟨(hη a Set.univ).trans_lt (measure_lt_top μ _)⟩
      exact Measure.sub_apply hD (hη a)
    rw [hh]
    exact measurable_const.sub ((Measure.measurable_coe hD).comp hm)
  have hp (b : Bool) : Measurable (fun x : X ↦ (x,b)) := measurable_id.prodMk measurable_const
  have ha := ((Measure.measurable_map _ (hp true)).comp hm).add
    ((Measure.measurable_map _ (hp false)).comp hsub)
  exact ha.subtype_mk

noncomputable def regionalValuesPhysicalProfile (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (x : C → ℝ) : PhysicalProfile μ :=
  physicalProfileOfSubmeasure μ (regionalValuesSubmeasure μ hC hu hgen x)
    (regionalValuesSubmeasure_le μ hC hu hgen x)

theorem measurable_regionalValuesPhysicalProfile [Countable C] (hC : IsSetRing C)
    (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) :
    Measurable (regionalValuesPhysicalProfile μ hC hu hgen) :=
  measurable_physicalProfileOfSubmeasure μ (measurable_regionalValuesSubmeasure μ hC hu hgen)
    (regionalValuesSubmeasure_le μ hC hu hgen)

theorem regionalValuesPhysicalProfile_agrees (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (x : C → ℝ)
    (hx : ValidRegionalValues μ hC x) (A : C) :
    (physicalRegionalMass μ (regionalValuesPhysicalProfile μ hC hu hgen x) A.1).toReal = x A := by
  have hA : MeasurableSet A.1 := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.2
  rw [regionalValuesPhysicalProfile, physicalRegionalMass_ofSubmeasure _ _ _ _ hA,
    regionalValuesSubmeasure_apply μ hC hu hgen x hx A, ENNReal.toReal_ofReal (hx.2.1 A).1]

end Rhone.Probability.SpatialLambda
