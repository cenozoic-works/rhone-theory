/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumIntrinsicLimit
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Uniqueness of the intrinsic spatial cylindrical limit -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem physicalProfile_eval_bySlices (p : PhysicalProfile μ)
    (A : Set (X × Bool)) (hA : MeasurableSet A) :
    p.val A = physicalRegionalMass μ p ((fun x : X ↦ (x,true)) ⁻¹' A) +
      p.val (((fun x : X ↦ (x,false)) ⁻¹' A) ×ˢ ({false} : Set Bool)) := by
  let T := (fun x : X ↦ (x,true)) ⁻¹' A
  let F := (fun x : X ↦ (x,false)) ⁻¹' A
  have hF : MeasurableSet F := (measurable_id.prodMk (measurable_const (a := false))) hA
  have hsplit : A = (T ×ˢ ({true} : Set Bool)) ∪ (F ×ˢ ({false} : Set Bool)) := by
    ext q
    obtain ⟨x,b⟩ := q
    cases b <;> simp [T,F]
  have hd : Disjoint (T ×ˢ ({true} : Set Bool)) (F ×ˢ ({false} : Set Bool)) := by
    apply Set.disjoint_left.mpr
    intro q hT hF
    have ht : q.2 = true := hT.2
    have hf : q.2 = false := hF.2
    rw [ht] at hf
    contradiction
  change p.val A = p.val (T ×ˢ {true}) + p.val (F ×ˢ {false})
  exact (congrArg p.val hsplit).trans (measure_union hd (hF.prod (measurableSet_singleton false)))

private theorem physicalProfile_falseRegion (p : PhysicalProfile μ) (D : Set X)
    (hD : MeasurableSet D) :
    p.val (D ×ˢ ({false} : Set Bool)) = μ D - physicalRegionalMass μ p D := by
  have h := congrArg (fun W : Measure X ↦ W D) p.property
  rw [Measure.map_apply measurable_fst hD] at h
  have hA : MeasurableSet (Prod.fst ⁻¹' D : Set (X × Bool)) := measurable_fst hD
  have ht : (fun x : X ↦ (x,true)) ⁻¹' (Prod.fst ⁻¹' D) = D := by ext x; simp
  have hf : (fun x : X ↦ (x,false)) ⁻¹' (Prod.fst ⁻¹' D) = D := by ext x; simp
  rw [physicalProfile_eval_bySlices μ p _ hA, ht, hf] at h
  rw [← h, ENNReal.add_sub_cancel_left (show physicalRegionalMass μ p D ≠ ∞ from measure_ne_top p.val _)]

theorem physicalProfile_eq_of_regionalMass (p q : PhysicalProfile μ)
    (h : ∀ D : Set X, MeasurableSet D → physicalRegionalMass μ p D = physicalRegionalMass μ q D) :
    p = q := by
  apply Subtype.ext
  ext A hA
  let T := (fun x : X ↦ (x,true)) ⁻¹' A
  let F := (fun x : X ↦ (x,false)) ⁻¹' A
  have hT : MeasurableSet T := (measurable_id.prodMk (measurable_const (a := true))) hA
  have hF : MeasurableSet F := (measurable_id.prodMk (measurable_const (a := false))) hA
  rw [physicalProfile_eval_bySlices μ p A hA, physicalProfile_eval_bySlices μ q A hA]
  change physicalRegionalMass μ p T + p.val (F ×ˢ {false}) =
    physicalRegionalMass μ q T + q.val (F ×ˢ {false})
  rw [physicalProfile_falseRegion μ p F hF, physicalProfile_falseRegion μ q F hF, h T hT, h F hF]

private noncomputable def intrinsicTrueSubmeasure (p : PhysicalProfile μ) : Measure X :=
  (p.val.restrict (Prod.snd ⁻¹' ({true} : Set Bool))).map Prod.fst

omit [IsFiniteMeasure μ] in
private theorem intrinsicTrueSubmeasure_apply (p : PhysicalProfile μ) (D : Set X) (hD : MeasurableSet D) :
    intrinsicTrueSubmeasure μ p D = physicalRegionalMass μ p D := by
  rw [intrinsicTrueSubmeasure, Measure.map_apply measurable_fst hD,
    Measure.restrict_apply (measurable_fst hD)]
  rfl

private theorem intrinsicTrueSubmeasure_finite (p : PhysicalProfile μ) :
    IsFiniteMeasure (intrinsicTrueSubmeasure μ p) := by
  unfold intrinsicTrueSubmeasure
  infer_instance

theorem physicalProfile_eq_of_generatingRegionalMass {C : Set (Set X)}
    (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (p q : PhysicalProfile μ)
    (h : ∀ D ∈ C, physicalRegionalMass μ p D = physicalRegionalMass μ q D) : p = q := by
  let _ := intrinsicTrueSubmeasure_finite μ p
  have hh (A : Set X) (hA : A ∈ C) :
      intrinsicTrueSubmeasure μ p A = intrinsicTrueSubmeasure μ q A := by
    have hAm : MeasurableSet A := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hA
    rw [intrinsicTrueSubmeasure_apply μ p A hAm, intrinsicTrueSubmeasure_apply μ q A hAm, h A hA]
  have he : intrinsicTrueSubmeasure μ p = intrinsicTrueSubmeasure μ q :=
    ext_of_generate_finite C hgen hC.isSetSemiring.isPiSystem hh (hh Set.univ hu)
  apply physicalProfile_eq_of_regionalMass μ p q
  intro D hD
  rw [← intrinsicTrueSubmeasure_apply μ p D hD, ← intrinsicTrueSubmeasure_apply μ q D hD, he]

noncomputable def intrinsicRegionalEncoding (ω : ℝ≥0 → PhysicalProfile μ) :
    PhysicalRegionalCube (RegionalObservation X) X μ :=
  physicalRegionalCubeReadout μ Prod.fst (fun i ↦ i.2.1) (fun i ↦ i.2.2) ω

theorem measurable_intrinsicRegionalEncoding : Measurable (intrinsicRegionalEncoding μ) :=
  measurable_physicalRegionalCubeReadout μ Prod.fst (fun i : RegionalObservation X ↦ i.2.1) (fun i ↦ i.2.2)

private theorem valid_readout (t : ℝ≥0) (ω : ℝ≥0 → PhysicalProfile μ)
    {C : Set (Set X)} (hC : IsSetRing C) (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) :
    ValidRegionalValues μ hC (regionalAlgebraObservation μ hgen t (intrinsicRegionalEncoding μ ω)) := by
  constructor
  · change (physicalRegionalMass μ (ω t) ∅).toReal = 0
    simp [physicalRegionalMass]
  · constructor
    · intro A
      change 0 ≤ (physicalRegionalMass μ (ω t) A.1).toReal ∧
        (physicalRegionalMass μ (ω t) A.1).toReal ≤ (μ A.1).toReal
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (measure_ne_top μ _)
        (physicalRegionalMass_le μ _ _ (hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.2))⟩
    · intro A B hAB
      change (physicalRegionalMass μ (ω t) (A.1 ∪ B.1)).toReal =
        (physicalRegionalMass μ (ω t) A.1).toReal + (physicalRegionalMass μ (ω t) B.1).toReal
      rw [physicalRegionalMass, Set.union_prod, measure_union]
      · exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      · exact Set.disjoint_left.mpr (fun q h₁ h₂ ↦ Set.disjoint_left.mp hAB h₁.1 h₂.1)
      · have hB : MeasurableSet B.1 := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom B.2
        exact hB.prod (measurableSet_singleton true)

theorem exists_measurable_leftInverse_intrinsicRegionalEncoding [MeasurableSpace.CountablyGenerated X] :
    ∃ G : PhysicalRegionalCube (RegionalObservation X) X μ → (ℝ≥0 → PhysicalProfile μ),
      Measurable G ∧ Function.LeftInverse G (intrinsicRegionalEncoding μ) := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have hc : C.Countable := countable_generateSetAlgebra
    (MeasurableSpace.countable_countableGeneratingSet (α := X))
  let _ : Countable C := hc.to_subtype
  have hAlg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  let hC := hAlg.isSetRing
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    rw [show C = generateSetAlgebra (MeasurableSpace.countableGeneratingSet X) from rfl,
      generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  let G (x : PhysicalRegionalCube (RegionalObservation X) X μ) (t : ℝ≥0) :=
    regionalValuesPhysicalProfile μ hC hAlg.univ_mem hgen (regionalAlgebraObservation μ hgen t x)
  refine ⟨G,Measurable.of_eval (fun t ↦ (measurable_regionalValuesPhysicalProfile μ hC hAlg.univ_mem hgen).comp
    (measurable_regionalAlgebraObservation μ hgen t)),?_⟩
  intro ω
  funext t
  apply physicalProfile_eq_of_generatingRegionalMass μ hC hAlg.univ_mem hgen
  intro A hA
  have h := regionalValuesPhysicalProfile_agrees μ hC hAlg.univ_mem hgen
    (regionalAlgebraObservation μ hgen t (intrinsicRegionalEncoding μ ω))
    (valid_readout μ t ω hC hgen) ⟨A,hA⟩
  change (physicalRegionalMass μ (G (intrinsicRegionalEncoding μ ω) t) A).toReal =
    (physicalRegionalMass μ (ω t) A).toReal at h
  have h₁ : physicalRegionalMass μ (G (intrinsicRegionalEncoding μ ω) t) A ≠ ∞ := measure_ne_top _ _
  have h₂ : physicalRegionalMass μ (ω t) A ≠ ∞ := measure_ne_top _ _
  have he := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂] at he
  exact he

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsOpenPosMeasure μ]
variable [Nonempty (EventSpec X)]

theorem existsUnique_physicalIntrinsic_cylindricalLimit
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    ∃! L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ),
      ∀ J : Finset (RegionalObservation X),
        Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n)
          (physicalProfileOfDensity μ p hp hp01) J) atTop
          (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
            (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))) := by
  obtain ⟨L,hL⟩ := exists_physicalIntrinsic_cylindricalLimit μ ν hν R hR hhit p hp hp01
  obtain ⟨Q,_,hQuniq⟩ := exists_physicalAllRegional_cylindricalLimit μ ν hν R hR hhit p hp hp01
  obtain ⟨G,hG,hleft⟩ := exists_measurable_leftInverse_intrinsicRegionalEncoding μ
  let f := intrinsicRegionalEncoding μ
  have hf : Measurable f := measurable_intrinsicRegionalEncoding μ
  have hbase (M : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ))
      (hM : ∀ J : Finset (RegionalObservation X),
        Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n)
          (physicalProfileOfDensity μ p hp hp01) J) atTop
          (𝓝 (M.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
            (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2))))) :
      M.map f = Q := by
    apply hQuniq
    intro J
    have hr : Measurable (J.restrict : PhysicalRegionalCube (RegionalObservation X) X μ →
        PhysicalRegionalCube J X μ) := Measurable.of_eval fun j ↦ measurable_pi_apply j.1
    have hmap : (M.map f).map J.restrict =
        M.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map hr hf]
      rfl
    rw [hmap]
    exact hM J
  refine ⟨L,hL,?_⟩
  intro M hM
  have he := (hbase M hM).trans (hbase L hL).symm
  have hcomp : G ∘ f = id := funext hleft
  have hev := congrArg (fun N : ProbabilityMeasure (PhysicalRegionalCube (RegionalObservation X) X μ) ↦
    (N : Measure (PhysicalRegionalCube (RegionalObservation X) X μ)).map G) he
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map hG hf, hcomp, Measure.map_id] using hev

omit [BorelSpace X] [IsOpenPosMeasure μ] [Nonempty (EventSpec X)] in
theorem exists_physicalProfile_density (m : PhysicalProfile μ) :
    ∃ (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1),
      physicalProfileOfDensity μ p hp hp01 = m := by
  let η := intrinsicTrueSubmeasure μ m
  let _ : IsFiniteMeasure η := intrinsicTrueSubmeasure_finite μ m
  have hη : η ≤ μ := by
    apply Measure.le_iff.mpr
    intro D hD
    rw [intrinsicTrueSubmeasure_apply μ m D hD]
    exact physicalRegionalMass_le μ m D hD
  let b (x : X) := min 1 (η.rnDeriv μ x)
  have hb : Measurable b := measurable_const.min (Measure.measurable_rnDeriv η μ)
  let p (x : X) := (b x).toReal
  have hp : Measurable p := hb.ennreal_toReal
  have hb₁ (x : X) : b x ≤ 1 := min_le_left _ _
  have h01 (x : X) : p x ∈ Set.Icc 0 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hb₁ x)
  have he : μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) = η := by
    rw [← Measure.withDensity_rnDeriv_eq η μ (Measure.absolutelyContinuous_of_le hη)]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_le_one_of_le hη] with x hx
    change η.rnDeriv μ x ≤ 1 at hx
    have htop : η.rnDeriv μ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
    simp [p,b,min_eq_right hx,ENNReal.ofReal_toReal htop]
  refine ⟨p,hp,h01,?_⟩
  apply physicalProfile_eq_of_regionalMass μ
  intro D hD
  have h1 : physicalRegionalMass μ (physicalProfileOfDensity μ p hp h01) D =
      μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) D := by
    have hD' : MeasurableSet (D ×ˢ ({true} : Set Bool)) := hD.prod (measurableSet_singleton true)
    change profileJointMeasure μ p (D ×ˢ {true}) = _
    rw [profileJointMeasure_apply μ p hD', withDensity_apply _ hD]
    have ht : (fun x : X ↦ (x,true)) ⁻¹' (D ×ˢ ({true} : Set Bool)) = D := by ext x; simp
    have hf : (fun x : X ↦ (x,false)) ⁻¹' (D ×ˢ ({true} : Set Bool)) = ∅ := by ext x; simp
    simp [ht,hf]
  rw [h1,he,intrinsicTrueSubmeasure_apply μ m D hD]

theorem existsUnique_physicalIntrinsic_cylindricalLimit_fromProfile
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : PhysicalProfile μ) :
    ∃! L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ),
      ∀ J : Finset (RegionalObservation X),
        Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
          atTop (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
            (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))) := by
  obtain ⟨q,hq,hq01,rfl⟩ := exists_physicalProfile_density μ p
  exact existsUnique_physicalIntrinsic_cylindricalLimit μ ν hν R hR hhit q hq hq01

end Rhone.Probability.SpatialLambda
