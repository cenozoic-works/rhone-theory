/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumAllRegional
public import Rhone.Coalescent.SpatialLambdaFlemingViot.RegionalReconstruction
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Data.Fin.VecNotation

/-! # Intrinsic physical profiles from the limiting regional observations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable [Nonempty (EventSpec X)]

theorem physicalAllRegional_ae_closedFinite {I : Type*} [Fintype I]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) {Q : ProbabilityMeasure (PhysicalRegionalCube (RegionalObservation X) X μ)}
    (hQ : ∀ J : Finset (RegionalObservation X), Tendsto
      (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (Q.map J.restrict)))
    (g : I → RegionalObservation X) {C : Set (PhysicalRegionalCube I X μ)} (hC : IsClosed C)
    (h : ∀ ω : ℝ≥0 → PhysicalProfile μ,
      physicalRegionalCubeReadout μ (fun i ↦ (g i).1) (fun i ↦ (g i).2.1)
        (fun i ↦ (g i).2.2) ω ∈ C) :
    ∀ᵐ x ∂(Q : Measure (PhysicalRegionalCube (RegionalObservation X) X μ)),
      (fun i : I ↦ x (g i)) ∈ C := by
  classical
  let J : Finset (RegionalObservation X) := Finset.univ.image g
  let j (i : I) : J := ⟨g i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let f : PhysicalRegionalCube J X μ → PhysicalRegionalCube I X μ := fun x i ↦ x (j i)
  have hf : Continuous f := continuous_pi fun i ↦ continuous_apply (j i)
  let E := f ⁻¹' C
  have hE : IsClosed E := hC.preimage hf
  have hfull : ∀ᶠ n in atTop,
      (physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J :
        Measure (PhysicalRegionalCube J X μ)) E = 1 := by
    filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
    let V := finiteSpatialIntensityRestriction ν n
    let L := physicalCoordinateLaw μ (V.normalize : Measure (EventSpec X)) p V.mass
    let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ _ p hn
    unfold physicalNamedRegionalGrid
    rw [physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn,
      Measure.map_apply (measurable_physicalRegionalCubeReadout μ _ _ _) hE.measurableSet]
    have hall : ∀ ω : ℝ≥0 → PhysicalProfile μ,
        physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1) (fun j : J ↦ j.1.2.1)
          (fun j : J ↦ j.1.2.2) ω ∈ E := h
    have hset : (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1) (fun j : J ↦ j.1.2.1)
          (fun j : J ↦ j.1.2.2)) ⁻¹' E = Set.univ := Set.eq_univ_of_forall hall
    rw [hset]
    exact measure_univ
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hQ J) hE
  rw [Filter.limsup_congr hfull, Filter.limsup_const] at hlim
  have hEq : (Q.map J.restrict : Measure (PhysicalRegionalCube J X μ)) E = 1 :=
    le_antisymm prob_le_one hlim
  have hr : Measurable (J.restrict : PhysicalRegionalCube (RegionalObservation X) X μ →
      PhysicalRegionalCube J X μ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hr hE.measurableSet] at hEq
  apply ae_iff.mpr
  change (Q : Measure (PhysicalRegionalCube (RegionalObservation X) X μ)) (J.restrict ⁻¹' E)ᶜ = 0
  rw [prob_compl_eq_one_sub (hr hE.measurableSet), hEq, tsub_self]

variable {C : Set (Set X)}

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty (EventSpec X)] in
def regionalAlgebraObservation (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (t : ℝ≥0) (x : PhysicalRegionalCube (RegionalObservation X) X μ) (A : C) : ℝ :=
  x (t, ⟨A.1,hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.2⟩)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]
  [IsOpenPosMeasure μ] [Nonempty (EventSpec X)] in
theorem measurable_regionalAlgebraObservation
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (t : ℝ≥0) :
    Measurable (regionalAlgebraObservation μ hgen t) := by
  apply Measurable.of_eval
  intro A
  exact measurable_subtype_coe.comp
    (measurable_pi_apply ((t,⟨A.1,hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.2⟩) : RegionalObservation X))

theorem physicalAllRegional_ae_validRegionalValues [Countable C] (hC : IsSetRing C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) {Q : ProbabilityMeasure (PhysicalRegionalCube (RegionalObservation X) X μ)}
    (hQ : ∀ J : Finset (RegionalObservation X), Tendsto
      (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (Q.map J.restrict)))
    (t : ℝ≥0) :
    ∀ᵐ x ∂(Q : Measure (PhysicalRegionalCube (RegionalObservation X) X μ)),
      ValidRegionalValues μ hC (regionalAlgebraObservation μ hgen t x) := by
  let S := PhysicalRegionalCube (RegionalObservation X) X μ
  let v := regionalAlgebraObservation μ hgen t
  let g (A : C) : RegionalObservation X :=
    (t,⟨A.1,hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.2⟩)
  have hnonneg (x : S) (A : C) : 0 ≤ v x A := (x (g A)).property.1
  have hzero : ∀ᵐ x ∂(Q : Measure S), v x ⟨∅,hC.empty_mem⟩ = 0 := by
    let A : C := ⟨∅,hC.empty_mem⟩
    let E : Set (PhysicalRegionalCube Unit X μ) := {y | (y () : ℝ) = 0}
    have hE : IsClosed E := isClosed_eq
      (continuous_subtype_val.comp
        (continuous_apply () : Continuous (fun y : PhysicalRegionalCube Unit X μ ↦ y ())))
      continuous_const
    exact physicalAllRegional_ae_closedFinite μ ν hν p hQ (fun _ : Unit ↦ g A) hE
      (fun ω ↦ by
        change (physicalRegionalMass μ (ω t) ∅).toReal = 0
        simp [physicalRegionalMass])
  have hdom (A : C) : ∀ᵐ x ∂(Q : Measure S), v x A ≤ (μ A.1).toReal := by
    let E : Set (PhysicalRegionalCube Unit X μ) := {y | (y () : ℝ) ≤ (μ A.1).toReal}
    have hE : IsClosed E := isClosed_le
      (continuous_subtype_val.comp
        (continuous_apply () : Continuous (fun y : PhysicalRegionalCube Unit X μ ↦ y ())))
      continuous_const
    exact physicalAllRegional_ae_closedFinite μ ν hν p hQ (fun _ : Unit ↦ g A) hE
      (fun ω ↦ by
        change (physicalRegionalMass μ (ω t) A.1).toReal ≤ (μ A.1).toReal
        exact ENNReal.toReal_mono (measure_ne_top μ _)
          (physicalRegionalMass_le μ _ _ (g A).2.2))
  have hadd (A B : C) : ∀ᵐ x ∂(Q : Measure S), Disjoint A.1 B.1 →
      v x ⟨A.1 ∪ B.1,hC.union_mem A.2 B.2⟩ = v x A + v x B := by
    by_cases hd : Disjoint A.1 B.1
    · let U : C := ⟨A.1 ∪ B.1,hC.union_mem A.2 B.2⟩
      let f : Fin 3 → RegionalObservation X := ![g A,g B,g U]
      let E : Set (PhysicalRegionalCube (Fin 3) X μ) := {y | (y 2 : ℝ) = (y 0 : ℝ) + (y 1 : ℝ)}
      have hm (i : Fin 3) : Continuous (fun y : PhysicalRegionalCube (Fin 3) X μ ↦ (y i : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      have hE : IsClosed E := isClosed_eq (hm 2) ((hm 0).add (hm 1))
      have hh := physicalAllRegional_ae_closedFinite μ ν hν p hQ f hE (fun ω ↦ by
        change (physicalRegionalMass μ (ω t) (A.1 ∪ B.1)).toReal =
          (physicalRegionalMass μ (ω t) A.1).toReal + (physicalRegionalMass μ (ω t) B.1).toReal
        rw [physicalRegionalMass, Set.union_prod, measure_union]
        · exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
        · exact Set.disjoint_left.mpr (fun q h₁ h₂ ↦ Set.disjoint_left.mp hd h₁.1 h₂.1)
        · exact (g B).2.2.prod (measurableSet_singleton true))
      exact hh.mono fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ hh ↦ (hd hh).elim
  filter_upwards [hzero, ae_all_iff.mpr hdom, ae_all_iff.mpr (fun A ↦ ae_all_iff.mpr (hadd A))]
    with x hx hd ha
  exact ⟨hx, fun A ↦ ⟨hnonneg x A, hd A⟩, ha⟩

theorem physicalAllRegional_exists_intrinsicPath
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) {Q : ProbabilityMeasure (PhysicalRegionalCube (RegionalObservation X) X μ)}
    (hQ : ∀ J : Finset (RegionalObservation X), Tendsto
      (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (Q.map J.restrict))) :
    ∃ F : PhysicalRegionalCube (RegionalObservation X) X μ → (ℝ≥0 → PhysicalProfile μ),
      Measurable F ∧
      ∀ (t : ℝ≥0) (D : Set X) (hD : MeasurableSet D),
        ∀ᵐ x ∂(Q : Measure (PhysicalRegionalCube (RegionalObservation X) X μ)),
          (physicalRegionalMass μ (F x t) D).toReal = (x (t,⟨D,hD⟩) : ℝ) := by
  classical
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have hc : C.Countable := countable_generateSetAlgebra
    (MeasurableSpace.countable_countableGeneratingSet (α := X))
  let _ : Countable C := hc.to_subtype
  have hAlg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  let hC := hAlg.isSetRing
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    rw [show C = generateSetAlgebra (MeasurableSpace.countableGeneratingSet X) from rfl,
      generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  let F (x : PhysicalRegionalCube (RegionalObservation X) X μ) (t : ℝ≥0) :=
    regionalValuesPhysicalProfile μ hC hAlg.univ_mem hgen (regionalAlgebraObservation μ hgen t x)
  have hF : Measurable F := Measurable.of_eval fun t ↦
    (measurable_regionalValuesPhysicalProfile μ hC hAlg.univ_mem hgen).comp
      (measurable_regionalAlgebraObservation μ hgen t)
  refine ⟨F,hF,?_⟩
  intro t D hD
  let C' := generateSetAlgebra (insert D C)
  have hC'count : C'.Countable := countable_generateSetAlgebra (hc.insert D)
  let _ : Countable C' := hC'count.to_subtype
  have hAlg' : IsSetAlgebra C' := isSetAlgebra_generateSetAlgebra
  let hC' := hAlg'.isSetRing
  have hsub : C ⊆ C' := (Set.subset_insert D C).trans self_subset_generateSetAlgebra
  have hD' : D ∈ C' := self_subset_generateSetAlgebra (Set.mem_insert D C)
  have hgen' : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C' := by
    apply le_antisymm
    · rw [hgen]
      exact MeasurableSpace.generateFrom_mono hsub
    · change MeasurableSpace.generateFrom (generateSetAlgebra (insert D C)) ≤ _
      rw [generateFrom_generateSetAlgebra_eq]
      apply MeasurableSpace.generateFrom_le
      intro A hA
      rcases Set.mem_insert_iff.mp hA with he | he
      · exact he ▸ hD
      · exact hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom he
  filter_upwards [physicalAllRegional_ae_validRegionalValues μ hC hgen ν hν p hQ t,
    physicalAllRegional_ae_validRegionalValues μ hC' hgen' ν hν p hQ t] with x hx hx'
  let η := regionalValuesSubmeasure μ hC hAlg.univ_mem hgen (regionalAlgebraObservation μ hgen t x)
  let η' := regionalValuesSubmeasure μ hC' hAlg'.univ_mem hgen' (regionalAlgebraObservation μ hgen' t x)
  have hη : η ≤ μ := regionalValuesSubmeasure_le μ hC hAlg.univ_mem hgen _
  let _ : IsFiniteMeasure η := ⟨(hη Set.univ).trans_lt (measure_lt_top μ _)⟩
  have heq (A : Set X) (hA : A ∈ C) : η A = η' A := by
    change regionalValuesSubmeasure μ hC hAlg.univ_mem hgen (regionalAlgebraObservation μ hgen t x) A =
      regionalValuesSubmeasure μ hC' hAlg'.univ_mem hgen' (regionalAlgebraObservation μ hgen' t x) A
    have h1 := regionalValuesSubmeasure_apply μ hC hAlg.univ_mem hgen
      (regionalAlgebraObservation μ hgen t x) hx ⟨A,hA⟩
    have h2 := regionalValuesSubmeasure_apply μ hC' hAlg'.univ_mem hgen'
      (regionalAlgebraObservation μ hgen' t x) hx' ⟨A,hsub hA⟩
    exact h1.trans h2.symm
  have he : η = η' := ext_of_generate_finite C hgen hC.isSetSemiring.isPiSystem heq
    (heq Set.univ hAlg.univ_mem)
  change (physicalRegionalMass μ (physicalProfileOfSubmeasure μ η hη) D).toReal = _
  rw [physicalRegionalMass_ofSubmeasure μ η hη D hD, he]
  have h := regionalValuesSubmeasure_apply μ hC' hAlg'.univ_mem hgen'
    (regionalAlgebraObservation μ hgen' t x) hx' ⟨D,hD'⟩
  change η' D = ENNReal.ofReal (x (t,⟨D,hD⟩) : ℝ) at h
  rw [h, ENNReal.toReal_ofReal (x (t,⟨D,hD⟩)).property.1]

theorem exists_physicalIntrinsic_cylindricalLimit
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    ∃ L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ),
      ∀ J : Finset (RegionalObservation X),
        Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n)
          (physicalProfileOfDensity μ p hp hp01) J) atTop
          (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
            (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))) := by
  obtain ⟨Q,hQ,_⟩ := exists_physicalAllRegional_cylindricalLimit μ ν hν R hR hhit p hp hp01
  obtain ⟨F,hF,hproj⟩ := physicalAllRegional_exists_intrinsicPath μ ν hν
    (physicalProfileOfDensity μ p hp hp01) hQ
  refine ⟨Q.map F,?_⟩
  intro J
  let g := physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
    (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)
  have hg : Measurable g := measurable_physicalRegionalCubeReadout μ _ _ _
  have he : (Q.map F).map g = Q.map J.restrict := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hg hF]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr (fun j : J ↦ hproj j.1.1 j.1.2.1 j.1.2.2)] with x hx
    funext j
    apply Subtype.ext
    exact hx j
  change Tendsto _ atTop (𝓝 ((Q.map F).map g))
  rw [he]
  exact hQ J

end Rhone.Probability.SpatialLambda
