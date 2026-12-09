/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumPhysicalRegionalSequence
public import Rhone.Probability.ProcessConstruction.CountableProjectiveExtension

/-! # A cylindrical law of all time-and-region SLFV observations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.Probability Filter
open scoped NNReal ENNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

abbrev RegionalObservation (X : Type*) [MeasurableSpace X] :=
  ℝ≥0 × {D : Set X // MeasurableSet D}

instance regionalObservation_nonempty : Nonempty (RegionalObservation X) :=
  ⟨(0,⟨∅, MeasurableSet.empty⟩)⟩

noncomputable def physicalNamedRegionalGrid [Nonempty (EventSpec X)]
    (Q : FiniteMeasure (EventSpec X)) (p : PhysicalProfile μ)
    (J : Finset (RegionalObservation X)) :
    ProbabilityMeasure (PhysicalRegionalCube J X μ) :=
  physicalRegionalCubeLaw μ Q p (fun j : J ↦ j.1.1) (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)

private theorem physicalNamedRegionalGrid_restrict [Nonempty (EventSpec X)]
    (Q : FiniteMeasure (EventSpec X)) (p : PhysicalProfile μ)
    {I J : Finset (RegionalObservation X)} (hIJ : I ⊆ J) (hQ : 0 < Q.mass) :
    (physicalNamedRegionalGrid μ Q p J).map (fun x (i : I) ↦ x ⟨i.1,hIJ i.2⟩) =
      physicalNamedRegionalGrid μ Q p I := by
  have hc : Continuous (fun (x : PhysicalRegionalCube J X μ) (i : I) ↦ x ⟨i.1,hIJ i.2⟩) :=
    continuous_pi fun i ↦ continuous_apply (⟨i.1,hIJ i.2⟩ : J)
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  unfold physicalNamedRegionalGrid
  rw [physicalRegionalCubeLaw_pos μ _ _ _ _ _ hQ, physicalRegionalCubeLaw_pos μ _ _ _ _ _ hQ,
    Measure.map_map hc.measurable (measurable_physicalRegionalCubeReadout μ _ _ _)]
  rfl

theorem exists_physicalAllRegional_cylindricalLimit [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    ∃! L : ProbabilityMeasure (PhysicalRegionalCube (RegionalObservation X) X μ),
      ∀ J : Finset (RegionalObservation X), Tendsto
        (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n)
          (physicalProfileOfDensity μ p hp hp01) J) atTop (𝓝 (L.map J.restrict)) := by
  classical
  let S := Set.Icc (0 : ℝ) (μ Set.univ).toReal
  let _ : Nonempty S := ⟨⟨0, le_rfl, ENNReal.toReal_nonneg⟩⟩
  let p0 := physicalProfileOfDensity μ p hp hp01
  let F (J : Finset (RegionalObservation X)) (n : ℕ) :=
    physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p0 J
  have hEx (J : Finset (RegionalObservation X)) :
      ∃ Q : ProbabilityMeasure (PhysicalRegionalCube J X μ), Tendsto (F J) atTop (𝓝 Q) := by
    let T := J.sup Prod.fst
    have ht (j : J) : j.1.1 ≤ T := Finset.le_sup j.2
    obtain ⟨Q,hQ,_⟩ := exists_physicalRegionalCubeLaw_weakLimit μ ν hν R hR hhit p hp hp01
      T (fun j : J ↦ j.1.1) ht (fun j ↦ j.1.2.1) (fun j ↦ j.1.2.2)
    exact ⟨Q,hQ⟩
  choose P hP using hEx
  let M (J : Finset (RegionalObservation X)) : Measure (J → S) := (P J).toMeasure
  let _ (J : Finset (RegionalObservation X)) : IsProbabilityMeasure (M J) :=
    (P J).property
  have hProj : IsProjectiveMeasureFamily (α := fun _ : RegionalObservation X ↦ S) M := by
    intro J I hIJ
    let f : (J → S) → (I → S) := fun x i ↦ x ⟨i.1,hIJ i.2⟩
    have hc : Continuous f := continuous_pi fun i ↦ continuous_apply (⟨i.1,hIJ i.2⟩ : J)
    have hMap := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp (hP J)
    have hE : ∀ᶠ n in atTop, (F J n).map f = F I n := by
      filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
      exact physicalNamedRegionalGrid_restrict μ _ _ hIJ hn
    exact congrArg (fun N : ProbabilityMeasure (I → S) ↦ (N : Measure (I → S)))
      (tendsto_nhds_unique (hMap.congr' hE) (hP I)).symm
  have hseq (e : ℕ → RegionalObservation X) :
      ∃ L : Measure (ℕ → S), ∀ (J : Finset (RegionalObservation X)) (j : J → ℕ),
        (∀ i, e (j i) = i.1) → L.map (fun x i ↦ x (j i)) = M J := by
    let t : ℕ → ℝ≥0 := fun k ↦ (e k).1
    let D : ℕ → Set X := fun k ↦ (e k).2.1
    have hD (k : ℕ) : MeasurableSet (D k) := (e k).2.2
    obtain ⟨Q,hQ,_⟩ := exists_physicalRegionalSequence_weakLimit μ ν hν R hR hhit p hp hp01 t D hD
    refine ⟨(Q : Measure (ℕ → S)), ?_⟩
    intro J j hj
    let f : (ℕ → S) → (J → S) := fun x i ↦ x (j i)
    have hc : Continuous f := continuous_pi fun i ↦ continuous_apply (j i)
    have hMap := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp hQ
    have hE : ∀ᶠ n in atTop,
       (physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n) p0 t D hD).map f = F J n := by
      filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn]
      change _ = (physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p0 J :
        Measure (J → S))
      rw [physicalNamedRegionalGrid, physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn,
        Measure.map_map hc.measurable (measurable_physicalRegionalCubeReadout μ t D hD)]
      congr 1
      funext ω i
      apply Subtype.ext
      change (physicalRegionalMass μ (ω ((e (j i)).1)) ((e (j i)).2.1)).toReal =
        (physicalRegionalMass μ (ω i.1.1) i.1.2.1).toReal
      rw [hj i]
    exact congrArg (fun N : ProbabilityMeasure (J → S) ↦ (N : Measure (J → S)))
      (tendsto_nhds_unique (hMap.congr' hE) (hP J))
  obtain ⟨L,hL,huniq⟩ := exists_projectiveLimit_of_sequenceLaws M hProj hseq
  let A : ProbabilityMeasure (PhysicalRegionalCube (RegionalObservation X) X μ) :=
    ⟨L, hL.isProbabilityMeasure⟩
  have hA (J : Finset (RegionalObservation X)) : A.map J.restrict = P J :=
    ProbabilityMeasure.toMeasure_injective (hL J)
  refine ⟨A, fun J ↦ hA J ▸ hP J, ?_⟩
  intro B hB
  apply ProbabilityMeasure.toMeasure_injective
  have hB' : IsProjectiveLimit (α := fun _ : RegionalObservation X ↦ S) (B : Measure _) M := by
    intro J
    exact congrArg (fun N : ProbabilityMeasure (J → S) ↦ (N : Measure (J → S)))
      (tendsto_nhds_unique (hB J) (hP J))
  exact huniq _ hB'

end Rhone.Probability.SpatialLambda
