/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumPhysicalGridWeak
public import Mathlib.MeasureTheory.Constructions.Projective

/-! # Weak limit on a countable collection of spatial regional observations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem continuous_regional_restrict (J : Finset ℕ) :
    Continuous (J.restrict : PhysicalRegionalCube ℕ X μ → PhysicalRegionalCube J X μ) :=
  continuous_pi fun i ↦ continuous_apply i.1

private theorem physicalRegionalCubeLaw_map_restrict [Nonempty (EventSpec X)]
    (Q : FiniteMeasure (EventSpec X)) (p : PhysicalProfile μ)
    (t : ℕ → ℝ≥0) (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i)) (J : Finset ℕ)
    (hQ : 0 < Q.mass) :
    (physicalRegionalCubeLaw μ Q p t D hD).map J.restrict =
      physicalRegionalCubeLaw μ Q p (t ∘ Subtype.val) (D ∘ Subtype.val) (fun i : J ↦ hD i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  have hc := (continuous_regional_restrict μ J).measurable
  rw [physicalRegionalCubeLaw_pos μ Q _ _ _ _ hQ, physicalRegionalCubeLaw_pos μ Q _ _ _ _ hQ,
    Measure.map_map hc (measurable_physicalRegionalCubeReadout μ t D hD)]
  rfl

theorem exists_physicalRegionalSequence_weakLimit [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (t : ℕ → ℝ≥0) (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    ∃! Q : ProbabilityMeasure (PhysicalRegionalCube ℕ X μ),
      Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        (physicalProfileOfDensity μ p hp hp01) t D hD) atTop (𝓝 Q) := by
  let F (n : ℕ) := physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
    (physicalProfileOfDensity μ p hp hp01) t D hD
  let G (P : ProbabilityMeasure (PhysicalRegionalCube ℕ X μ)) (J : Finset ℕ) :
      ProbabilityMeasure (PhysicalRegionalCube J X μ) := P.map J.restrict
  have hGc : Continuous G :=
    continuous_pi fun J ↦ ProbabilityMeasure.continuous_map (continuous_regional_restrict μ J)
  have hGi : Function.Injective G := by
    intro P Q hpq
    apply ProbabilityMeasure.toMeasure_injective
    let A (J : Finset ℕ) : Measure (PhysicalRegionalCube J X μ) :=
      (G P J : Measure (PhysicalRegionalCube J X μ))
    have hP : IsProjectiveLimit (P : Measure (PhysicalRegionalCube ℕ X μ)) A := fun _ ↦ rfl
    have hQ : IsProjectiveLimit (Q : Measure (PhysicalRegionalCube ℕ X μ)) A := by
      intro J
      exact congrArg (fun M : ProbabilityMeasure (PhysicalRegionalCube J X μ) ↦
        (M : Measure (PhysicalRegionalCube J X μ))) (congrFun hpq J).symm
    let _ (J : Finset ℕ) : IsFiniteMeasure (A J) := inferInstanceAs (IsFiniteMeasure (G P J).toMeasure)
    exact hP.unique hQ
  have hLim (J : Finset ℕ) : ∃ L : ProbabilityMeasure (PhysicalRegionalCube J X μ),
      Tendsto (fun n ↦ G (F n) J) atTop (𝓝 L) := by
    let T : ℝ≥0 := J.sup t
    have ht (i : J) : t i ≤ T := Finset.le_sup i.2
    obtain ⟨L, hL, _⟩ := exists_physicalRegionalCubeLaw_weakLimit μ ν hν R hR hhit p hp hp01
      T (t ∘ Subtype.val) ht (D ∘ Subtype.val) (fun i : J ↦ hD i)
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
    exact (physicalRegionalCubeLaw_map_restrict μ _ _ t D hD J hn).symm
  choose C hC using hLim
  have hembed := hGc.isClosedEmbedding hGi
  have hl : Tendsto (G ∘ F) atTop (𝓝 C) := tendsto_pi_nhds.mpr hC
  have hr : C ∈ Set.range G := hembed.isClosed_range.mem_of_tendsto hl
    (Eventually.of_forall fun n ↦ Set.mem_range_self (F n))
  obtain ⟨Q,hQ⟩ := hr
  have htend : Tendsto F atTop (𝓝 Q) := hembed.isEmbedding.tendsto_nhds_iff.mpr (hQ ▸ hl)
  exact ⟨Q, htend, fun P hP ↦ tendsto_nhds_unique hP htend⟩

theorem physicalRegionalSequence_weakLimit_closed [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) (t : ℕ → ℝ≥0) (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    {Q : ProbabilityMeasure (PhysicalRegionalCube ℕ X μ)}
    (hQ : Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        p t D hD) atTop (𝓝 Q))
    {C : Set (PhysicalRegionalCube ℕ X μ)} (hC : IsClosed C)
    (h : ∀ ω : ℝ≥0 → PhysicalProfile μ, physicalRegionalCubeReadout μ t D hD ω ∈ C) :
    ∀ᵐ x ∂(Q : Measure (PhysicalRegionalCube ℕ X μ)), x ∈ C := by
  have he : ∀ᶠ n in atTop,
      (physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n) p t D hD :
        Measure (PhysicalRegionalCube ℕ X μ)) C = 1 := by
    filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
    let V := finiteSpatialIntensityRestriction ν n
    let L := physicalCoordinateLaw μ (V.normalize : Measure (EventSpec X)) p V.mass
    let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ _ p hn
    rw [physicalRegionalCubeLaw_pos μ V p t D hD hn,
      Measure.map_apply (measurable_physicalRegionalCubeReadout μ t D hD) hC.measurableSet]
    have hs : (physicalRegionalCubeReadout μ t D hD) ⁻¹' C = Set.univ := Set.eq_univ_of_forall h
    rw [hs]
    exact measure_univ
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hC
  rw [Filter.limsup_congr he, Filter.limsup_const] at hl
  have hC' : (Q : Measure (PhysicalRegionalCube ℕ X μ)) C = 1 :=
    le_antisymm prob_le_one hl
  apply ae_iff.mpr
  change (Q : Measure (PhysicalRegionalCube ℕ X μ)) Cᶜ = 0
  rw [prob_compl_eq_one_sub hC.measurableSet, hC', tsub_self]

theorem physicalRegionalSequence_weakLimit_ae_dominated [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) (t : ℕ → ℝ≥0) (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    {Q : ProbabilityMeasure (PhysicalRegionalCube ℕ X μ)}
    (hQ : Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        p t D hD) atTop (𝓝 Q)) :
    ∀ᵐ x ∂(Q : Measure (PhysicalRegionalCube ℕ X μ)), ∀ i, (x i : ℝ) ≤ (μ (D i)).toReal := by
  let C := {x : PhysicalRegionalCube ℕ X μ | ∀ i, (x i : ℝ) ≤ (μ (D i)).toReal}
  have hC : IsClosed C := by
    have hset : C = ⋂ i : ℕ, {x : PhysicalRegionalCube ℕ X μ | (x i : ℝ) ≤ (μ (D i)).toReal} := by
      ext x
      simp [C]
    rw [hset]
    apply isClosed_iInter
    intro i
    exact isClosed_le
      (continuous_subtype_val.comp
        (continuous_apply i : Continuous (fun x : PhysicalRegionalCube ℕ X μ ↦ x i)))
      continuous_const
  apply physicalRegionalSequence_weakLimit_closed μ ν hν p t D hD hQ hC
  intro ω
  change ∀ i, (physicalRegionalMass μ (ω (t i)) (D i)).toReal ≤ (μ (D i)).toReal
  intro i
  exact ENNReal.toReal_mono (measure_ne_top μ _) (physicalRegionalMass_le μ _ (D i) (hD i))

theorem physicalRegionalSequence_weakLimit_ae_additive [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) (t : ℕ → ℝ≥0) (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    {Q : ProbabilityMeasure (PhysicalRegionalCube ℕ X μ)}
    (hQ : Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        p t D hD) atTop (𝓝 Q))
    (i j k : ℕ) (hij : t j = t i) (hik : t k = t i)
    (hdis : Disjoint (D i) (D j)) (hunion : D k = D i ∪ D j) :
    ∀ᵐ x ∂(Q : Measure (PhysicalRegionalCube ℕ X μ)), (x k : ℝ) = (x i : ℝ) + (x j : ℝ) := by
  let f (n : ℕ) (x : PhysicalRegionalCube ℕ X μ) : ℝ := x n
  have hc (n : ℕ) : Continuous (f n) := continuous_subtype_val.comp (continuous_apply n)
  apply physicalRegionalSequence_weakLimit_closed μ ν hν p t D hD hQ (C := {x | f k x = f i x + f j x})
  · exact isClosed_eq (hc k) ((hc i).add (hc j))
  · intro ω
    change (physicalRegionalMass μ (ω (t k)) (D k)).toReal =
      (physicalRegionalMass μ (ω (t i)) (D i)).toReal +
        (physicalRegionalMass μ (ω (t j)) (D j)).toReal
    rw [hik, hij, hunion, physicalRegionalMass, Set.union_prod, measure_union]
    · exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    · apply Set.disjoint_left.mpr
      intro q h₁ h₂
      exact Set.disjoint_left.mp hdis h₁.1 h₂.1
    · exact (hD j).prod (measurableSet_singleton true)

end Rhone.Probability.SpatialLambda
