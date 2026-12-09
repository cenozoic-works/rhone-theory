/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumIntrinsicUniqueness
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumTorusInfinite

/-! # Starting profile and torus specialization of the intrinsic limit -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [Nonempty (EventSpec X)]

theorem physicalIntrinsic_cylindricalLimit_initial
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0) (p : PhysicalProfile μ)
    {L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hL : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2))))) :
    (L : Measure (ℝ≥0 → PhysicalProfile μ)).map (fun ω ↦ ω 0) = Measure.dirac p := by
  classical
  have hadd (D : Set X) (hD : MeasurableSet D) :
      ∀ᵐ ω ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)),
        physicalRegionalMass μ (ω 0) D = physicalRegionalMass μ p D := by
    let j : RegionalObservation X := (0,⟨D,hD⟩)
    let J : Finset (RegionalObservation X) := {j}
    let i : J := ⟨j,Finset.mem_singleton_self j⟩
    let g := physicalRegionalCubeReadout μ (fun k : J ↦ k.1.1)
      (fun k : J ↦ k.1.2.1) (fun k : J ↦ k.1.2.2)
    have hg : Measurable g := measurable_physicalRegionalCubeReadout μ _ _ _
    let G : PhysicalProfile μ → PhysicalRegionalCube J X μ := fun p' ↦ g (fun _ ↦ p')
    have hG : Measurable G := hg.comp (Measurable.of_eval fun _ ↦ measurable_id)
    have hsplit : g = G ∘ fun ω ↦ ω 0 := by
      funext ω k
      have hk : k.1 = j := Finset.mem_singleton.mp k.2
      apply Subtype.ext
      change (physicalRegionalMass μ (ω k.1.1) k.1.2.1).toReal =
        (physicalRegionalMass μ (ω 0) k.1.2.1).toReal
      rw [congrArg Prod.fst hk]
    let U : ProbabilityMeasure (PhysicalRegionalCube J X μ) := ⟨Measure.dirac (G p),inferInstance⟩
    have he : ∀ᶠ n in atTop,
        physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J = U := by
      filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
      apply ProbabilityMeasure.toMeasure_injective
      unfold physicalNamedRegionalGrid
      rw [physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn]
      change (physicalCoordinateLaw μ _ p _).map g = Measure.dirac (G p)
      rw [hsplit, ← Measure.map_map hG (measurable_pi_apply 0), physicalCoordinateLaw_initial μ _ p hn,
        Measure.map_dirac' hG]
    have hEq : L.map g = U := tendsto_nhds_unique (hL J) (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))
    have hEq' : (L : Measure (ℝ≥0 → PhysicalProfile μ)).map g = Measure.dirac (G p) :=
      congrArg (fun M : ProbabilityMeasure (PhysicalRegionalCube J X μ) ↦
        (M : Measure (PhysicalRegionalCube J X μ))) hEq
    have hAE : ∀ᵐ ω ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)), g ω = G p := by
      have hcomp : MeasurableSet ({G p} : Set (PhysicalRegionalCube J X μ))ᶜ :=
        (measurableSet_singleton (G p)).compl
      have hzero : (L : Measure (ℝ≥0 → PhysicalProfile μ)) (g ⁻¹' ({G p}ᶜ)) = 0 := by
        rw [← Measure.map_apply hg hcomp, hEq', Measure.dirac_apply' _ hcomp]
        simp
      exact ae_iff.mpr hzero
    filter_upwards [hAE] with ω hω
    have hh := congrArg (fun u : PhysicalRegionalCube J X μ ↦ (u i : ℝ)) hω
    change (physicalRegionalMass μ (ω 0) D).toReal = (physicalRegionalMass μ p D).toReal at hh
    have hev := congrArg ENNReal.ofReal hh
    have hfin (q : PhysicalProfile μ) : physicalRegionalMass μ q D ≠ ∞ :=
      (lt_of_le_of_lt (physicalRegionalMass_le μ q D hD) (measure_lt_top μ D)).ne
    rw [ENNReal.ofReal_toReal (hfin (ω 0)), ENNReal.ofReal_toReal (hfin p)] at hev
    exact hev
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have hc : C.Countable := countable_generateSetAlgebra
    (MeasurableSpace.countable_countableGeneratingSet (α := X))
  let _ : Countable C := hc.to_subtype
  have hAlg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    rw [show C = generateSetAlgebra (MeasurableSpace.countableGeneratingSet X) from rfl,
      generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have htime : ∀ᵐ ω ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)), ω 0 = p := by
    have hm (A : C) : ∀ᵐ ω ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)),
        physicalRegionalMass μ (ω 0) A.1 = physicalRegionalMass μ p A.1 :=
      hadd A.1 (hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.2)
    filter_upwards [ae_all_iff.mpr hm] with ω hω
    exact physicalProfile_eq_of_generatingRegionalMass μ hAlg.isSetRing hAlg.univ_mem hgen
      (ω 0) p (fun A hA ↦ hω ⟨A,hA⟩)
  rw [Measure.map_congr htime, Measure.map_const, measure_univ, one_smul]

omit [Nonempty (EventSpec X)] in
theorem existsUnique_torusIntrinsic_cylindricalLimit
    (d : ℕ) (T : ℝ) [Fact (0 < T)]
    (marks : Measure (Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1)) [SigmaFinite marks] (hm : marks ≠ 0)
    (himpact : (∫⁻ q, ENNReal.ofReal q.2.val * torusCenterLaw d T (Metric.ball 0 q.1.val) ∂marks) < ∞)
    (p : PhysicalProfile (torusHaar d T)) :
    ∃! L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile (torusHaar d T)),
      ∀ J : Finset (RegionalObservation (Torus d T)),
        Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid (torusHaar d T)
          (finiteSpatialIntensityRestriction (torusEventLaw d T marks) n) p J) atTop
          (𝓝 (L.map (physicalRegionalCubeReadout (torusHaar d T) (fun j : J ↦ j.1.1)
            (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))) := by
  have hν : torusEventLaw d T marks ≠ 0 := by
    intro h
    apply hm
    apply Measure.measure_univ_eq_zero.mp
    have hu : torusEventLaw d T marks Set.univ = marks Set.univ := by
      have he : (Set.univ : Set (EventSpec (Torus d T))) = Set.univ ×ˢ Set.univ :=
        Set.univ_prod_univ.symm
      rw [he, torusEventLaw, Measure.prod_prod, measure_univ, one_mul]
    rw [← hu, h]
    simp
  exact existsUnique_physicalIntrinsic_cylindricalLimit_fromProfile (torusHaar d T)
    (torusEventLaw d T marks) hν _ himpact (fun x ↦ (lintegral_hit_torusEventLaw d T marks x).le) p

end Rhone.Probability.SpatialLambda
