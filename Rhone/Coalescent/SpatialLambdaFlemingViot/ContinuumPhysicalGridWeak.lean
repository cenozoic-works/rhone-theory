/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumPhysicalGridCauchy
public import Rhone.Probability.WeakConvergence.CouplingProkhorov
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak finite-dimensional limits of the physical spatial clocks -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain Rhone.Probability Filter Finset
open scoped NNReal ENNReal BigOperators Topology

namespace Rhone.Probability.SpatialLambda

variable {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

abbrev PhysicalRegionalCube (I X : Type*) [MeasurableSpace X] (μ : Measure X) :=
  I → Set.Icc (0 : ℝ) (μ Set.univ).toReal

noncomputable def physicalRegionalCubeReadout (t : I → ℝ≥0) (D : I → Set X)
    (hD : ∀ i, MeasurableSet (D i)) (ω : ℝ≥0 → PhysicalProfile μ) : PhysicalRegionalCube I X μ :=
  fun i ↦ ⟨(physicalRegionalMass μ (ω (t i)) (D i)).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_mono (measure_ne_top μ _)
      ((physicalRegionalMass_le μ (ω (t i)) (D i) (hD i)).trans (measure_mono (Set.subset_univ _)))⟩

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype I] [IsOpenPosMeasure μ] in
theorem measurable_physicalRegionalCubeReadout (t : I → ℝ≥0) (D : I → Set X)
    (hD : ∀ i, MeasurableSet (D i)) : Measurable (physicalRegionalCubeReadout μ t D hD) :=
  Measurable.of_eval fun i ↦
    (((measurable_physicalRegionalMass μ (D i) (hD i)).ennreal_toReal).comp
      (measurable_pi_apply (t i))).subtype_mk

noncomputable def physicalRegionalCubeLaw [Nonempty (EventSpec X)] (Q : FiniteMeasure (EventSpec X))
    (p : PhysicalProfile μ) (t : I → ℝ≥0) (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    ProbabilityMeasure (PhysicalRegionalCube I X μ) :=
  if hr : 0 < Q.mass then
    let L := physicalCoordinateLaw μ (Q.normalize : Measure (EventSpec X)) p Q.mass
    let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ _ p hr
    ⟨L.map (physicalRegionalCubeReadout μ t D hD),
      (Measure.isProbabilityMeasure_map_iff (μ := L)
        (measurable_physicalRegionalCubeReadout μ t D hD).aemeasurable).mpr inferInstance⟩
  else ⟨Measure.dirac (physicalRegionalCubeReadout μ t D hD (fun _ ↦ p)), inferInstance⟩

omit [Fintype I] in
theorem physicalRegionalCubeLaw_pos [Nonempty (EventSpec X)] (Q : FiniteMeasure (EventSpec X))
    (p : PhysicalProfile μ) (t : I → ℝ≥0) (D : I → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hr : 0 < Q.mass) :
    (physicalRegionalCubeLaw μ Q p t D hD : Measure (PhysicalRegionalCube I X μ)) =
      (physicalCoordinateLaw μ (Q.normalize : Measure (EventSpec X)) p Q.mass).map
        (physicalRegionalCubeReadout μ t D hD) := by
  simp [physicalRegionalCubeLaw, hr]

theorem eventually_physicalRegionalCubeLaw_prokhorov [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m →
      let N := finiteSpatialIntensityRestriction ν n
      let M := finiteSpatialIntensityRestriction ν m
      0 < N.mass → 0 < M.mass →
      ∀ (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
        (t : I → ℝ≥0), (∀ i, t i ≤ T) →
        ∀ (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)),
          let init := physicalProfileOfDensity μ p hp hp01
          levyProkhorovEDist
            (physicalRegionalCubeLaw μ N init t D hD : Measure (PhysicalRegionalCube I X μ))
            (physicalRegionalCubeLaw μ M init t D hD : Measure (PhysicalRegionalCube I X μ)) ≤ ENNReal.ofReal ε := by
  let δ := (ε * ε) / ((Fintype.card I : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_coupledTraceClockLaw_exhaustion_distance_lt μ ν R hR hhit T δ hδ]
    with n hn
  intro m hnm N M hnN hmM p hp h01 t ht D hD init
  let E := spanningSets ν n
  have hE : MeasurableSet E := measurableSet_spanningSets ν n
  let v := (M.normalize : Measure (EventSpec X))
  let L := (coupledTraceProcess μ v E hE p p hp hp h01 h01).exponentialClockPathLaw
    (emptyCoupledTrace X) M.mass
  let _ : IsProbabilityMeasure L :=
    exists_coupledTraceClockLaw μ v E hE p p hp hp h01 h01 M.mass hmM
  let left := fun (ω : ℝ≥0 → CoupledTraceState X) u ↦ encodeCoupledLeft μ p hp h01 (ω u)
  let right := fun (ω : ℝ≥0 → CoupledTraceState X) u ↦ encodeCoupledRight μ p hp h01 (ω u)
  have hleft : Measurable left := Measurable.of_eval fun u ↦
    (measurable_encodeCoupledLeft μ p hp h01).comp (measurable_pi_apply u)
  have hright : Measurable right := Measurable.of_eval fun u ↦
    (measurable_encodeCoupledRight μ p hp h01).comp (measurable_pi_apply u)
  let Q := retainedPhysicalEventMeasure v E
  obtain ⟨hrate, hnmark⟩ := retained_finiteSpatialIntensityRestriction_normalize ν hnm hnN
  have hQ : 0 < Q.mass := by
    by_contra! h
    have hz : Q.mass = 0 := le_antisymm h bot_le
    have hh : M.mass * Q.mass = N.mass := hrate
    rw [hz, mul_zero] at hh
    exact hnN.ne' hh.symm
  have hNl : L.map left = physicalCoordinateLaw μ (N.normalize : Measure (EventSpec X)) init N.mass := by
    have h := coupledTraceClockLaw_encodeLeft_path μ v E hE p p hp hp h01 h01 M.mass hmM hQ
    change L.map left = physicalCoordinateLaw μ (Q.normalize : Measure (EventSpec X)) init
      (M.mass * Q.mass) at h
    rw [hrate] at h
    have hNorm : Q.normalize = N.normalize := Subtype.ext hnmark
    exact h.trans (congrArg (fun U : ProbabilityMeasure (EventSpec X) ↦
      physicalCoordinateLaw μ (U : Measure (EventSpec X)) init N.mass) hNorm)
  have hMr : L.map right = physicalCoordinateLaw μ (M.normalize : Measure (EventSpec X)) init M.mass :=
    coupledTraceClockLaw_encodeRight_path μ v E hE p p hp hp h01 h01 M.mass hmM
  let f := physicalRegionalCubeReadout μ t D hD
  have hf : Measurable f := measurable_physicalRegionalCubeReadout μ t D hD
  let d (i : I) (ω : ℝ≥0 → CoupledTraceState X) := coupledTraceDistance μ p p (ω (t i))
  have hdn (i : I) (ω : ℝ≥0 → CoupledTraceState X) : 0 ≤ d i ω :=
    (coupledTraceDistance_bounds μ p p hp hp h01 h01 (ω (t i))).1
  have hdi (i : I) : Integrable (d i) L :=
    Integrable.of_bound ((measurable_coupledTraceDistance μ p p hp hp).comp
      (measurable_pi_apply (t i))).aestronglyMeasurable (μ Set.univ).toReal
      (Eventually.of_forall fun ω ↦ by
        have hh := coupledTraceDistance_bounds μ p p hp hp h01 h01 (ω (t i))
        rw [Real.norm_of_nonneg hh.1]
        exact hh.2)
  have hpoint (ω : ℝ≥0 → CoupledTraceState X) : dist (f (left ω)) (f (right ω)) ≤ ∑ i, d i ω := by
    apply (dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ hdn i ω)).mpr
    intro i
    refine (le_trans ?_ (single_le_sum (fun j _ ↦ hdn j ω) (mem_univ i)))
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(physicalRegionalMass μ (encodeCoupledLeft μ p hp h01 (ω (t i))) (D i)).toReal -
      (physicalRegionalMass μ (encodeCoupledRight μ p hp h01 (ω (t i))) (D i)).toReal| ≤
      coupledTraceDistance μ p p (ω (t i))
    generalize hs : ω (t i) = y
    obtain ⟨k,h⟩ := y
    exact abs_regionalMass_ofDensity_sub_le μ (traceProfile p k h.1) (traceProfile p k h.2)
      (measurable_traceProfile_fixed p hp k h.1) (measurable_traceProfile_fixed p hp k h.2)
      (traceProfile_mem p h01 k h.1) (traceProfile_mem p h01 k h.2) (D i) (hD i)
  rw [physicalRegionalCubeLaw_pos μ N init t D hD hnN,
    physicalRegionalCubeLaw_pos μ M init t D hD hmM,
    ← hNl, ← hMr, Measure.map_map hf hleft, Measure.map_map hf hright]
  apply levyProkhorovEDist_map_le_of_lintegral_edist L (hf.comp hleft) (hf.comp hright)
    (ENNReal.ofReal_pos.mpr hε)
  have hB : (∫ ω, ∑ i, d i ω ∂L) ≤ ε * ε := by
    rw [integral_finsetSum univ (fun i _ ↦ hdi i)]
    calc
      _ ≤ ∑ _i : I, δ := Finset.sum_le_sum fun i _ ↦ le_of_lt (hn m p hp h01 (t i) (ht i) hmM)
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, δ]
        have hpos : (0 : ℝ) < ↑(Fintype.card I) + 1 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hpos]
        nlinarith
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ i, d i ω) ∂L := lintegral_mono fun ω ↦ by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = ENNReal.ofReal (∫ ω, ∑ i, d i ω ∂L) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum univ (fun i _ ↦ hdi i))
        (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦ hdn i ω)).symm
    _ ≤ _ := by rw [← ENNReal.ofReal_mul hε.le]; exact ENNReal.ofReal_le_ofReal hB

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype I]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
theorem eventually_positive_finiteSpatialIntensityRestriction
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0) :
    ∀ᶠ n in atTop, 0 < (finiteSpatialIntensityRestriction ν n).mass := by
  have hn : ∃ n : ℕ, 0 < ν (spanningSets ν n) := by
    by_contra! h
    have hz : ν (⋃ n : ℕ, spanningSets ν n) = 0 :=
      measure_iUnion_null_iff.mpr fun n ↦ le_antisymm (h n) bot_le
    rw [iUnion_spanningSets, Measure.measure_univ_eq_zero] at hz
    exact hν hz
  obtain ⟨n, hn⟩ := hn
  filter_upwards [eventually_ge_atTop n] with m hm
  apply ENNReal.coe_pos.mp
  rw [FiniteMeasure.ennreal_mass]
  change 0 < (ν.restrict (spanningSets ν m)) Set.univ
  rw [Measure.restrict_apply_univ]
  exact hn.trans_le (measure_mono (spanningSets_mono hm))

theorem exists_physicalRegionalCubeLaw_weakLimit [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (T : ℝ≥0) (t : I → ℝ≥0) (ht : ∀ i, t i ≤ T)
    (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    ∃! Q : ProbabilityMeasure (PhysicalRegionalCube I X μ),
      Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        (physicalProfileOfDensity μ p hp hp01) t D hD) atTop (𝓝 Q) := by
  let F (n : ℕ) := physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
    (physicalProfileOfDensity μ p hp hp01) t D hD
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := PhysicalRegionalCube I X μ)
  let G (n : ℕ) := e (F n)
  let _ : CompactSpace (LevyProkhorov (ProbabilityMeasure (PhysicalRegionalCube I X μ))) :=
    ⟨by rw [← e.surjective.range_eq]; exact isCompact_range e.continuous⟩
  have hc : CauchySeq G := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by positivity
    have hgood := (eventually_physicalRegionalCubeLaw_prokhorov μ (I := I)
      ν R hR hhit T (ε/2) hhalf).and (eventually_positive_finiteSpatialIntensityRestriction ν hν)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hN', hNpos⟩ := hN N le_rfl
    have hnpos := (hN n hn).2
    have hd := hN' n hn hNpos hnpos p hp hp01 t ht D hD
    have hd' : dist (G N) (G n) ≤ ε/2 := by
      rw [LevyProkhorov.dist_probabilityMeasure_def]
      exact ENNReal.toReal_le_of_le_ofReal hhalf.le hd
    rw [dist_comm]
    exact hd'.trans_lt (by linarith)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have htend : Tendsto F atTop (𝓝 (e.symm v)) := by
    simpa [G, Function.comp_def] using ((e.symm.continuous.tendsto v).comp hv)
  exact ⟨e.symm v, htend, fun w hw ↦ tendsto_nhds_unique hw htend⟩

variable {J : Type*} [Fintype J]

def selectPhysicalRegionalCube (g : I → J) (x : PhysicalRegionalCube J X μ) :
    PhysicalRegionalCube I X μ := x ∘ g

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype I]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [Fintype J] in
theorem continuous_selectPhysicalRegionalCube (g : I → J) :
    Continuous (selectPhysicalRegionalCube μ g) :=
  continuous_pi fun i ↦ continuous_apply (g i)

theorem physicalRegionalCubeLaw_weakLimits_select [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (p : PhysicalProfile μ) (t : J → ℝ≥0) (D : J → Set X) (hD : ∀ j, MeasurableSet (D j))
    (g : I → J) {Q : ProbabilityMeasure (PhysicalRegionalCube J X μ)}
    {Q' : ProbabilityMeasure (PhysicalRegionalCube I X μ)}
    (hQ : Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        p t D hD) atTop (𝓝 Q))
    (hQ' : Tendsto (fun n : ℕ ↦ physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
        p (t ∘ g) (D ∘ g) (fun i ↦ hD (g i))) atTop (𝓝 Q')) :
    Q.map (selectPhysicalRegionalCube μ g) = Q' := by
  have hselect := continuous_selectPhysicalRegionalCube μ g
  have hT := (ProbabilityMeasure.continuous_map hselect).continuousAt.tendsto.comp hQ
  have hev : ∀ᶠ n in atTop,
      (physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n) p t D hD).map
          (selectPhysicalRegionalCube μ g) =
        physicalRegionalCubeLaw μ (finiteSpatialIntensityRestriction ν n)
          p (t ∘ g) (D ∘ g) (fun i ↦ hD (g i)) := by
    filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn,
      physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn,
      Measure.map_map hselect.measurable (measurable_physicalRegionalCubeReadout μ t D hD)]
    rfl
  exact tendsto_nhds_unique (hT.congr' hev) hQ'

end Rhone.Probability.SpatialLambda
