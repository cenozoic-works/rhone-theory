/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumAffectedClockCompare
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumIntrinsicLimit
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumInfiniteDynkin
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumTraceProjection
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Physical finite-clock sampling moments -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.MarkovChain
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

private theorem lintegral_traceStep_encode
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (n : ℕ) (j : Trace X n) {F : PhysicalProfile μ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F (encodeTraceProfile μ p hp hp01 (n+1) k) ∂traceStep μ ν p n j) =
      ∫⁻ y, F y ∂physicalStep μ ν (encodeTraceProfile μ p hp hp01 n j) := by
  have hm : Measurable (fun k : Trace X (n+1) ↦ F (encodeTraceProfile μ p hp hp01 (n+1) k)) :=
    hF.comp (measurable_encodeTraceProfile μ p hp hp01 (n+1))
  rw [lintegral_traceStep μ ν p hp hp01 n j hm, physicalStep,
    Kernel.lintegral_comp _ _ _ hF, Kernel.lintegral_id_prod hF.lintegral_kernel _ _, Kernel.const_apply]
  apply lintegral_congr
  intro e
  change _ = ∫⁻ y, F y ∂physicalEventStep μ
    (physicalProfileOfDensity μ (traceProfile p n j) (measurable_traceProfile_fixed p hp n j)
      (traceProfile_mem p hp01 n j),e)
  rw [lintegral_physicalEventStep_ofDensity μ _ _ _ e hF]
  simp_rw [encodeTraceProfile_snoc]
  rfl

theorem map_forwardHistory_encode_eq_physicalStep_pow
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) :
    (forwardHistory μ ν p n).map (encodeTraceProfile μ p hp hp01 n) =
      (physicalStep μ ν ^ n) (physicalProfileOfDensity μ p hp hp01) := by
  induction n with
  | zero =>
    rw [forwardHistory, Measure.map_dirac' (measurable_encodeTraceProfile μ p hp hp01 0), pow_zero]
    rfl
  | succ n ih =>
    ext A hA
    let F : PhysicalProfile μ → ℝ≥0∞ := A.indicator 1
    have hF : Measurable F := measurable_const.indicator hA
    have hEnc := measurable_encodeTraceProfile μ p hp hp01 (n+1)
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, lintegral_map hF hEnc,
      forwardHistory, pow_succ']
    rw [Measure.lintegral_bind (f := fun a ↦ F (encodeTraceProfile μ p hp hp01 (n+1) a))
      (Kernel.aemeasurable _) (hF.comp hEnc).aemeasurable]
    simp_rw [lintegral_traceStep_encode μ ν p hp hp01 n _ hF]
    change _ = ∫⁻ y, F y ∂(physicalStep μ ν ∘ₖ (physicalStep μ ν ^ n))
      (physicalProfileOfDensity μ p hp hp01)
    rw [Kernel.lintegral_comp _ _ _ hF, ← ih,
      lintegral_map hF.lintegral_kernel (measurable_encodeTraceProfile μ p hp hp01 n)]

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def physicalRegionalMoment (D : L → Set X) (q : PhysicalProfile μ) : ℝ≥0∞ :=
  ∏ i, physicalRegionalMass μ q (D i)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]
  [IsOpenPosMeasure μ] [DecidableEq L] in
theorem measurable_physicalRegionalMoment (D : L → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    Measurable (physicalRegionalMoment μ D) :=
  Finset.measurable_prod _ (fun i _ ↦ measurable_physicalRegionalMass μ (D i) (hD i))

omit [BorelSpace X] [IsOpenPosMeasure μ] [DecidableEq L] in
private theorem regionalMoment_density_eq_lintegral
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (D : L → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    physicalRegionalMoment μ D (physicalProfileOfDensity μ p hp hp01) =
      ∫⁻ x : L → X, ENNReal.ofReal (∏ i, p (x i)) ∂(Measure.pi (fun i ↦ μ.restrict (D i))) := by
  let M := Measure.pi (fun i ↦ μ.restrict (D i))
  have hMeas : Measurable (fun x : L → X ↦ ∏ i, p (x i)) :=
    Finset.measurable_prod _ (fun i _ ↦ hp.comp (measurable_pi_apply i))
  have hnonneg (x : L → X) : 0 ≤ ∏ i, p (x i) :=
    Finset.prod_nonneg (fun _ _ ↦ (hp01 _).1)
  have hi : Integrable (fun x : L → X ↦ ∏ i, p (x i)) M := by
    refine Integrable.of_bound hMeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hnonneg x)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ (hp01 _).1) fun _ _ ↦ (hp01 _).2
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ ↦ integral_nonneg fun _ ↦ (hp01 _).1)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← physicalRegionalMass_ofDensity_toReal μ p hp hp01 (D i) (hD i)]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem physicalRegionalMoment_finite_events_dual
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (D : L → Set X) (hD : ∀ i, MeasurableSet (D i)) (n : ℕ) :
    (∫⁻ q, physicalRegionalMoment μ D q ∂(physicalStep μ ν ^ n)
        (physicalProfileOfDensity μ p hp hp01)) =
      ∫⁻ x : L → X, (∫⁻ a, ENNReal.ofReal (activeMoment p a) ∂ancestorAfter μ ν n (Finset.univ,x))
        ∂(Measure.pi (fun i ↦ μ.restrict (D i))) := by
  let F := physicalRegionalMoment μ D
  let M := Measure.pi (fun i ↦ μ.restrict (D i))
  let W := forwardHistory μ ν p n
  let : IsProbabilityMeasure W := forwardHistory_isProbability μ ν p hp hp01 n
  rw [← map_forwardHistory_encode_eq_physicalStep_pow μ ν p hp hp01 n,
    lintegral_map (measurable_physicalRegionalMoment μ D hD) (measurable_encodeTraceProfile μ p hp hp01 n)]
  let g (j : Trace X n) (x : L → X) := ENNReal.ofReal (∏ i, traceProfile p n j (x i))
  have he (j : Trace X n) : F (encodeTraceProfile μ p hp hp01 n j) = ∫⁻ x, g j x ∂M :=
    regionalMoment_density_eq_lintegral μ (traceProfile p n j)
      (measurable_traceProfile_fixed p hp n j) (traceProfile_mem p hp01 n j) D hD
  have hg : Measurable (Function.uncurry g) :=
    (Finset.measurable_prod _ (fun i _ ↦ (measurable_traceProfile p hp n).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).ennreal_ofReal
  change (∫⁻ j, F (encodeTraceProfile μ p hp hp01 n j) ∂W) = _
  simp_rw [he]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_congr
  intro x
  exact finite_trace_duality μ ν p hp hp01 n (Finset.univ,x)

theorem physicalRegionalMoment_finite_clock_dual
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (D : L → Set X) (hD : ∀ i, MeasurableSet (D i)) (r t : ℝ≥0) (hr : 0 < r) :
    (∫⁻ ω, physicalRegionalMoment μ D (ω t)
        ∂(physicalCoordinateLaw μ ν (physicalProfileOfDensity μ p hp hp01) r)) =
      ∫⁻ x : L → X, (∫⁻ a, ENNReal.ofReal (activeMoment p a) ∂ancestryAt μ ν (Finset.univ,x) r t)
        ∂(Measure.pi (fun i ↦ μ.restrict (D i))) := by
  let N := Measure.pi (fun i ↦ μ.restrict (D i))
  let q := physicalProfileOfDensity μ p hp hp01
  let F := physicalRegionalMoment μ D
  let G (a : AncestorState L X) := ENNReal.ofReal (activeMoment p a)
  have hF : Measurable F := measurable_physicalRegionalMoment μ D hD
  have hG : Measurable G := (measurable_activeMoment p hp).ennreal_ofReal
  have h := (physicalProcess μ ν).exponentialClockPathLaw_transition q hr 0 t
    (MeasurableSet.univ : MeasurableSet[kernelPathPast 0] Set.univ)
  simp only [zero_add, Measure.restrict_univ] at h
  change (physicalCoordinateLaw μ ν q r).map (fun ω ↦ ω t) =
    poissonizedKernel (physicalStep μ ν) (r * t) ∘ₘ (physicalCoordinateLaw μ ν q r).map
      (fun ω ↦ ω 0) at h
  rw [physicalCoordinateLaw_initial μ ν q hr, Measure.dirac_bind (Kernel.measurable _)] at h
  rw [← lintegral_map hF (measurable_pi_apply t), h, poissonizedKernel_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable]
  have hM : Measurable (Function.uncurry (fun n (x : L → X) ↦
      ∫⁻ a, G a ∂ancestorAfter μ ν n (Finset.univ,x))) := by
    refine measurable_from_prod_countable_right (fun n ↦ ?_)
    exact (hG.lintegral_kernel (κ := ancestorAfter μ ν n)).comp
      (measurable_const.prodMk measurable_id)
  change (∫⁻ n, (∫⁻ y, physicalRegionalMoment μ D y ∂(physicalStep μ ν ^ n) (physicalProfileOfDensity μ p hp hp01)) ∂poissonMeasure (r * t)) = _
  simp_rw [physicalRegionalMoment_finite_events_dual μ ν p hp hp01 D hD]
  rw [lintegral_lintegral_swap hM.aemeasurable]
  apply lintegral_congr
  intro x
  rw [ancestryAt, Measure.lintegral_bind (Kernel.aemeasurable _) hG.aemeasurable]
  rfl

omit [DecidableEq L] in
theorem tendsto_physicalIntrinsic_regionalMoment [Nonempty (EventSpec X)]
    (η : Measure (EventSpec X)) [SigmaFinite η] (hη : η ≠ 0) (p : PhysicalProfile μ)
    {P : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hP : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction η n) p J)
        atTop (𝓝 (P.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))))
    (t : ℝ≥0) (D : L → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    Tendsto (fun n ↦ ∫⁻ ω, physicalRegionalMoment μ D (ω t) ∂(physicalCutoffCoordinateLaw μ η p n))
      atTop (𝓝 (∫⁻ ω, physicalRegionalMoment μ D (ω t) ∂(P : Measure (ℝ≥0 → PhysicalProfile μ)))) := by
  classical
  let idx (i : L) : RegionalObservation X := (t,⟨D i,hD i⟩)
  let J : Finset (RegionalObservation X) := Finset.univ.image idx
  let ix (i : L) : J := ⟨idx i,Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
  let g := physicalRegionalCubeReadout μ (fun k : J ↦ k.1.1)
    (fun k : J ↦ k.1.2.1) (fun k : J ↦ k.1.2.2)
  have hg : Measurable g := measurable_physicalRegionalCubeReadout μ _ _ _
  let f : C(PhysicalRegionalCube J X μ, ℝ) :=
    ⟨fun x ↦ ∏ i, (x (ix i) : ℝ), continuous_finsetProd _ (fun i _ ↦
      continuous_subtype_val.comp (continuous_apply (ix i)))⟩
  have he (ω : ℝ≥0 → PhysicalProfile μ) : physicalRegionalMoment μ D (ω t) = ENNReal.ofReal (f (g ω)) := by
    change (∏ i, physicalRegionalMass μ (ω t) (D i)) =
      ENNReal.ofReal (∏ i, (physicalRegionalMass μ (ω t) (D i)).toReal)
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hf (y : PhysicalRegionalCube J X μ) : 0 ≤ f y :=
    Finset.prod_nonneg fun i _ ↦ (y (ix i)).property.1
  have hintegral (N : ProbabilityMeasure (PhysicalRegionalCube J X μ)) :
      (∫⁻ y, ENNReal.ofReal (f y) ∂(N : Measure (PhysicalRegionalCube J X μ))) =
        ENNReal.ofReal (∫ y, f y ∂(N : Measure (PhysicalRegionalCube J X μ))) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hf)
  have cont : Continuous (fun N : ProbabilityMeasure (PhysicalRegionalCube J X μ) ↦
      ∫⁻ y, ENNReal.ofReal (f y) ∂(N : Measure (PhysicalRegionalCube J X μ))) := by
    simp_rw [hintegral]
    exact ENNReal.continuous_ofReal.comp (ProbabilityMeasure.continuous_integral_continuousMap f)
  have h := cont.continuousAt.tendsto.comp (hP J)
  have hMap : (∫⁻ y, ENNReal.ofReal (f y) ∂(P.map g : Measure (PhysicalRegionalCube J X μ))) =
        ∫⁻ ω, physicalRegionalMoment μ D (ω t) ∂(P : Measure (ℝ≥0 → PhysicalProfile μ)) := by
    rw [ProbabilityMeasure.toMeasure_map _,
      lintegral_map f.continuous.measurable.ennreal_ofReal hg]
    simp_rw [← he]
  rw [← hMap]
  apply h.congr'
  filter_upwards [eventually_positive_finiteSpatialIntensityRestriction η hη] with n hn
  unfold physicalNamedRegionalGrid
  simp only [Function.comp_apply]
  rw [physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn,
    lintegral_map f.continuous.measurable.ennreal_ofReal hg]
  simp_rw [← he]
  rfl

theorem physicalIntrinsic_regionalMoment_dual [Nonempty (EventSpec X)]
    (η : Measure (EventSpec X)) [SigmaFinite η] (hη : η ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂η) ≤ R)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    {P : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hP : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction η n)
        (physicalProfileOfDensity μ p hp hp01) J) atTop
        (𝓝 (P.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))))
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ η s Set.univ ≤ r)
    (D : L → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
      isFiniteKernel_affectedAncestorKernel μ η R hR hhit
    (∫⁻ ω, physicalRegionalMoment μ D (ω t) ∂(P : Measure (ℝ≥0 → PhysicalProfile μ))) =
      ∫⁻ x : L → X, (∫⁻ a, ENNReal.ofReal (activeMoment p a)
        ∂uniformizedJumpTransition (affectedAncestorKernel μ η) r t (Finset.univ,x))
      ∂(Measure.pi (fun i ↦ μ.restrict (D i))) := by
  let N := Measure.pi (fun i ↦ μ.restrict (D i))
  let Q := finiteSpatialIntensityRestriction η
  let G (a : AncestorState L X) := ENNReal.ofReal (activeMoment p a)
  have hg : Measurable G := (measurable_activeMoment p hp).ennreal_ofReal
  have hb (a : AncestorState L X) : G a ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    unfold activeMoment
    exact Finset.prod_le_one₀ (fun _ _ ↦ (hp01 _).1) fun _ _ ↦ (hp01 _).2
  have hA := tendsto_physicalIntrinsic_regionalMoment μ η hη (physicalProfileOfDensity μ p hp hp01)
    hP t D hD
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
    isFiniteKernel_affectedAncestorKernel μ η R hR hhit
  have hB : Tendsto (fun n ↦ ∫⁻ x : L → X, (∫⁻ a, G a
      ∂ancestryAt μ ((Q n).normalize : Measure (EventSpec X)) (Finset.univ,x) (Q n).mass t) ∂N)
      atTop (𝓝 (∫⁻ x : L → X, (∫⁻ a, G a
        ∂uniformizedJumpTransition (affectedAncestorKernel μ η) r t (Finset.univ,x)) ∂N)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    · refine Eventually.of_forall fun n ↦ ?_
      simp_rw [ancestryAt_eq_poissonizedKernel]
      exact hg.lintegral_kernel.comp (measurable_const.prodMk measurable_id)
    · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ calc
        _ ≤ ∫⁻ _ : AncestorState L X, 1 ∂ancestryAt μ
              ((Q n).normalize : Measure (EventSpec X)) (Finset.univ,x) (Q n).mass t :=
          lintegral_mono hb
        _ = 1 := by rw [lintegral_one, measure_univ]
    · rw [lintegral_one]
      exact measure_ne_top N Set.univ
    · exact Eventually.of_forall fun x ↦ tendsto_lintegral_ancestryAt_restriction
        μ η hη R hR hhit r t hr hrate (Finset.univ,x) hg hb
  apply tendsto_nhds_unique hA (hB.congr' ?_)
  filter_upwards [eventually_positive_finiteSpatialIntensityRestriction η hη] with n hn
  exact (physicalRegionalMoment_finite_clock_dual μ _ p hp hp01 D hD (Q n).mass t hn).symm

end Rhone.Probability.SpatialLambda
