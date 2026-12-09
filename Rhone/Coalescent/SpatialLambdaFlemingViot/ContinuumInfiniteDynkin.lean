/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumIntrinsicLimit
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalFiniteRegionalCompare
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalMartingaleExistence

/-! # Regional mean equation of the intrinsic limit -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [Nonempty (EventSpec X)]

noncomputable def physicalCutoffCoordinateLaw
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (p : PhysicalProfile μ) (n : ℕ) :
    Measure (ℝ≥0 → PhysicalProfile μ) :=
  let Q := finiteSpatialIntensityRestriction ν n
  physicalCoordinateLaw μ (Q.normalize : Measure (EventSpec X)) p Q.mass

theorem tendsto_physicalIntrinsic_regionalMean
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0) (p : PhysicalProfile μ)
    {L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hL : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))))
    (s : ℝ≥0) (D : Set X) (hD : MeasurableSet D) :
    Tendsto (fun n ↦ ∫ ω, (physicalRegionalMass μ (ω s) D).toReal ∂(physicalCutoffCoordinateLaw μ ν p n))
      atTop (𝓝 (∫ ω, (physicalRegionalMass μ (ω s) D).toReal ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)))) := by
  classical
  let j : RegionalObservation X := (s,⟨D,hD⟩)
  let J : Finset (RegionalObservation X) := {j}
  let i : J := ⟨j,Finset.mem_singleton_self j⟩
  let g := physicalRegionalCubeReadout μ (fun k : J ↦ k.1.1)
    (fun k : J ↦ k.1.2.1) (fun k : J ↦ k.1.2.2)
  have hg : Measurable g := measurable_physicalRegionalCubeReadout μ _ _ _
  let f : C(PhysicalRegionalCube J X μ, ℝ) :=
    ⟨fun y ↦ (y i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩
  have hmap : ∫ y, f y ∂(L.map g : Measure _) =
      ∫ ω, (physicalRegionalMass μ (ω s) D).toReal ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)) :=
    integral_map hg.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [← hmap]
  have h := (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp (hL J)
  apply h.congr'
  filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
  unfold physicalNamedRegionalGrid
  simp only [Function.comp_apply]
  rw [physicalRegionalCubeLaw_pos μ _ _ _ _ _ hn]
  exact integral_map hg.aemeasurable f.continuous.measurable.aestronglyMeasurable

omit [Nonempty (EventSpec X)] in
private theorem expectedEventDrift_eq (M : Measure (ℝ≥0 → PhysicalProfile μ)) [IsFiniteMeasure M]
    (s : ℝ≥0) (D : Set X) (hD : MeasurableSet D) (e : EventSpec X) :
    (∫ ω, physicalRegionalEventDrift μ D (ω s) e ∂M) = e.2.2.val *
      ((μ (D ∩ eventBall e)).toReal *
        ((∫ ω, (physicalRegionalMass μ (ω s) (eventBall e)).toReal ∂M) /
          (μ (eventBall e)).toReal) -
        (∫ ω, (physicalRegionalMass μ (ω s) (D ∩ eventBall e)).toReal ∂M)) := by
  have hi (A : Set X) (hA : MeasurableSet A) :
      Integrable (fun ω : ℝ≥0 → PhysicalProfile μ ↦ (physicalRegionalMass μ (ω s) A).toReal) M := by
    refine Integrable.of_bound ?_ (μ A).toReal ?_
    · have heval : Measurable (fun ω : ℝ≥0 → PhysicalProfile μ ↦ ω s) := measurable_pi_apply s
      exact (((measurable_physicalRegionalMass μ A hA).comp heval).ennreal_toReal).aestronglyMeasurable
    · exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono (measure_ne_top μ A) (physicalRegionalMass_le μ (ω s) A hA)
  have hb := hi _ (measurableSet_eventBall e)
  have hab := hi _ (hD.inter (measurableSet_eventBall e))
  simp only [physicalRegionalEventDrift, integral_physicalEventStep_regional_drift μ _ e D hD]
  rw [integral_const_mul, integral_sub ((hb.div_const _).const_mul _) hab, integral_const_mul,
    integral_div]

omit [IsOpenPosMeasure μ] [Nonempty (EventSpec X)] in
private theorem measurable_pathEventDrift (s : ℝ≥0) (D : Set X) (hD : MeasurableSet D) :
    Measurable (fun x : (ℝ≥0 → PhysicalProfile μ) × EventSpec X ↦
      physicalRegionalEventDrift μ D (x.1 s) x.2) :=
  (measurable_physicalRegionalEventDrift μ D hD).comp (show
    Measurable (fun x : (ℝ≥0 → PhysicalProfile μ) × EventSpec X ↦ (x.1 s,x.2)) from
      ((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd)

omit [Nonempty (EventSpec X)] in
private theorem integral_regionalGenerator_swap
    (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (M : Measure (ℝ≥0 → PhysicalProfile μ)) [IsProbabilityMeasure M]
    (s : ℝ≥0) (D : Set X) (hD : MeasurableSet D) :
    (∫ ω, physicalRegionalEventGenerator μ ν D (ω s) ∂M) =
      ∫ e, (∫ ω, physicalRegionalEventDrift μ D (ω s) e ∂M) ∂ν := by
  have hi : Integrable (fun e ↦ (regionalHitMass μ D e).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (measurable_regionalHitMass μ D).aemeasurable
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ D))
        (lintegral_regionalHitMass_le μ ν D R hhit))
  apply integral_integral_swap
  refine (Integrable.mul_prod (integrable_const (μ := M) (1 : ℝ)) hi).mono' ?_ ?_
  · exact (measurable_pathEventDrift μ s D hD).aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ by
      change ‖physicalRegionalEventDrift μ D (x.1 s) x.2‖ ≤ 1 * (regionalHitMass μ D x.2).toReal
      rw [one_mul]
      exact norm_physicalRegionalEventDrift_le μ D hD (x.1 s) x.2

theorem tendsto_physicalIntrinsic_regionalGeneratorMean
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : PhysicalProfile μ) {L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hL : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))))
    (s : ℝ≥0) (D : Set X) (hD : MeasurableSet D) :
    Tendsto (fun n ↦ ∫ ω, physicalRegionalEventGenerator μ ν D (ω s) ∂(physicalCutoffCoordinateLaw μ ν p n))
      atTop (𝓝 (∫ ω, physicalRegionalEventGenerator μ ν D (ω s) ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)))) := by
  let M := physicalCutoffCoordinateLaw μ ν p
  let g (N : Measure (ℝ≥0 → PhysicalProfile μ)) (e : EventSpec X) :=
    ∫ ω, physicalRegionalEventDrift μ D (ω s) e ∂N
  have hprob := eventually_positive_finiteSpatialIntensityRestriction ν hν
  have hM (n : ℕ) (hn : 0 < (finiteSpatialIntensityRestriction ν n).mass) :
      IsProbabilityMeasure (M n) :=
    isProbabilityMeasure_physicalCoordinateLaw μ _ p hn
  have hmeas (N : Measure (ℝ≥0 → PhysicalProfile μ)) [IsProbabilityMeasure N] : Measurable (g N) :=
    ((measurable_pathEventDrift μ s D hD).stronglyMeasurable.integral_prod_left' (μ := N)).measurable
  have hbound (N : Measure (ℝ≥0 → PhysicalProfile μ)) [IsProbabilityMeasure N] (e : EventSpec X) :
      ‖g N e‖ ≤ (regionalHitMass μ D e).toReal := by
    simpa using (norm_integral_le_of_norm_le_const (μ := N)
      (f := fun ω ↦ physicalRegionalEventDrift μ D (ω s) e)
      (Eventually.of_forall fun ω ↦ norm_physicalRegionalEventDrift_le μ D hD (ω s) e))
  have hi : Integrable (fun e ↦ (regionalHitMass μ D e).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (measurable_regionalHitMass μ D).aemeasurable
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ D))
        (lintegral_regionalHitMass_le μ ν D R hhit))
  rw [integral_regionalGenerator_swap μ ν R hR hhit _ s D hD]
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun n ↦ g (M n)) (f := g L) _ ?_ ?_ hi ?_).congr' ?_
  · filter_upwards [hprob] with n hn
    let := hM n hn
    exact (hmeas (M n)).aestronglyMeasurable
  · filter_upwards [hprob] with n hn
    let := hM n hn
    exact Eventually.of_forall (hbound (M n))
  · apply Eventually.of_forall
    intro e
    have hball := tendsto_physicalIntrinsic_regionalMean μ ν hν p hL s (eventBall e)
      (measurableSet_eventBall e)
    have hinter := tendsto_physicalIntrinsic_regionalMean μ ν hν p hL s (D ∩ eventBall e)
      (hD.inter (measurableSet_eventBall e))
    rw [show g L e = _ from expectedEventDrift_eq μ L s D hD e]
    refine (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hball.div_const _)).sub hinter)).congr' ?_
    filter_upwards [hprob] with n hn
    let := hM n hn
    exact (expectedEventDrift_eq μ (M n) s D hD e).symm
  · filter_upwards [hprob] with n hn
    let := hM n hn
    exact (integral_regionalGenerator_swap μ ν R hR hhit (M n) s D hD).symm

theorem physicalIntrinsic_regional_meanDynkin
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : PhysicalProfile μ) {L : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hL : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction ν n) p J)
        atTop (𝓝 (L.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))))
    (t : ℝ≥0) (D : Set X) (hD : MeasurableSet D) :
    ((∫ ω, (physicalRegionalMass μ (ω t) D).toReal ∂(L : Measure (ℝ≥0 → PhysicalProfile μ))) -
      (physicalRegionalMass μ p D).toReal) =
    ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω, physicalRegionalEventGenerator μ ν D (ω u.toNNReal)
      ∂(L : Measure (ℝ≥0 → PhysicalProfile μ)) := by
  let Q := finiteSpatialIntensityRestriction ν
  let M := physicalCutoffCoordinateLaw μ ν p
  let f (q : PhysicalProfile μ) := (physicalRegionalMass μ q D).toReal
  let G (n : ℕ) := physicalGenerator μ ((Q n).normalize : Measure (EventSpec X)) (Q n).mass f
  let A (n : ℕ) (u : ℝ) := ∫ ω, G n (ω u.toNNReal) ∂(M n)
  let B (u : ℝ) := ∫ ω, physicalRegionalEventGenerator μ ν D (ω u.toNNReal)
    ∂(L : Measure (ℝ≥0 → PhysicalProfile μ))
  have hf : Measurable f := (measurable_physicalRegionalMass μ D hD).ennreal_toReal
  have hb (q : PhysicalProfile μ) : |f q| ≤ (μ D).toReal := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top μ D) (physicalRegionalMass_le μ q D hD)
  have hprob := eventually_positive_finiteSpatialIntensityRestriction ν hν
  have hd (n : ℕ) (hn : 0 < (Q n).mass) :
      IntervalIntegrable (A n) volume 0 t ∧
        ((∫ ω, f (ω t) ∂(M n)) - f p = ∫ u in (0 : ℝ)..(t : ℝ), A n u) := by
    have h := physicalCoordinateLaw_compensated μ ((Q n).normalize : Measure (EventSpec X)) p hn
      0 t (MeasurableSet.univ : MeasurableSet[Rhone.MarkovChain.kernelPathPast 0] Set.univ) hf hb
    simp only [zero_add, Measure.restrict_univ] at h
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      physicalCoordinateLaw_initial μ _ p hn, integral_dirac' f p hf.stronglyMeasurable] at h
    exact h
  have henv : Integrable (fun e ↦ (regionalHitMass μ D e).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (measurable_regionalHitMass μ D).aemeasurable
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ D))
        (lintegral_regionalHitMass_le μ ν D R hhit))
  let C := ∫ e, (regionalHitMass μ D e).toReal ∂ν
  have hbG (n : ℕ) (q : PhysicalProfile μ) : ‖G n q‖ ≤ C := by
    change ‖physicalGenerator μ _ (Q n).mass f q‖ ≤ _
    rw [← physicalRegionalEventGenerator_eq_normalized_physicalGenerator μ (Q n) D hD]
    apply le_trans (norm_integral_le_of_norm_le
      (henv.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall (norm_physicalRegionalEventDrift_le μ D hD q)))
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) henv
  have hA (u : ℝ) : Tendsto (fun n ↦ A n u) atTop (𝓝 (B u)) := by
    let E (n : ℕ) := ∫ ω, physicalRegionalEventGenerator μ ν D (ω u.toNNReal) ∂(M n)
    have hE : Tendsto E atTop (𝓝 (B u)) :=
      tendsto_physicalIntrinsic_regionalGeneratorMean μ ν hν R hR hhit p hL u.toNNReal D hD
    have hdiff : Tendsto (fun n ↦ A n u - E n) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hprob, physicalRegionalEventGenerator_finite_clock_approximation
        μ ν D hD R hR hhit (ε / 2) (by positivity)] with n hn hnG
      let : IsProbabilityMeasure (M n) := isProbabilityMeasure_physicalCoordinateLaw μ _ p hn
      have hGm : Measurable (G n) := measurable_physicalGenerator μ _ _ hf
      have hRm := measurable_physicalRegionalEventGenerator μ ν D hD
      have hEval : Measurable (fun ω : ℝ≥0 → PhysicalProfile μ ↦ ω u.toNNReal) :=
        measurable_pi_apply u.toNNReal
      have hiG : Integrable (fun ω ↦ G n (ω u.toNNReal)) (M n) :=
        Integrable.of_bound (hGm.comp hEval).aestronglyMeasurable C
          (Eventually.of_forall fun ω ↦ hbG n (ω u.toNNReal))
      have hiR : Integrable (fun ω ↦ physicalRegionalEventGenerator μ ν D (ω u.toNNReal)) (M n) :=
        Integrable.of_bound (hRm.comp hEval).aestronglyMeasurable (C + ε / 2)
          (Eventually.of_forall fun ω ↦ by
            let q := ω u.toNNReal
            calc
              ‖physicalRegionalEventGenerator μ ν D q‖ =
                  ‖(physicalRegionalEventGenerator μ ν D q - G n q) + G n q‖ := by rw [sub_add_cancel]
              _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hnG q).le (hbG n q)) |>.trans (by linarith))
      rw [dist_zero_right]
      change ‖(∫ ω, G n (ω u.toNNReal) ∂(M n)) -
        (∫ ω, physicalRegionalEventGenerator μ ν D (ω u.toNNReal) ∂(M n))‖ < ε
      rw [← integral_sub hiG hiR]
      have hle := norm_integral_le_of_norm_le_const (μ := M n)
        (f := fun ω ↦ G n (ω u.toNNReal) - physicalRegionalEventGenerator μ ν D (ω u.toNNReal))
        (Eventually.of_forall fun ω ↦ by rw [norm_sub_rev]; exact (hnG (ω u.toNNReal)).le)
      exact (by simpa using hle : _ ≤ ε / 2).trans_lt (by linarith)
    convert hdiff.add hE using 1
    · ext n
      exact (sub_add_cancel _ _).symm
    · rw [zero_add]
  have htime : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..(t : ℝ), A n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), B u)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    · filter_upwards [hprob] with n hn
      simpa only [Set.uIoc_of_le t.coe_nonneg] using (hd n hn).1.aestronglyMeasurable
    · filter_upwards [hprob] with n hn
      let : IsProbabilityMeasure (M n) := isProbabilityMeasure_physicalCoordinateLaw μ _ p hn
      exact Eventually.of_forall fun u _ ↦ by
        simpa using (norm_integral_le_of_norm_le_const (μ := M n)
          (f := fun ω ↦ G n (ω u.toNNReal)) (Eventually.of_forall fun ω ↦ hbG n (ω u.toNNReal)))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun u _ ↦ hA u
  have hleft := (tendsto_physicalIntrinsic_regionalMean μ ν hν p hL t D hD).sub_const (f p)
  refine tendsto_nhds_unique hleft (htime.congr' ?_)
  filter_upwards [hprob] with n hn
  exact (hd n hn).2.symm

end Rhone.Probability.SpatialLambda
