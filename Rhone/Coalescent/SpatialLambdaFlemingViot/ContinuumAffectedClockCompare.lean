/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumAffectedCutoff
public import Rhone.MarkovChain.SamplingLaws.PoissonKernelThinning
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumSemigroup
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumPhysicalGridWeak

/-! # Matching effective ancestry to the raw finite event clock -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.MarkovChain
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

theorem ancestorStep_apply_eq_affectedAncestorKernel_of_notMem
    (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]
    (s : AncestorState L X) {A : Set (AncestorState L X)} (hA : MeasurableSet A) (hs : s ∉ A) :
    ancestorStep μ ν s A = affectedAncestorKernel μ ν s A := by
  classical
  let f : AncestorState L X → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_ancestorStep μ ν s hf, lintegral_affectedAncestorKernel μ ν s hf]
  refine lintegral_congr fun e ↦ lintegral_congr fun z ↦ ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset L))]
  simp [ancestorNext, f, hs]

theorem affectedAncestorKernel_univ_le_probability
    (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν] (s : AncestorState L X) :
    affectedAncestorKernel μ ν s Set.univ ≤ 1 := by
  rw [affectedAncestorKernel_apply_univ, affectedEventKernel_apply_univ,
    ← measure_univ (μ := ν), ← lintegral_one]
  apply lintegral_mono
  intro e
  apply ENNReal.ofReal_le_one.mpr
  unfold activeHitProbability
  linarith only [activeMarkMass_nonneg e s (∅ : Finset L)]

theorem isFiniteKernel_affectedAncestorKernel_probability
    (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν] :
    IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
  ⟨⟨1, ENNReal.one_lt_top, affectedAncestorKernel_univ_le_probability μ ν⟩⟩

theorem uniformizedAffectedAncestor_one_eq_raw
    (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν] :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
      isFiniteKernel_affectedAncestorKernel_probability μ ν
    uniformizedJumpKernel (affectedAncestorKernel (L := L) μ ν) 1 = ancestorStep μ ν := by
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
    isFiniteKernel_affectedAncestorKernel_probability μ ν
  let M := uniformizedJumpKernel (affectedAncestorKernel (L := L) μ ν) 1
  let : IsMarkovKernel M := isMarkovKernel_uniformizedJumpKernel _ _ zero_lt_one
    (fun s ↦ by simpa only [ENNReal.coe_one] using affectedAncestorKernel_univ_le_probability μ ν s)
  change M = ancestorStep μ ν
  ext s A hA
  have hAway {D : Set (AncestorState L X)} (hD : MeasurableSet D) (hs : s ∉ D) :
      M s D = ancestorStep μ ν s D := by
    have h := uniformizedJumpKernel_offDiagonal (affectedAncestorKernel (L := L) μ ν)
      1 zero_lt_one s hD hs
    simpa only [M, ENNReal.coe_one, one_mul,
      ancestorStep_apply_eq_affectedAncestorKernel_of_notMem μ ν s hD hs] using h
  by_cases hs : s ∈ A
  · have h := hAway hA.compl (fun ha ↦ ha hs)
    rw [← compl_compl A, measure_compl hA.compl (measure_ne_top _ _), measure_compl hA.compl (measure_ne_top _ _),
      measure_univ, measure_univ, h]
  · exact hAway hA hs

theorem mul_unitJumpDrift_uniformizedJumpKernel
    {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (hr : 0 < r) (hrate : ∀ x, K x Set.univ ≤ r)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : S) :
    (r : ℝ) * unitJumpDrift (uniformizedJumpKernel K r) f x =
      (∫ y, f y ∂K x) - (K x Set.univ).toReal * f x := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hinv : (r : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0
  have hmass : (r : ℝ≥0∞)⁻¹ * K x Set.univ ≤ 1 := by
    calc
      _ ≤ (r : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) := by gcongr; exact hrate x
      _ = 1 := ENNReal.inv_mul_cancel hr0 ENNReal.coe_ne_top
  have hfin : 1 - (r : ℝ≥0∞)⁻¹ * K x Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hi : Integrable f (K x) := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hb y))
  have hd : Integrable f (Measure.dirac x) := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hb y))
  unfold unitJumpDrift
  rw [uniformizedJumpKernel_apply, integral_add_measure (hi.smul_measure hinv) (hd.smul_measure hfin),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_sub_of_le hmass ENNReal.one_ne_top]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_one]
  field_simp
  ring

theorem affectedAncestorKernel_finiteMeasure_eq_smul [Nonempty (EventSpec X)]
    (Q : FiniteMeasure (EventSpec X)) (s : AncestorState L X) :
    affectedAncestorKernel μ (Q : Measure (EventSpec X)) s =
      (Q.mass : ℝ≥0∞) • affectedAncestorKernel μ (Q.normalize : Measure (EventSpec X)) s := by
  have hQ : (Q : Measure (EventSpec X)) = (Q.mass : ℝ≥0∞) •
      (Q.normalize : Measure (EventSpec X)) := by
    ext D hD
    rw [Measure.smul_apply, smul_eq_mul, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ENNReal.coe_mul, ← Q.self_eq_mass_mul_normalize, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  ext D hD
  rw [Measure.smul_apply, smul_eq_mul]
  let f : AncestorState L X → ℝ≥0∞ := D.indicator 1
  have hf : Measurable f := measurable_const.indicator hD
  rw [← lintegral_indicator_one hD, ← lintegral_indicator_one hD,
    lintegral_affectedAncestorKernel μ _ s hf, lintegral_affectedAncestorKernel μ _ s hf,
    hQ, lintegral_smul_measure]
  rfl

theorem uniformizedAffectedAncestorTransition_eq_raw [Nonempty (EventSpec X)]
    (Q : FiniteMeasure (EventSpec X)) (hQ : 0 < Q.mass)
    [IsFiniteKernel (affectedAncestorKernel (L := L) μ (Q : Measure (EventSpec X)))]
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ (Q : Measure (EventSpec X))
      s Set.univ ≤ r) :
    uniformizedJumpTransition (affectedAncestorKernel (L := L) μ (Q : Measure (EventSpec X))) r t =
      poissonizedKernel (ancestorStep μ (Q.normalize : Measure (EventSpec X))) (Q.mass * t) := by
  let v := (Q.normalize : Measure (EventSpec X))
  let K := affectedAncestorKernel (L := L) μ (Q : Measure (EventSpec X))
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ v) :=
    isFiniteKernel_affectedAncestorKernel_probability μ v
  let : IsMarkovKernel (uniformizedJumpKernel K r) :=
    isMarkovKernel_uniformizedJumpKernel K r hr hrate
  change poissonizedKernel (uniformizedJumpKernel K r) (r * t) =
    poissonizedKernel (ancestorStep μ v) (Q.mass * t)
  have ha : 0 < Q.mass / r := div_pos hQ hr
  have hDrift (f : AncestorState L X → ℝ) (hf : Measurable f)
      (hb : ∃ C : ℝ, ∀ s, |f s| ≤ C) (s : AncestorState L X) :
      unitJumpDrift (uniformizedJumpKernel K r) f s =
        ((Q.mass / r : ℝ≥0) : ℝ) * unitJumpDrift (ancestorStep μ v) f s := by
    obtain ⟨C,hC⟩ := hb
    have h := mul_unitJumpDrift_uniformizedJumpKernel K r hr hrate hf hC s
    have hv := mul_unitJumpDrift_uniformizedJumpKernel (affectedAncestorKernel (L := L) μ v)
      1 zero_lt_one (fun s ↦ by simpa only [ENNReal.coe_one] using
        affectedAncestorKernel_univ_le_probability μ v s) hf hC s
    rw [uniformizedAffectedAncestor_one_eq_raw μ v] at hv
    simp only [NNReal.coe_one, one_mul] at hv
    rw [show K s = _ from affectedAncestorKernel_finiteMeasure_eq_smul μ Q s, integral_smul_measure, Measure.smul_apply] at h
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at h
    rw [mul_assoc, ← mul_sub, ← hv] at h
    rw [NNReal.coe_div, div_mul_eq_mul_div]
    apply (eq_div_iff (NNReal.coe_ne_zero.mpr hr.ne')).mpr
    rwa [mul_comm]
  have h := poissonizedKernel_eq_of_proportional_drift _ _ (Q.mass / r) ha hDrift (r * t)
  rwa [← mul_assoc, div_mul_cancel₀ _ hr.ne'] at h

theorem tendsto_lintegral_ancestryAt_restriction [Nonempty (EventSpec X)]
    (ν : Measure (EventSpec X)) [SigmaFinite ν] (hν : ν ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ ν s Set.univ ≤ r)
    (s : AncestorState L X) {g : AncestorState L X → ℝ≥0∞}
    (hg : Measurable g) (hbg : ∀ y, g y ≤ 1) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
      isFiniteKernel_affectedAncestorKernel μ ν R hR hhit
    Tendsto (fun n : ℕ ↦ ∫⁻ y, g y ∂ancestryAt μ
      ((finiteSpatialIntensityRestriction ν n).normalize : Measure (EventSpec X)) s
      (finiteSpatialIntensityRestriction ν n).mass t) atTop
      (𝓝 (∫⁻ y, g y ∂uniformizedJumpTransition (affectedAncestorKernel μ ν) r t s)) := by
  apply (tendsto_lintegral_affectedAncestorTransition_restriction μ ν R hR hhit r t hr hrate s hg hbg).congr'
  filter_upwards [eventually_positive_finiteSpatialIntensityRestriction ν hν] with n hn
  let Q := finiteSpatialIntensityRestriction ν n
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ (Q : Measure (EventSpec X))) :=
    isFiniteKernel_affectedAncestorKernel μ _ R hR fun x ↦
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hhit x)
  have hb (x : AncestorState L X) : affectedAncestorKernel μ (Q : Measure (EventSpec X)) x Set.univ ≤ r := by
    apply le_trans _ (hrate x)
    rw [← lintegral_one, ← lintegral_one,
      lintegral_affectedAncestorKernel μ _ x measurable_const,
      lintegral_affectedAncestorKernel μ _ x measurable_const]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  rw [uniformizedAffectedAncestorTransition_eq_raw μ Q hn r t hr hb,
    ancestryAt_eq_poissonizedKernel]

end Rhone.Probability.SpatialLambda
