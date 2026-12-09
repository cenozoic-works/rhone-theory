/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalProcess
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalRegional
public import Rhone.MarkovChain.SamplingLaws.PoissonKernelDynkin

/-! # Bounded cylinder observables and drift on physical continuum SLFV profiles -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.MarkovChain
open scoped NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def physicalCylinderValue {n : ℕ} (D : Fin n → Set X)
    (f : (Fin n → ℝ) → ℝ) (p : PhysicalProfile μ) : ℝ :=
  f (fun i ↦ (physicalRegionalMass μ p (D i)).toReal)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
theorem measurable_physicalCylinderValue {n : ℕ} (D : Fin n → Set X)
    (hD : ∀ i, MeasurableSet (D i)) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (physicalCylinderValue μ D f) :=
  hf.comp (Measurable.of_eval fun i ↦ (measurable_physicalRegionalMass μ _ (hD i)).ennreal_toReal)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
theorem physicalCylinderValue_abs_le {n : ℕ} (D : Fin n → Set X)
    {f : (Fin n → ℝ) → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) (p : PhysicalProfile μ) :
    |physicalCylinderValue μ D f p| ≤ C :=
  hC _

noncomputable def physicalGenerator (r : ℝ≥0) (f : PhysicalProfile μ → ℝ) :
    PhysicalProfile μ → ℝ :=
  fun p ↦ (r : ℝ) * unitJumpDrift (physicalStep μ ν) f p

theorem measurable_physicalGenerator (r : ℝ≥0) {f : PhysicalProfile μ → ℝ} (hf : Measurable f) :
    Measurable (physicalGenerator μ ν r f) :=
  measurable_const.mul (measurable_unitJumpDrift _ hf)

theorem physicalGenerator_regional (r : ℝ≥0) (D : Set X) (hD : MeasurableSet D)
    (p : PhysicalProfile μ) :
    physicalGenerator μ ν r (fun q ↦ (physicalRegionalMass μ q D).toReal) p =
      (r : ℝ) * ∫ e, e.2.2.val * ((μ (D ∩ eventBall e)).toReal *
        ((physicalRegionalMass μ p (eventBall e)).toReal / (μ (eventBall e)).toReal) -
        (physicalRegionalMass μ p (D ∩ eventBall e)).toReal) ∂ν := by
  let f := fun q : PhysicalProfile μ ↦ (physicalRegionalMass μ q D).toReal
  let C := (μ D).toReal
  have hf : Measurable f := (measurable_physicalRegionalMass μ D hD).ennreal_toReal
  have hb (q : PhysicalProfile μ) : ‖f q‖ ≤ C := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (physicalRegionalMass_le μ q D hD)
  have hi : Integrable f (physicalStep μ ν p) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
  have hm : Measurable (fun pe : PhysicalProfile μ × EventSpec X ↦
      ∫ q, f q ∂physicalEventStep μ pe) := (hf.stronglyMeasurable.integral_kernel).measurable
  have hbound (pe : PhysicalProfile μ × EventSpec X) :
      ‖∫ q, f q ∂physicalEventStep μ pe‖ ≤ C := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := physicalEventStep μ pe) (Eventually.of_forall hb))
  have hint : Integrable (fun pe ↦ ∫ q, f q ∂physicalEventStep μ pe)
      ((Measure.dirac p).prod ν) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hbound)
  change (r : ℝ) * ((∫ q, f q ∂physicalStep μ ν p) - f p) = _
  rw [physicalStep, Kernel.integral_comp hi, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    integral_prod _ hint, integral_dirac' _ _ hm.stronglyMeasurable.integral_prod_right']
  have hI : Integrable (fun e ↦ ∫ q, f q ∂physicalEventStep μ (p, e)) ν := by
    apply Integrable.of_bound
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
    exact Eventually.of_forall (fun e ↦ hbound (p, e))
  have hsub : (∫ e, f p ∂ν) = f p := by simp
  rw [← hsub, ← integral_sub hI (integrable_const _)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun e ↦
    integral_physicalEventStep_regional_drift μ p e D hD)

theorem physicalTransition_dynkin (r t : ℝ≥0) (p : PhysicalProfile μ)
    {f : PhysicalProfile μ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C) :
    (∫ q, f q ∂physicalTransition μ ν r t p) - f p =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ q, physicalGenerator μ ν r f q
        ∂physicalTransition μ ν r u.toNNReal p := by
  let G : ℝ → ℝ := fun u ↦ ∫ q, unitJumpDrift (physicalStep μ ν) f q
    ∂poissonizedKernel (physicalStep μ ν) u.toNNReal p
  have h := poissonizedKernel_dynkin (physicalStep μ ν) hf hC p (r * t)
  change (∫ q, f q ∂physicalTransition μ ν r t p) - f p =
    (∫ u in (0 : ℝ)..(↑(r * t) : ℝ), G u) at h
  rw [h]
  have he : (fun u : ℝ ↦ ∫ q, physicalGenerator μ ν r f q
      ∂physicalTransition μ ν r u.toNNReal p) = fun u ↦ (r : ℝ) * G ((r : ℝ) * u) := by
    funext u
    simp only [physicalGenerator, physicalTransition, G, integral_const_mul, Real.toNNReal_mul r.coe_nonneg,
      Real.toNNReal_coe]
  rw [he, intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul, mul_zero, NNReal.coe_mul] using
    (intervalIntegral.smul_integral_comp_mul_left G (a := 0) (b := (t : ℝ)) (r : ℝ)).symm

private theorem physicalTimedLaw_integral_pair (p : PhysicalProfile μ) {r : ℝ≥0}
    (hr : 0 < r) (s t : ℝ≥0) {f g : PhysicalProfile μ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ q, |f q| ≤ C) (hD : ∀ q, |g q| ≤ D) :
    (∫ q, g (physicalAtTime μ s q) * f (physicalAtTime μ (s + t) q)
      ∂physicalTimedLaw μ ν p r) =
      ∫ y, g y * (∫ z, f z ∂physicalTransition μ ν r t y) ∂physicalTransition μ ν r s p := by
  let obs := fun z : PhysicalProfile μ × PhysicalProfile μ ↦ g z.1 * f z.2
  have hmeas : Measurable obs := (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  have hpair := (measurable_physicalAtTime μ s).prodMk (measurable_physicalAtTime μ (s + t))
  rw [← integral_map hpair.aemeasurable hmeas.aestronglyMeasurable,
    physicalTimedLaw_map_pair μ ν p hr]
  have hint : Integrable obs ((physicalTransition μ ν r s p) ⊗ₘ physicalTransition μ ν r t) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable (D * C)
    exact Eventually.of_forall fun z ↦ by
      rw [show obs z = g z.1 * f z.2 from rfl, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hD z.1) (hC z.2) (abs_nonneg (f z.2)) ((abs_nonneg (g z.1)).trans (hD z.1))
  rw [Measure.integral_compProd hint]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ z, g y * f z ∂physicalTransition μ ν r t y) = _
  exact integral_const_mul _ _

theorem physicalTimedLaw_dynkin_pair (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r)
    (s t : ℝ≥0) {f g : PhysicalProfile μ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ q, |f q| ≤ C) (hD : ∀ q, |g q| ≤ D) :
    (∫ q, g (physicalAtTime μ s q) * f (physicalAtTime μ (s + t) q)
      ∂physicalTimedLaw μ ν p r) -
      (∫ q, g (physicalAtTime μ s q) * f (physicalAtTime μ s q)
        ∂physicalTimedLaw μ ν p r) =
      ∫ y, g y * (∫ u in (0 : ℝ)..(t : ℝ), ∫ z, physicalGenerator μ ν r f z
        ∂physicalTransition μ ν r u.toNNReal y) ∂physicalTransition μ ν r s p := by
  have h₀ := physicalTimedLaw_integral_pair μ ν p hr s 0 hf hg hC hD
  simp only [add_zero, physicalTransition_zero, Kernel.id_apply,
    integral_dirac' _ _ hf.stronglyMeasurable] at h₀
  rw [physicalTimedLaw_integral_pair μ ν p hr s t hf hg hC hD, h₀]
  let A := fun y ↦ ∫ z, f z ∂physicalTransition μ ν r t y
  have hA : Measurable A := (hf.stronglyMeasurable.integral_kernel).measurable
  have hb (y : PhysicalProfile μ) : ‖A y‖ ≤ C := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := physicalTransition μ ν r t y)
        (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hC z)))
  have hi (a : PhysicalProfile μ → ℝ) (ha : Measurable a) (h : ∀ y, ‖a y‖ ≤ C) :
      Integrable (fun y ↦ g y * a y) (physicalTransition μ ν r s p) := by
    apply Integrable.of_bound (hg.mul ha).aestronglyMeasurable (D * C)
    exact Eventually.of_forall fun y ↦ by
      change ‖g y * a y‖ ≤ D * C
      rw [norm_mul, Real.norm_eq_abs (g y)]
      exact mul_le_mul (hD y) (h y) (norm_nonneg (a y)) ((abs_nonneg (g y)).trans (hD y))
  rw [← integral_sub (hi A hA hb) (hi f hf (fun y ↦ (Real.norm_eq_abs _).trans_le (hC y)))]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_sub, physicalTransition_dynkin μ ν r t y hf hC]

theorem physicalTransition_unique (r : ℝ≥0) (hr : 0 < r)
    (Q : ℝ≥0 → Kernel (PhysicalProfile μ) (PhysicalProfile μ))
    [∀ u, IsMarkovKernel (Q u)]
    (hQ : BoundedDynkinSolution (physicalStep μ ν) (fun u ↦ Q (u / r)))
    (hadd : ∀ s t, Q (s + t) = Q t ∘ₖ Q s) (t : ℝ≥0) :
    Q t = physicalTransition μ ν r t := by
  let Q' : ℝ≥0 → Kernel (PhysicalProfile μ) (PhysicalProfile μ) := fun u ↦ Q (u / r)
  let _ : ∀ u, IsMarkovKernel (Q' u) := fun _ ↦ inferInstanceAs (IsMarkovKernel (Q _))
  have hadd' (s t : ℝ≥0) : Q' (s + t) = Q' t ∘ₖ Q' s := by
    change Q ((s + t) / r) = Q (t / r) ∘ₖ Q (s / r)
    rw [add_div, hadd]
  have h := boundedDynkinSolution_semigroup_unique (physicalStep μ ν) Q' hQ hadd' (r * t)
  change Q (r * t / r) = physicalTransition μ ν r t at h
  rw [mul_comm r t, mul_div_cancel_right₀ _ hr.ne'] at h
  exact h

end Rhone.Probability.SpatialLambda
