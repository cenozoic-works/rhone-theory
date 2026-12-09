/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalMartingaleExistence

/-! # Well-posedness in physical time for the finite-rate spatial model -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open scoped NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

def PhysicalTimeTestedMartingale (r : ℝ≥0) (L : Measure (ℝ≥0 → PhysicalProfile μ)) : Prop :=
  ∀ (s t : ℝ≥0) (B : Set (ℝ≥0 → PhysicalProfile μ)), MeasurableSet[kernelPathPast s] B →
    ∀ (f : PhysicalProfile μ → ℝ), Measurable f → (∃ C : ℝ, ∀ p, |f p| ≤ C) →
      IntervalIntegrable
        (fun u : ℝ ↦ ∫ ω in B, physicalGenerator μ ν r f (ω (s + u.toNNReal)) ∂L) volume 0 t ∧
      ((∫ ω in B, f (ω (s + t)) ∂L) - (∫ ω in B, f (ω s) ∂L) =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω in B, physicalGenerator μ ν r f (ω (s + u.toNNReal)) ∂L)

private theorem measurable_intensity_path {S : Type*} [MeasurableSpace S] (r : ℝ≥0) :
    Measurable (physicalIntensityPath (S := S) r) :=
  Measurable.of_eval fun a ↦ measurable_pi_apply (a / r)

private theorem measurable_intensity_past {S : Type*} [MeasurableSpace S] (r s : ℝ≥0) :
    Measurable[kernelPathPast (S := S) (s / r), kernelPathPast (S := S) s]
      (physicalIntensityPath r) := by
  apply Measurable.of_comap_le
  conv_lhs => unfold kernelPathPast
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact (measurable_eval_kernelPathPast (S := S) (div_le_div_of_nonneg_right u.2 (zero_le : 0 ≤ r))).comap_le

set_option maxHeartbeats 600000 in
theorem physicalTestedMartingale_of_physicalTime {r : ℝ≥0} (hr : 0 < r)
    (L : Measure (ℝ≥0 → PhysicalProfile μ)) (hL : PhysicalTimeTestedMartingale μ ν r L) :
    PhysicalTestedMartingale μ ν r L := by
  unfold PhysicalTestedMartingale
  intro s t B hB f hf hC
  let B' := physicalIntensityPath r ⁻¹' B
  have hB' : MeasurableSet[kernelPathPast (s/r)] B' := (measurable_intensity_past r s) hB
  have hBm : MeasurableSet B := kernelPathPast_le (S := PhysicalProfile μ) s B hB
  have hmap (u : ℝ≥0) (g : PhysicalProfile μ → ℝ) (hg : Measurable g) :
      (∫ ω in B, g (ω u) ∂L.map (physicalIntensityPath r)) =
        ∫ ω in B', g (ω (u/r)) ∂L := by
    have hm : Measurable (fun ω : ℝ≥0 → PhysicalProfile μ ↦ g (ω u)) :=
      hg.comp (measurable_pi_apply u)
    exact setIntegral_map hBm hm.aestronglyMeasurable (measurable_intensity_path r).aemeasurable
  let G (v : ℝ) := ∫ ω in B', physicalGenerator μ ν r f (ω (s/r + v.toNNReal)) ∂L
  have hr' : (r : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have he : (fun u : ℝ ↦ ∫ ω in B, unitJumpDrift (physicalStep μ ν) f (ω (s + u.toNNReal))
      ∂L.map (physicalIntensityPath r)) = fun u ↦ (r : ℝ)⁻¹ * G ((r : ℝ)⁻¹ * u) := by
    funext u
    rw [hmap (s + u.toNNReal) _ (measurable_unitJumpDrift _ hf), add_div]
    dsimp [G, physicalGenerator]
    rw [show ((r : ℝ)⁻¹ * u).toNNReal = u.toNNReal / r by
      rw [mul_comm, ← div_eq_mul_inv, Real.toNNReal_div' r.coe_nonneg, Real.toNNReal_coe]]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
  rw [he, hmap (s+t) f hf, hmap s f hf, add_div]
  obtain ⟨hi, hd⟩ := hL (s/r) (t/r) B' hB' f hf hC
  have hscale₀ : (↑(t/r : ℝ≥0) : ℝ) / (r : ℝ)⁻¹ = (t : ℝ) := by
    rw [NNReal.coe_div, div_inv_eq_mul, div_mul_cancel₀ _ hr']
  refine ⟨?_, ?_⟩
  · change IntervalIntegrable G volume 0 (↑(t/r : ℝ≥0) : ℝ) at hi
    have h := hi.comp_mul_left (c := (r : ℝ)⁻¹)
    rw [zero_div, hscale₀] at h
    exact h.const_mul _
  · rw [hd, intervalIntegral.integral_const_mul]
    have hscale := intervalIntegral.smul_integral_comp_mul_left G (a := 0) (b := (t : ℝ)) ((r : ℝ)⁻¹)
    simp only [smul_eq_mul, mul_zero] at hscale
    rw [hscale]
    congr 1
    rw [NNReal.coe_div, div_eq_mul_inv, mul_comm]

theorem physicalTimeMartingale_wellposed (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r) :
    ∃! L : Measure (ℝ≥0 → PhysicalProfile μ), IsProbabilityMeasure L ∧
      L.map (fun ω ↦ ω 0) = Measure.dirac p ∧ PhysicalTimeTestedMartingale μ ν r L := by
  let L := physicalCoordinateLaw μ ν p r
  let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ ν p hr
  have h0 := physicalCoordinateLaw_initial μ ν p hr
  have hL : PhysicalTimeTestedMartingale μ ν r L := by
    intro s t B hB f hf ⟨C, hC⟩
    exact physicalCoordinateLaw_compensated μ ν p hr s t hB hf hC
  refine ⟨L, ⟨inferInstance, h0, hL⟩, ?_⟩
  rintro M ⟨hM, hm0, hm⟩
  let _ : IsProbabilityMeasure M := hM
  exact physicalTestedMartingale_unique μ ν hr M L
    (physicalTestedMartingale_of_physicalTime μ ν hr M hm)
    (physicalCoordinateLaw_testedMartingale μ ν p hr) (hm0.trans h0.symm)

end Rhone.Probability.SpatialLambda
