/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalMartingaleUniqueness
public import Rhone.MarkovChain.JumpProcesses.ExponentialPathExistence

/-! # Existence for the intrinsic physical SLFV process on the actual event clock -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain Rhone.Probability
open scoped NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def physicalCoordinateLaw (p : PhysicalProfile μ) (r : ℝ≥0) :
    Measure (ℝ≥0 → PhysicalProfile μ) :=
  (physicalProcess μ ν).exponentialClockPathLaw p r

theorem isProbabilityMeasure_physicalCoordinateLaw (p : PhysicalProfile μ) {r : ℝ≥0}
    (hr : 0 < r) : IsProbabilityMeasure (physicalCoordinateLaw μ ν p r) :=
  (physicalProcess μ ν).isProbabilityMeasure_exponentialClockPathLaw p hr

private theorem intensity_meas {S : Type*} [MeasurableSpace S] (r : ℝ≥0) :
    Measurable (physicalIntensityPath (S := S) r) :=
  Measurable.of_eval fun a ↦ measurable_pi_apply (a / r)

private theorem intensity_meas_past {S : Type*} [MeasurableSpace S] (r s : ℝ≥0) :
    Measurable[kernelPathPast (S := S) (s / r), kernelPathPast (S := S) s]
      (physicalIntensityPath r) := by
  apply Measurable.of_comap_le
  conv_lhs => unfold kernelPathPast
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact (measurable_eval_kernelPathPast (S := S) (div_le_div_of_nonneg_right u.2 (zero_le : 0 ≤ r))).comap_le

theorem physicalCoordinateLaw_testedMartingale (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r) :
    PhysicalTestedMartingale μ ν r (physicalCoordinateLaw μ ν p r) := by
  let L := physicalCoordinateLaw μ ν p r
  let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ ν p hr
  let L' := L.map (physicalIntensityPath r)
  let _ : IsProbabilityMeasure L' :=
    (Measure.isProbabilityMeasure_map_iff (intensity_meas r).aemeasurable).mpr inferInstance
  change BoundedTestedMartingale (physicalStep μ ν) L'
  apply boundedTestedMartingale_of_poissonized_transition
  intro s t B hB
  let B' := physicalIntensityPath r ⁻¹' B
  have hB' : MeasurableSet[kernelPathPast (s / r)] B' := (intensity_meas_past r s) hB
  have hBm : MeasurableSet B := kernelPathPast_le (S := PhysicalProfile μ) s B hB
  have hmap (u : ℝ≥0) :
      (L'.restrict B).map (fun ω ↦ ω u) = (L.restrict B').map (fun ω ↦ ω (u / r)) := by
    unfold L'
    rw [Measure.restrict_map_of_aemeasurable (intensity_meas r).aemeasurable hBm,
      Measure.map_map (measurable_pi_apply _) (intensity_meas r)]
    rfl
  rw [hmap, hmap, add_div]
  have hh := (physicalProcess μ ν).exponentialClockPathLaw_transition p hr (s / r) (t / r) hB'
  rw [mul_comm r (t / r), div_mul_cancel₀ _ hr.ne'] at hh
  exact hh

theorem physicalCoordinateLaw_initial (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r) :
    (physicalCoordinateLaw μ ν p r).map (fun ω ↦ ω 0) = Measure.dirac p := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  unfold physicalCoordinateLaw DiscreteProcess.exponentialClockPathLaw
  rw [Measure.map_map (measurable_pi_apply _) measurable_exponentialClockPath]
  have hmap :
      (((physicalProcess μ ν).pathLaw p).prod (exponentialClock (r : ℝ))).map
          ((fun ω : ℝ≥0 → PhysicalProfile μ ↦ ω 0) ∘ exponentialClockPath) =
        (((physicalProcess μ ν).pathLaw p).prod (exponentialClock (r : ℝ))).map
          ((fun ω : ℕ → PhysicalProfile μ ↦ ω 0) ∘ Prod.fst) := by
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_zero hr)]
      with q h
    simp [exponentialClockPath, clockedEval, h]
  rw [hmap, ← Measure.map_map (measurable_pi_apply _) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, (physicalProcess μ ν).map_eval_zero]

set_option maxHeartbeats 600000 in
theorem physicalCoordinateLaw_compensated (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r)
    (s t : ℝ≥0) {B : Set (ℝ≥0 → PhysicalProfile μ)}
    (hB : MeasurableSet[kernelPathPast s] B)
    {f : PhysicalProfile μ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C) :
    let L := physicalCoordinateLaw μ ν p r
    IntervalIntegrable
      (fun u : ℝ ↦ ∫ ω in B, physicalGenerator μ ν r f (ω (s + u.toNNReal)) ∂L) volume 0 t ∧
    ((∫ ω in B, f (ω (s + t)) ∂L) - (∫ ω in B, f (ω s) ∂L) =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω in B, physicalGenerator μ ν r f (ω (s + u.toNNReal)) ∂L) := by
  dsimp only
  let L := physicalCoordinateLaw μ ν p r
  let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ ν p hr
  let m := (L.restrict B).map (fun ω ↦ ω s)
  let _ : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure ((L.restrict B).map _))
  let K := physicalStep μ ν
  let G (u : ℝ) := ∫ q, unitJumpDrift K f q ∂(poissonizedKernel K u.toNNReal ∘ₘ m)
  have he (u : ℝ≥0) : (L.restrict B).map (fun ω ↦ ω (s + u)) =
      poissonizedKernel K (r * u) ∘ₘ m :=
    (physicalProcess μ ν).exponentialClockPathLaw_transition p hr s u hB
  have hi (u : ℝ≥0) (g : PhysicalProfile μ → ℝ) (hg : Measurable g) :
      (∫ ω in B, g (ω (s + u)) ∂L) = ∫ y, g y ∂(poissonizedKernel K (r*u) ∘ₘ m) := by
    rw [← he, integral_map (measurable_pi_apply (s + u)).aemeasurable hg.aestronglyMeasurable]
  have heG : (fun u : ℝ ↦ ∫ ω in B, physicalGenerator μ ν r f (ω (s + u.toNNReal)) ∂L) =
      fun u ↦ (r : ℝ) * G (r * u) := by
    funext u
    rw [hi u.toNNReal _ (measurable_physicalGenerator μ ν r hf)]
    change (∫ y, (r : ℝ) * unitJumpDrift K f y ∂(poissonizedKernel K (r * u.toNNReal) ∘ₘ m)) = _
    rw [integral_const_mul]
    simp only [G, Real.toNNReal_mul r.coe_nonneg, Real.toNNReal_coe]
  have h := boundedForwardEquation_poissonized K m f hf ⟨C, hC⟩ 0 (r*t)
  simp only [zero_add, poissonizedKernel_zero, Measure.id_comp] at h
  have hr' : (r : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  rw [heG]
  refine ⟨?_, ?_⟩
  · have hg : IntervalIntegrable G volume 0 (↑(r * t) : ℝ) := h.1
    have htg := hg.comp_mul_left (c := (r : ℝ))
    have he' : (↑(r * t) : ℝ) / (r : ℝ) = (t : ℝ) := by
      rw [NNReal.coe_mul, mul_comm (r : ℝ), mul_div_cancel_right₀ _ hr']
    rw [zero_div, he'] at htg
    exact htg.const_mul (r : ℝ)
  · rw [hi t f hf, intervalIntegral.integral_const_mul]
    have hs : (∫ ω in B, f (ω s) ∂L) = ∫ y, f y ∂m :=
      (integral_map (measurable_pi_apply s).aemeasurable hf.aestronglyMeasurable).symm
    rw [hs]
    have hscale := intervalIntegral.smul_integral_comp_mul_left G (a := 0) (b := (t : ℝ)) (r : ℝ)
    simp only [smul_eq_mul, mul_zero] at hscale
    rw [hscale]
    exact h.2

theorem physicalMartingale_wellposed (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r) :
    ∃! L : Measure (ℝ≥0 → PhysicalProfile μ), IsProbabilityMeasure L ∧
      L.map (fun ω ↦ ω 0) = Measure.dirac p ∧ PhysicalTestedMartingale μ ν r L := by
  let L := physicalCoordinateLaw μ ν p r
  let _ : IsProbabilityMeasure L := isProbabilityMeasure_physicalCoordinateLaw μ ν p hr
  have h0 := physicalCoordinateLaw_initial μ ν p hr
  have hm := physicalCoordinateLaw_testedMartingale μ ν p hr
  refine ⟨L, ⟨inferInstance, h0, hm⟩, ?_⟩
  rintro M ⟨hM, hM0, hMm⟩
  let _ : IsProbabilityMeasure M := hM
  exact physicalTestedMartingale_unique μ ν hr M L hMm hm (hM0.trans h0.symm)

end Rhone.Probability.SpatialLambda
