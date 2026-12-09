/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalGenerator
public import Rhone.MarkovChain.JumpProcesses.BoundedPathMartingale

/-! # Cylindrical uniqueness for the finite-activity physical SLFV martingale problem -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open scoped NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def physicalIntensityPath {S : Type*} (r : ℝ≥0) (ω : ℝ≥0 → S) (a : ℝ≥0) : S := ω (a / r)

private theorem measurable_physicalIntensityPath {S : Type*} [MeasurableSpace S] (r : ℝ≥0) :
    Measurable (physicalIntensityPath (S := S) r) :=
  Measurable.of_eval fun a ↦ measurable_pi_apply (a / r)

def restorePhysicalTime {S : Type*} (r : ℝ≥0) (ω : ℝ≥0 → S) (t : ℝ≥0) : S := ω (r * t)

private theorem measurable_restorePhysicalTime {S : Type*} [MeasurableSpace S] (r : ℝ≥0) :
    Measurable (restorePhysicalTime (S := S) r) :=
  Measurable.of_eval fun a ↦ measurable_pi_apply (r * a)

private theorem restore_comp_intensity {S : Type*} {r : ℝ≥0} (hr : 0 < r) :
    restorePhysicalTime (S := S) r ∘ physicalIntensityPath r = id := by
  funext ω t
  change ω (r * t / r) = ω t
  rw [mul_comm r t, mul_div_cancel_right₀ _ hr.ne']

def PhysicalTestedMartingale (r : ℝ≥0) (L : Measure (ℝ≥0 → PhysicalProfile μ)) : Prop :=
  BoundedTestedMartingale (physicalStep μ ν) (L.map (physicalIntensityPath r))

theorem physicalTestedMartingale_unique {r : ℝ≥0} (hr : 0 < r)
    (L M : Measure (ℝ≥0 → PhysicalProfile μ)) [IsProbabilityMeasure L] [IsProbabilityMeasure M]
    (hL : PhysicalTestedMartingale μ ν r L) (hM : PhysicalTestedMartingale μ ν r M)
    (h0 : L.map (fun ω ↦ ω 0) = M.map (fun ω ↦ ω 0)) : L = M := by
  let L' := L.map (physicalIntensityPath r)
  let M' := M.map (physicalIntensityPath r)
  have hm := measurable_physicalIntensityPath (S := PhysicalProfile μ) r
  let _ : IsProbabilityMeasure L' := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure M' := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h0' : L'.map (fun ω ↦ ω 0) = M'.map (fun ω ↦ ω 0) := by
    unfold L' M'
    rw [Measure.map_map (measurable_pi_apply 0) hm, Measure.map_map (measurable_pi_apply 0) hm]
    simpa only [Function.comp_def, physicalIntensityPath, zero_div] using h0
  have h := boundedPathMartingale_unique (physicalStep μ ν) L' M'
    (boundedPathMartingale_of_tested _ _ hL) (boundedPathMartingale_of_tested _ _ hM) h0'
  have he := congrArg (fun N : Measure (ℝ≥0 → PhysicalProfile μ) ↦ N.map (restorePhysicalTime r)) h
  simpa only [L', M', Measure.map_map (measurable_restorePhysicalTime r) hm,
    restore_comp_intensity hr, Measure.map_id] using he

private theorem restore_measurable_past {S : Type*} [MeasurableSpace S] (r s : ℝ≥0) :
    Measurable[kernelPathPast (S := S) (r * s), kernelPathPast (S := S) s]
      (restorePhysicalTime r) := by
  apply Measurable.of_comap_le
  conv_lhs => unfold kernelPathPast
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact (measurable_eval_kernelPathPast (S := S) (mul_le_mul_of_nonneg_left u.2 (zero_le : 0 ≤ r))).comap_le

theorem physicalTestedMartingale_transition {r : ℝ≥0} (hr : 0 < r)
    (L : Measure (ℝ≥0 → PhysicalProfile μ)) [IsProbabilityMeasure L]
    (hL : PhysicalTestedMartingale μ ν r L) (s t : ℝ≥0)
    {B : Set (ℝ≥0 → PhysicalProfile μ)} (hB : MeasurableSet[kernelPathPast s] B) :
    (L.restrict B).map (fun ω ↦ ω (s + t)) =
      physicalTransition μ ν r t ∘ₘ (L.restrict B).map (fun ω ↦ ω s) := by
  let B' := restorePhysicalTime r ⁻¹' B
  let L' := L.map (physicalIntensityPath r)
  have hm := measurable_physicalIntensityPath (S := PhysicalProfile μ) r
  let _ : IsProbabilityMeasure L' := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hB' : MeasurableSet[kernelPathPast (r * s)] B' := (restore_measurable_past r s) hB
  have hBm : MeasurableSet B' := kernelPathPast_le (r * s) B' hB'
  have he (u : ℝ≥0) :
      (L'.restrict B').map (fun ω ↦ ω (r * u)) =
        (L.restrict B).map (fun ω ↦ ω u) := by
    unfold L'
    rw [Measure.restrict_map_of_aemeasurable hm.aemeasurable hBm,
      Measure.map_map (measurable_pi_apply _) hm]
    have hpre : physicalIntensityPath r ⁻¹' B' = B := by
      rw [show physicalIntensityPath r ⁻¹' B' = (restorePhysicalTime r ∘ physicalIntensityPath r) ⁻¹' B from rfl,
        restore_comp_intensity hr, Set.preimage_id]
    have hcomp : (fun ω : ℝ≥0 → PhysicalProfile μ ↦ ω (r * u)) ∘
        physicalIntensityPath r = fun ω ↦ ω u := by
      funext ω
      change ω (r * u / r) = ω u
      rw [mul_comm r u, mul_div_cancel_right₀ _ hr.ne']
    rw [hpre, hcomp]
  have h := boundedPathMartingale_transition (physicalStep μ ν) L'
    (boundedPathMartingale_of_tested _ _ hL) (r * s) (r * t) hB'
  rw [← mul_add, he (s + t), he s] at h
  exact h

end Rhone.Probability.SpatialLambda
