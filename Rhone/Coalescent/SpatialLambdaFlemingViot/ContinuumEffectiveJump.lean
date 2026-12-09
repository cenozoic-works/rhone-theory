/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumJumpRate
public import Rhone.MarkovChain.JumpProcesses.ExponentialPathExistence

/-! # Uniformization of the spatial ancestral jump rates -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset Rhone.MarkovChain
open scoped ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {S : Type*} [MeasurableSpace S]

noncomputable def uniformizedJumpKernel (K : Kernel S S) [IsFiniteKernel K] (r : ℝ≥0) : Kernel S S :=
  K.withDensity (fun _ _ ↦ (r : ℝ≥0∞)⁻¹) +
    Kernel.id.withDensity (fun s _ ↦ 1 - (r : ℝ≥0∞)⁻¹ * K s Set.univ)

theorem uniformizedJumpKernel_apply (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (s : S) :
    uniformizedJumpKernel K r s = (r : ℝ≥0∞)⁻¹ • K s +
      (1 - (r : ℝ≥0∞)⁻¹ * K s Set.univ) • Measure.dirac s := by
  have h : Measurable (fun q : S × S ↦ 1 - (r : ℝ≥0∞)⁻¹ * K q.1 Set.univ) :=
    measurable_const.sub (measurable_const.mul ((Kernel.measurable_coe K MeasurableSet.univ).comp measurable_fst))
  rw [uniformizedJumpKernel, _root_.add_apply, Kernel.withDensity_apply _ measurable_const,
    Kernel.withDensity_apply _ h, Kernel.id_apply, withDensity_const, withDensity_const]

theorem isMarkovKernel_uniformizedJumpKernel (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (hr : 0 < r) (hK : ∀ s, K s Set.univ ≤ r) :
    IsMarkovKernel (uniformizedJumpKernel K r) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  have hle : (r : ℝ≥0∞)⁻¹ * K s Set.univ ≤ 1 := by
    calc
      _ ≤ (r : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) := by gcongr; exact hK s
      _ = _ := ENNReal.inv_mul_cancel (by exact_mod_cast hr.ne') ENNReal.coe_ne_top
  rw [uniformizedJumpKernel_apply K r s, Measure.add_apply _ _ Set.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ s), mul_one]
  exact add_tsub_cancel_of_le hle

theorem uniformizedJumpKernel_offDiagonal (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (hr : 0 < r) (s : S) {B : Set S} (hB : MeasurableSet B) (hs : s ∉ B) :
    (r : ℝ≥0∞) * uniformizedJumpKernel K r s B = K s B := by
  rw [uniformizedJumpKernel_apply, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, dirac_apply' _ hB, Set.indicator_of_notMem hs]
  simp only [smul_eq_mul, mul_zero, add_zero, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by exact_mod_cast hr.ne') ENNReal.coe_ne_top, one_mul]

noncomputable def uniformizedJumpTransition (K : Kernel S S) [IsFiniteKernel K]
    (r t : ℝ≥0) : Kernel S S :=
  poissonizedKernel (uniformizedJumpKernel K r) (r * t)

theorem isMarkovKernel_uniformizedJumpTransition (K : Kernel S S) [IsFiniteKernel K]
    (r t : ℝ≥0) (hr : 0 < r) (hK : ∀ s, K s Set.univ ≤ r) :
    IsMarkovKernel (uniformizedJumpTransition K r t) := by
  let _ := isMarkovKernel_uniformizedJumpKernel K r hr hK
  unfold uniformizedJumpTransition
  infer_instance

@[simp] theorem uniformizedJumpTransition_zero (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) : uniformizedJumpTransition K r 0 = Kernel.id := by
  simp [uniformizedJumpTransition]

theorem uniformizedJumpTransition_add (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (hr : 0 < r) (hK : ∀ x, K x Set.univ ≤ r) (s t : ℝ≥0) :
    uniformizedJumpTransition K r (s + t) =
      uniformizedJumpTransition K r t ∘ₖ uniformizedJumpTransition K r s := by
  let _ := isMarkovKernel_uniformizedJumpKernel K r hr hK
  simpa only [uniformizedJumpTransition, mul_add] using
    poissonizedKernel_add (uniformizedJumpKernel K r) (r * s) (r * t)

noncomputable def uniformizedJumpProcess (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (hr : 0 < r) (hK : ∀ s, K s Set.univ ≤ r) : DiscreteProcess S where
  step := uniformizedJumpKernel K r
  isMarkov := isMarkovKernel_uniformizedJumpKernel K r hr hK

theorem uniformizedJumpProcess_transition (K : Kernel S S) [IsFiniteKernel K]
    (r : ℝ≥0) (hr : 0 < r) (hK : ∀ s, K s Set.univ ≤ r) (x : S)
    (s t : ℝ≥0) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet[kernelPathPast s] B) :
    (((uniformizedJumpProcess K r hr hK).exponentialClockPathLaw x r).restrict B).map
        (fun ω ↦ ω (s + t)) =
      uniformizedJumpTransition K r t ∘ₘ
        (((uniformizedJumpProcess K r hr hK).exponentialClockPathLaw x r).restrict B).map
          (fun ω ↦ ω s) :=
  (uniformizedJumpProcess K r hr hK).exponentialClockPathLaw_transition x hr s t hB

theorem exists_dominatingJumpClock (K : Kernel S S) [IsFiniteKernel K] :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ s, K s Set.univ ≤ r := by
  obtain ⟨C, hC, hbound⟩ := (inferInstance : IsFiniteKernel K).exists_univ_le
  refine ⟨C.toNNReal + 1, by positivity, fun s ↦ (hbound s).trans ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC.ne]
  exact le_self_add

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [SigmaFinite ν]

theorem exists_affectedAncestorJumpProcess
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R) :
    ∃ (r : ℝ≥0) (P : DiscreteProcess (AncestorState L X)), 0 < r ∧
      (∀ x, IsProbabilityMeasure (P.exponentialClockPathLaw x r)) ∧
      ∀ (s : AncestorState L X) (B : Set (AncestorState L X)), MeasurableSet B → s ∉ B →
        (r : ℝ≥0∞) * P.step s B = affectedAncestorKernel μ ν s B := by
  let K := affectedAncestorKernel (L := L) μ ν
  let _ : IsFiniteKernel K := isFiniteKernel_affectedAncestorKernel μ ν R hR hhit
  obtain ⟨r, hr, hK⟩ := exists_dominatingJumpClock K
  let P := uniformizedJumpProcess K r hr hK
  exact ⟨r, P, hr, fun x ↦ P.isProbabilityMeasure_exponentialClockPathLaw x hr,
    fun s _ hB hs ↦ uniformizedJumpKernel_offDiagonal K r hr s hB hs⟩

end Rhone.Probability.SpatialLambda
