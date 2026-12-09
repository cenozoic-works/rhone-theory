/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.PoissonKernelDynkin
public import Mathlib.Probability.Kernel.WithDensity

/-! # Proportional jump drifts determine the rescaled Poissonized semigroup -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

theorem poissonizedKernel_eq_of_proportional_drift (H K : Kernel S S)
    [IsMarkovKernel H] [IsMarkovKernel K] (a : ℝ≥0) (ha : 0 < a)
    (h : ∀ (f : S → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∀ x, unitJumpDrift H f x = (a : ℝ) * unitJumpDrift K f x)
    (t : ℝ≥0) :
    poissonizedKernel H t = poissonizedKernel K (a * t) := by
  let P (u : ℝ≥0) := poissonizedKernel H (u / a)
  have hp : BoundedDynkinSolution K P := by
    intro f hf ⟨C, hC⟩ x u
    let G (v : ℝ) := ∫ y, unitJumpDrift H f y ∂poissonizedKernel H v.toNNReal x
    have hG : Continuous G := continuous_poissonizedKernel_integral H x
      (measurable_unitJumpDrift H hf) (unitJumpDrift_abs_le H hC)
    have haR : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
    have hfun : (fun v : ℝ ↦ ∫ y, unitJumpDrift K f y ∂P v.toNNReal x) =
        fun v ↦ (a : ℝ)⁻¹ * G ((a : ℝ)⁻¹ * v) := by
      funext v
      have htime : ((a : ℝ)⁻¹ * v).toNNReal = v.toNNReal / a := by
        rw [Real.toNNReal_mul (inv_nonneg.mpr a.coe_nonneg), ← NNReal.coe_inv,
          Real.toNNReal_coe, div_eq_mul_inv, mul_comm]
      rw [show G ((a : ℝ)⁻¹ * v) =
        ∫ y, unitJumpDrift H f y ∂P v.toNNReal x by simp only [G, P, htime]]
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        change unitJumpDrift K f y = (a : ℝ)⁻¹ * unitJumpDrift H f y
        rw [h f hf ⟨C, hC⟩ y, ← mul_assoc, inv_mul_cancel₀ haR.ne', one_mul])
    rw [hfun]
    refine ⟨((hG.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _, ?_⟩
    rw [intervalIntegral.integral_const_mul]
    have hscale := intervalIntegral.smul_integral_comp_mul_left G
      (a := (0 : ℝ)) (b := (u : ℝ)) ((a : ℝ)⁻¹)
    simp only [smul_eq_mul, mul_zero] at hscale
    rw [hscale, mul_comm, ← div_eq_mul_inv, ← NNReal.coe_div]
    exact poissonizedKernel_dynkin H hf hC x (u/a)
  have hp_add (s u : ℝ≥0) : P (s + u) = P u ∘ₖ P s := by
    simpa only [P, add_div] using poissonizedKernel_add H (s/a) (u/a)
  let _ (u : ℝ≥0) : IsMarkovKernel (P u) := poissonizedKernel_isMarkov H _
  have hz := boundedDynkinSolution_semigroup_unique K P hp hp_add (a*t)
  rwa [show P (a*t) = poissonizedKernel H t by simp [P, mul_comm a t, mul_div_cancel_right₀ _ ha.ne']] at hz

noncomputable def heldJumpKernel (K : Kernel S S) [IsMarkovKernel K] (a : ℝ≥0) : Kernel S S :=
  K.withDensity (fun _ _ ↦ (a : ℝ≥0∞)) +
    Kernel.id.withDensity (fun _ _ ↦ ((1-a : ℝ≥0) : ℝ≥0∞))

theorem heldJumpKernel_apply (K : Kernel S S) [IsMarkovKernel K] (a : ℝ≥0) (s : S) :
    heldJumpKernel K a s = (a : ℝ≥0∞) • K s +
      ((1-a : ℝ≥0) : ℝ≥0∞) • Measure.dirac s := by
  rw [heldJumpKernel, _root_.add_apply, Kernel.withDensity_apply _ measurable_const,
    Kernel.withDensity_apply _ measurable_const, Kernel.id_apply, withDensity_const, withDensity_const]

theorem isMarkovKernel_heldJumpKernel (K : Kernel S S) [IsMarkovKernel K] (a : ℝ≥0) (ha : a ≤ 1) :
    IsMarkovKernel (heldJumpKernel K a) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [heldJumpKernel_apply, Measure.add_apply _ _ Set.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, ← ENNReal.coe_add]
  rw [add_tsub_cancel_of_le ha, ENNReal.coe_one]

theorem unitJumpDrift_heldJumpKernel (K : Kernel S S) [IsMarkovKernel K]
    (a : ℝ≥0) (ha : a ≤ 1) {f : S → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ s, |f s| ≤ C) (s : S) :
    unitJumpDrift (heldJumpKernel K a) f s = (a : ℝ) * unitJumpDrift K f s := by
  have hi : Integrable f (K s) := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hC s))
  have hd : Integrable f (Measure.dirac s) := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hC s))
  unfold unitJumpDrift
  rw [heldJumpKernel_apply, integral_add_measure (hi.smul_measure ENNReal.coe_ne_top)
    (hd.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable]
  simp only [ENNReal.coe_toReal, smul_eq_mul, NNReal.coe_sub ha, NNReal.coe_one]
  ring

theorem poissonizedKernel_heldJumpKernel (K : Kernel S S) [IsMarkovKernel K]
    (a : ℝ≥0) (ha : 0 < a) (ha₁ : a ≤ 1) (t : ℝ≥0) :
    poissonizedKernel (heldJumpKernel K a) t = poissonizedKernel K (a*t) := by
  let _ := isMarkovKernel_heldJumpKernel K a ha₁
  exact poissonizedKernel_eq_of_proportional_drift (heldJumpKernel K a) K a ha
    (fun f hf ⟨C, hC⟩ s ↦ unitJumpDrift_heldJumpKernel K a ha₁ hf hC s) t

theorem poissonizedKernel_heldJumpKernel_zero (K : Kernel S S) [IsMarkovKernel K] (t : ℝ≥0) :
    poissonizedKernel (heldJumpKernel K 0) t = Kernel.id := by
  have hzero : heldJumpKernel K 0 = Kernel.id := by
    ext x A hA
    rw [heldJumpKernel_apply]
    simp [Kernel.id_apply]
  rw [hzero]
  ext x A hA
  rw [poissonizedKernel_apply_set _ _ _ hA]
  have hid : ∀ n : ℕ, (Kernel.id : Kernel S S) ^ n = Kernel.id := by
    intro n
    exact one_pow n
  simp [hid]

end Rhone.MarkovChain
