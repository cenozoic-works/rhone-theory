/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Weak convergence in probability on varying probability spaces -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]

private def vanishingExceptions : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n => (μ n).real {w | Sigma.mk n w ∉ s}) atTop (𝓝 0)}
  univ_sets := by
    simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun _ => measureReal_mono (fun _ hw hs => hw (hst hs)))
  inter_sets := by
    intro s t hs ht
    have hSum := hs.add ht
    simp only [add_zero] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
    have hEq : {w : Ω n | Sigma.mk n w ∉ s ∩ t} =
        {w | Sigma.mk n w ∉ s} ∪ {w | Sigma.mk n w ∉ t} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, not_and_or]
    rw [hEq]
    exact measureReal_union_le _ _

private theorem tendsto_vanishingExceptions_of_deviations
    (f : (n : ℕ) → Ω n → ℝ) (c : ℝ)
    (hf : ∀ ε > 0, Tendsto (fun n => (μ n).real {w | ε ≤ |f n w - c|}) atTop (𝓝 0)) :
    Tendsto (fun p : Σ n, Ω n => f p.1 p.2) (vanishingExceptions μ) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  change Tendsto (fun n => (μ n).real {w | ¬dist (f n w) c < ε}) atTop (𝓝 0)
  simpa only [not_lt, Real.dist_eq] using hf ε hε

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem integral_boundedContinuous_affine (ν : ProbabilityMeasure E)
    (φ : E →ᵇ ℝ) (a c : ℝ) :
    (∫ w, (c • (φ + BoundedContinuousFunction.const E a)) w ∂(ν : Measure E)) =
      c * ((∫ w, φ w ∂(ν : Measure E)) + a) := by
  change (∫ w, c * (φ w + a) ∂(ν : Measure E)) = _
  rw [integral_const_mul, integral_add]
  · simp
  · exact Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (ae_of_all _ φ.norm_coe_le_norm)
  · exact integrable_const a

theorem tendsto_measureReal_not_mem_weak_nhds_of_unit_tests
    (ν : (n : ℕ) → Ω n → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    (hTest : ∀ (φ : E →ᵇ ℝ), (∀ w, φ w ∈ Set.Icc 0 1) →
      ∀ ε > 0, Tendsto (fun n => (μ n).real {w | ε ≤
        |(∫ y, φ y ∂(ν n w : Measure E)) - ∫ y, φ y ∂(ν₀ : Measure E)|}) atTop (𝓝 0))
    {U : Set (ProbabilityMeasure E)} (hU : U ∈ 𝓝 ν₀) :
    Tendsto (fun n => (μ n).real {w | ν n w ∉ U}) atTop (𝓝 0) := by
  have hL : Tendsto (fun p : Σ n, Ω n => ν p.1 p.2) (vanishingExceptions μ) (𝓝 ν₀) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    let a := ‖φ‖ + 1
    have ha : 0 < a := by dsimp [a]; positivity
    let ψ : E →ᵇ ℝ := (1 / (2 * a)) • (φ + BoundedContinuousFunction.const E a)
    have hψ (w : E) : ψ w ∈ Set.Icc 0 1 := by
      have hw := φ.norm_coe_le_norm w
      rw [Real.norm_eq_abs] at hw
      obtain ⟨hlo, hhi⟩ := abs_le.mp hw
      change 0 ≤ (1 / (2 * a)) * (φ w + a) ∧ (1 / (2 * a)) * (φ w + a) ≤ 1
      rw [one_div_mul_eq_div]
      have ha' : 0 < 2 * a := by positivity
      exact ⟨div_nonneg (by dsimp [a]; linarith) ha'.le,
        (div_le_one ha').mpr (by dsimp [a]; linarith)⟩
    have hAffine (ρ : ProbabilityMeasure E) :
        2 * a * (∫ y, ψ y ∂(ρ : Measure E)) - a = ∫ y, φ y ∂(ρ : Measure E) := by
      dsimp only [ψ]
      rw [integral_boundedContinuous_affine]
      have ha' : 2 * a ≠ 0 := by positivity
      rw [← mul_assoc, mul_one_div_cancel ha', one_mul, add_sub_cancel_right]
    have h := tendsto_vanishingExceptions_of_deviations μ
      (fun n w => ∫ y, ψ y ∂(ν n w : Measure E)) (∫ y, ψ y ∂(ν₀ : Measure E)) (hTest ψ hψ)
    rw [← hAffine ν₀]
    exact ((h.const_mul (2 * a)).sub_const a).congr
      (fun p : Σ n, Ω n => hAffine (ν p.1 p.2))
  exact hL hU

end Rhone.Coalescent.PedigreeConditioning
