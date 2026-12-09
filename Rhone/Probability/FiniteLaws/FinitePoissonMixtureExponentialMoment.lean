/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Rhone.Probability.PoissonGeneratingFunction

/-! # Exponential moments of the total in a finite Poisson mixture -/

@[expose] public section

namespace Rhone.Probability

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι]

private theorem integrable_pow_poissonMeasure' (r : ℝ≥0) (z : ℝ) :
    Integrable (fun k : ℕ => z ^ k) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hs := (Real.summable_pow_div_factorial ((r : ℝ) * |z|)).mul_left (Real.exp (-(r : ℝ)))
  refine hs.congr fun k => ?_
  rw [norm_pow, Real.norm_eq_abs, mul_pow]
  ring

theorem independentPoissonCountRow_integrable_exp_total (θ : ℝ≥0) (s : ℝ) (x : ι → ℝ) :
    Integrable (fun k : ι → ℕ => Real.exp (s * (∑ i, (k i : ℝ))))
      (independentPoissonCountRow θ x) := by
  let r (i : ι) := θ * Real.toNNReal (x i)
  have hm : Measurable (fun n : ℕ => Real.exp s ^ n) := Measurable.of_discrete
  have ht : Measurable (fun k : ι → ℕ => ∑ i, k i) := Measurable.of_discrete
  have h := integrable_pow_poissonMeasure' (∑ i, r i) (Real.exp s)
  rw [← pi_poisson_map_sum r] at h
  have h' := (integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mp h
  apply h'.congr
  refine Eventually.of_forall fun k => ?_
  change Real.exp s ^ (∑ i, k i) = _
  rw [← Real.exp_nat_mul, Nat.cast_sum, mul_comm]

theorem independentPoissonCountRow_integral_exp_total (θ : ℝ≥0) (s : ℝ) (x : ι → ℝ) :
    (∫ k : ι → ℕ, Real.exp (s * (∑ i, (k i : ℝ))) ∂independentPoissonCountRow θ x) =
      Real.exp (((θ : ℝ) * (Real.exp s - 1)) * ∑ i, max (x i) 0) := by
  let r (i : ι) := θ * Real.toNNReal (x i)
  have h (k : ι → ℕ) : Real.exp (s * (∑ i, (k i : ℝ))) =
      Real.exp s ^ (∑ i, k i) := by
    rw [← Real.exp_nat_mul, Nat.cast_sum, mul_comm]
  simp_rw [h]
  rw [independentPoissonCountRow, pi_poisson_integral_pow_sum]
  simp only [NNReal.coe_mul, Real.coe_toNNReal', ← mul_sum]
  congr 1
  ring

theorem finitePoissonCountMixture_integrable_exp_total (θ : ℝ≥0) (s : ℝ)
    (μ : ProbabilityMeasure (ι → ℝ))
    (h : Integrable (fun x => Real.exp (((θ : ℝ) * (Real.exp s - 1)) * ∑ i, max (x i) 0))
      μ.toMeasure) :
    Integrable (fun k : ι → ℕ => Real.exp (s * (∑ i, (k i : ℝ))))
      (finitePoissonCountMixture θ μ).toMeasure ∧
    (∫ k : ι → ℕ, Real.exp (s * (∑ i, (k i : ℝ))) ∂(finitePoissonCountMixture θ μ).toMeasure) =
      ∫ x, Real.exp (((θ : ℝ) * (Real.exp s - 1)) * ∑ i, max (x i) 0) ∂μ.toMeasure := by
  let G (k : ι → ℕ) := Real.exp (s * (∑ i, (k i : ℝ)))
  let H (x : ι → ℝ) := Real.exp (((θ : ℝ) * (Real.exp s - 1)) * ∑ i, max (x i) 0)
  let K := finitePoissonCountKernel (ι := ι) θ
  have hG : Measurable G := Measurable.of_discrete
  have hG₀ : ∀ k, 0 ≤ G k := fun _ => (Real.exp_pos _).le
  have hH₀ : ∀ x, 0 ≤ H x := fun _ => (Real.exp_pos _).le
  have heq : (∫⁻ k, ENNReal.ofReal (G k) ∂(finitePoissonCountMixture θ μ).toMeasure) =
      ∫⁻ x, ENNReal.ofReal (H x) ∂μ.toMeasure := by
    change (∫⁻ k, ENNReal.ofReal (G k) ∂μ.toMeasure.bind K) = _
    have hG' : Measurable (fun k => ENNReal.ofReal (G k)) := ENNReal.measurable_ofReal.comp hG
    rw [Measure.lintegral_bind (m := μ.toMeasure) (μ := K)
      (f := fun k => ENNReal.ofReal (G k)) K.aemeasurable hG'.aemeasurable]
    apply lintegral_congr
    intro x
    have h₁ : Integrable G (K x) := independentPoissonCountRow_integrable_exp_total θ s x
    rw [← ofReal_integral_eq_lintegral_ofReal h₁ (Eventually.of_forall hG₀)]
    congr 1
    exact independentPoissonCountRow_integral_exp_total θ s x
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall hH₀)] at heq
  have hInt : Integrable G (finitePoissonCountMixture θ μ).toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable
      (Eventually.of_forall hG₀)).mp (heq.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hG₀)] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hG₀) (integral_nonneg hH₀)).mp heq

end Rhone.Probability
