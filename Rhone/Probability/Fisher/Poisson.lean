/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.FinitePoissonCounts
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Fisher information of finite-site Poisson point counts -/

@[expose] public section

namespace Rhone.Probability.Fisher

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def poissonLogLikelihood (r : ι → ℝ≥0) (x : ι → ℕ) : ℝ :=
  ∑ i, ((x i : ℝ) * Real.log (r i) - (r i : ℝ) - Real.log ((x i).factorial : ℝ))

theorem poissonLogLikelihood_eq_log_mass (r : ι → ℝ≥0) (hr : ∀ i, 0 < r i)
    (x : ι → ℕ) :
    poissonLogLikelihood r x =
      Real.log ((Measure.pi (fun i => poissonMeasure (r i))).real {x}) := by
  classical
  have hm : (Measure.pi (fun i => poissonMeasure (r i))).real {x} =
      ∏ i, (poissonMeasure (r i)).real {x i} := by
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rw [hm, Real.log_prod (fun i _ => (poissonMeasure_real_singleton_pos (x i) (hr i)).ne')]
  unfold poissonLogLikelihood
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poissonMeasure_real_singleton,
    Real.log_div (mul_ne_zero (Real.exp_ne_zero _)
      (pow_ne_zero _ (NNReal.coe_ne_zero.mpr (hr i).ne')))
      (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ (NNReal.coe_ne_zero.mpr (hr i).ne')),
    Real.log_exp, Real.log_pow]
  ring

theorem hasDerivAt_poissonLogLikelihood (r : ℝ → ι → ℝ≥0) (dr : ι → ℝ) (θ : ℝ)
    (hr : ∀ i, 0 < r θ i)
    (hd : ∀ i, HasDerivAt (fun t => (r t i : ℝ)) (dr i) θ) (x : ι → ℕ) :
    HasDerivAt (fun t => poissonLogLikelihood (r t) x)
      (∑ i, dr i / (r θ i : ℝ) * ((x i : ℝ) - r θ i)) θ := by
  classical
  unfold poissonLogLikelihood
  apply HasDerivAt.fun_sum
  intro i _
  have hi := (((hd i).log (NNReal.coe_ne_zero.mpr (hr i).ne')).const_mul
    (x i : ℝ)).fun_sub (hd i)
  have hj := hi.sub_const (Real.log ((x i).factorial : ℝ))
  convert hj using 1
  field_simp [NNReal.coe_ne_zero.mpr (hr i).ne']

noncomputable def poissonScoreInformation (r : ℝ → ι → ℝ≥0) (θ : ℝ) : ℝ :=
  ∫ x, (deriv (fun t => poissonLogLikelihood (r t) x) θ) ^ 2
    ∂Measure.pi (fun i => poissonMeasure (r θ i))

theorem poissonScoreInformation_eq (r : ℝ → ι → ℝ≥0) (dr : ι → ℝ) (θ : ℝ)
    (hr : ∀ i, 0 < r θ i)
    (hd : ∀ i, HasDerivAt (fun t => (r t i : ℝ)) (dr i) θ) :
    poissonScoreInformation r θ = ∑ i, dr i ^ 2 / (r θ i : ℝ) := by
  classical
  let w : ι → ℝ := fun i => dr i / (r θ i : ℝ)
  let c : ℝ := ∑ i, w i * r θ i
  let X : (ι → ℕ) → ℝ := fun x => ∑ i, w i * (x i : ℝ)
  let ν := Measure.pi (fun i => poissonMeasure (r θ i))
  have hx : Integrable X ν := pi_poisson_integrable_weighted_count (r θ) w
  have hx2 : Integrable (fun x => X x ^ 2) ν :=
    pi_poisson_integrable_weighted_count_sq (r θ) w
  have hmean : (∫ x, X x ∂ν) = c := pi_poisson_integral_weighted_count (r θ) w
  have hsecond : (∫ x, X x ^ 2 ∂ν) = c ^ 2 + ∑ i, w i ^ 2 * r θ i :=
    pi_poisson_integral_weighted_count_sq (r θ) w
  have hs (x : ι → ℕ) : deriv (fun t => poissonLogLikelihood (r t) x) θ = X x - c := by
    rw [(hasDerivAt_poissonLogLikelihood r dr θ hr hd x).deriv]
    dsimp [X, c, w]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  unfold poissonScoreInformation
  change (∫ x, (deriv (fun t => poissonLogLikelihood (r t) x) θ) ^ 2 ∂ν) = _
  simp_rw [hs]
  have he (x : ι → ℕ) : (X x - c) ^ 2 = X x ^ 2 - 2 * c * X x + c ^ 2 := by ring
  simp_rw [he]
  rw [integral_add (hx2.sub' (hx.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub hx2 (hx.const_mul (2 * c)), integral_const_mul,
    hmean, hsecond, integral_const]
  simp only [probReal_univ, one_smul]
  have heq : (∑ i, w i ^ 2 * (r θ i : ℝ)) = ∑ i, dr i ^ 2 / (r θ i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]
    field_simp [NNReal.coe_ne_zero.mpr (hr i).ne']
  rw [← heq]
  ring

theorem integral_poisson_score_eq_zero (r : ℝ → ι → ℝ≥0) (dr : ι → ℝ) (θ : ℝ)
    (hr : ∀ i, 0 < r θ i)
    (hd : ∀ i, HasDerivAt (fun t => (r t i : ℝ)) (dr i) θ) :
    (∫ x, deriv (fun t => poissonLogLikelihood (r t) x) θ
      ∂Measure.pi (fun i => poissonMeasure (r θ i))) = 0 := by
  classical
  let w : ι → ℝ := fun i => dr i / (r θ i : ℝ)
  have hs (x : ι → ℕ) : deriv (fun t => poissonLogLikelihood (r t) x) θ =
      (∑ i, w i * (x i : ℝ)) - ∑ i, w i * r θ i := by
    rw [(hasDerivAt_poissonLogLikelihood r dr θ hr hd x).deriv]
    dsimp [w]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp_rw [hs]
  rw [integral_sub (pi_poisson_integrable_weighted_count (r θ) w) (integrable_const _),
    pi_poisson_integral_weighted_count, integral_const]
  simp
end Rhone.Probability.Fisher
