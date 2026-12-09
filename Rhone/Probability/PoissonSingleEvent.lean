/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.FinitePoissonCounts
public import Rhone.Probability.PoissonGeneratingFunction

/-! # Zero, one, and multiple events in a finite Poisson race -/

@[expose] public section

namespace Rhone.Probability

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem poisson_measureReal_ge_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {j : ℕ | 2 ≤ j} ≤ (r : ℝ) ^ 2 / 2 := by
  let B : Set ℕ := {j | 2 ≤ j}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hfi : Integrable (B.indicator (fun _ : ℕ => (2 : ℝ))) (poissonMeasure r) :=
    (integrable_const 2).indicator hB
  have hbi : Integrable (fun j : ℕ => (j : ℝ) ^ 2 - (j : ℝ)) (poissonMeasure r) :=
    (poisson_integrable_count_sq r).sub (poisson_integrable_count r)
  have h := integral_mono hfi hbi (fun j => by
    by_cases hj : j ∈ B
    · rw [Set.indicator_of_mem hj]
      have h₂ : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j from hj)
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 2 by linarith)
        (show 0 ≤ (j : ℝ) + 1 by positivity)]
    · rw [Set.indicator_of_notMem hj]
      have he : j = 0 ∨ j = 1 := by
        change ¬2 ≤ j at hj
        omega
      rcases he with rfl | rfl <;> norm_num)
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul,
    integral_sub (poisson_integrable_count_sq r) (poisson_integrable_count r),
    poisson_integral_count_sq, poisson_integral_count] at h
  change (poissonMeasure r).real B ≤ _
  linarith

private theorem pi_poisson_real_singleton {ι : Type*} [Fintype ι]
    (r : ι → ℝ≥0) (c : ι → ℕ) :
    (Measure.pi (fun j => poissonMeasure (r j))).real {c} =
      ∏ j, (poissonMeasure (r j)).real {c j} := by
  have he : ({c} : Set (ι → ℕ)) = Set.pi Set.univ (fun j => {c j}) := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h => congrFun h, funext⟩
  rw [measureReal_def, he, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem pi_poisson_real_zero {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    (Measure.pi (fun j => poissonMeasure (r j))).real {fun _ => 0} =
      Real.exp (-(∑ i, (r i : ℝ))) := by
  rw [pi_poisson_real_singleton]
  simp only [poissonMeasure_real_singleton, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one, ← Real.exp_sum, sum_neg_distrib]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem pi_poisson_real_single_event {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ≥0) (a : ι) :
    (Measure.pi (fun j => poissonMeasure (r j))).real {fun i => if i = a then (1 : ℕ) else 0} =
      Real.exp (-(∑ i, (r i : ℝ))) * (r a : ℝ) := by
  rw [pi_poisson_real_singleton]
  have he (i : ι) :
      (poissonMeasure (r i)).real {if i = a then (1 : ℕ) else 0} =
        Real.exp (-(r i : ℝ)) * if i = a then (r i : ℝ) else 1 := by
    rw [poissonMeasure_real_singleton]
    by_cases h : i = a
    · subst i
      simp
    · simp [h]
  simp_rw [he]
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
  simp

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem pi_poisson_measureReal_two_events_le {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    (Measure.pi (fun j => poissonMeasure (r j))).real {c | 2 ≤ ∑ i, c i} ≤
      (∑ i, (r i : ℝ)) ^ 2 / 2 := by
  let f (c : ι → ℕ) := ∑ i, c i
  have hf : Measurable f := measurable_of_countable _
  have hB : MeasurableSet {j : ℕ | 2 ≤ j} := MeasurableSet.of_discrete
  change (Measure.pi (fun j => poissonMeasure (r j))).real (f ⁻¹' {j | 2 ≤ j}) ≤ _
  rw [← map_measureReal_apply hf hB, pi_poisson_map_sum, ← NNReal.coe_sum]
  exact poisson_measureReal_ge_two_le _

end Rhone.Probability
