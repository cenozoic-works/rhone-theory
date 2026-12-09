/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.AbsorptionPolynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy limit of neutral Wright–Fisher absorption polynomials -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial Filter Topology Set

theorem wfAbsorptionPolynomial_eval_eq_partial_log_series
    (n : ℕ) (z : ℝ) :
    (wfAbsorptionPolynomial n).eval z =
      2 * ((1 - z) *
          (∑ k ∈ Finset.range n, z ^ (k + 1) / ((k : ℝ) + 1)) +
        z * (∑ k ∈ Finset.range n,
          (1 - z) ^ (k + 1) / ((k : ℝ) + 1)) -
        (wfInteriorPolynomial (n + 1)).eval z / ((n : ℝ) + 1)) := by
  have hstep (k : ℕ) : (wfAbsorptionPolynomial (k + 1)).eval z =
      (wfAbsorptionPolynomial k).eval z +
        2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          (wfInteriorPolynomial (k + 2)).eval z := by
    simp only [wfAbsorptionPolynomial, Finset.sum_range_succ, eval_add, eval_mul, eval_C]
  induction n with
  | zero => simp [wfAbsorptionPolynomial, wfInteriorPolynomial]
  | succ n ih =>
    rw [hstep, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one, wfInteriorPolynomial,
      eval_sub, eval_one, eval_pow, eval_X]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn11 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    simp only [pow_succ]
    ring

/-- Source: durrett2008, “Example 7.19”; durrett2008, sec. 7.6, p. 275. -/
theorem tendsto_wfAbsorptionPolynomial_eval {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (wfAbsorptionPolynomial n).eval z) atTop
      (𝓝 (-2 * (z * Real.log z + (1 - z) * Real.log (1 - z)))) := by
  by_cases hz0 : z = 0
  · subst z
    simp [wfAbsorptionPolynomial, wfInteriorPolynomial, eval_finsetSum]
  by_cases hz1 : z = 1
  · subst z
    simp [wfAbsorptionPolynomial, wfInteriorPolynomial, eval_finsetSum]
  have hzI : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩
  have hseries (y : ℝ) (hy : |y| < 1) :
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        y ^ (k + 1) / ((k : ℝ) + 1)) atTop (𝓝 (-Real.log (1 - y))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Real.hasSum_pow_div_log_of_abs_lt_one hy).tendsto_sum_nat
  have hleft := hseries z (by simpa only [abs_of_nonneg hz.1] using hzI.2)
  have hright : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      (1 - z) ^ (k + 1) / ((k : ℝ) + 1)) atTop (𝓝 (-Real.log z)) := by
    have hcancel : 1 - (1 - z) = z := by ring
    simpa only [hcancel] using hseries (1 - z)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith [hzI.1])
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrem : Tendsto (fun n : ℕ =>
      (wfInteriorPolynomial (n + 1)).eval z / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_wfInteriorPolynomial_eval hz).mul hinv
  have h := (((hleft.const_mul (1 - z)).add (hright.const_mul z)).sub hrem).const_mul 2
  convert h using 1
  · funext n
    exact wfAbsorptionPolynomial_eval_eq_partial_log_series n z
  · ring_nf

end Rhone.Diffusion
