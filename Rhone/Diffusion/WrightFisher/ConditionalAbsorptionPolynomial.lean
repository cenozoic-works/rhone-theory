/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.AbsorptionEntropy
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Conditional Wright–Fisher absorption polynomials -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable def wfConditionalAbsorptionPolynomial (n : ℕ) : ℝ[X] :=
  C 2 * (1 - X) *
    ∑ k ∈ Finset.range n, C (1 / ((k : ℝ) + 1)) * X ^ k

noncomputable def wfConditionalOccupationPolynomial (n : ℕ) : ℝ[X] :=
  1 - X ^ n + C (n : ℝ) * X ^ (n - 1) * (1 - X)

theorem wfConditionalAbsorptionPolynomial_bounds (n : ℕ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    (wfConditionalAbsorptionPolynomial n).eval z ∈ Icc (0 : ℝ) 2 := by
  have hgeom : ∀ n : ℕ, (1 - z) * (∑ k ∈ Finset.range n, z ^ k) = 1 - z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  simp only [wfConditionalAbsorptionPolynomial, eval_mul, eval_C, eval_sub, eval_one,
    eval_X, eval_finsetSum, eval_pow, Set.mem_Icc]
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) * z ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg hz.1 k)
  have hsumle : (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) * z ^ k) ≤
      ∑ k ∈ Finset.range n, z ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_of_le_one_left (pow_nonneg hz.1 k)
    exact (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz.2)) hsum0
  · have h := mul_le_mul_of_nonneg_left hsumle (sub_nonneg.mpr hz.2)
    rw [hgeom] at h
    nlinarith [pow_nonneg hz.1 n]

theorem wfConditionalOccupationPolynomial_bounds (n : ℕ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    (wfConditionalOccupationPolynomial n).eval z ∈ Icc (0 : ℝ) 2 := by
  have hgeom : ∀ n : ℕ, (1 - z) * (∑ k ∈ Finset.range n, z ^ k) = 1 - z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum : (n : ℝ) * z ^ (n - 1) ≤ ∑ k ∈ Finset.range n, z ^ k := by
    calc
      _ = ∑ _k ∈ Finset.range n, z ^ (n - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk =>
        pow_le_pow_of_le_one hz.1 hz.2 (by have := Finset.mem_range.mp hk; omega)
  have h := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hz.2)
  rw [hgeom] at h
  have hp : z ^ n ≤ 1 := pow_le_one₀ hz.1 hz.2
  simp only [wfConditionalOccupationPolynomial, eval_add, eval_sub, eval_one, eval_pow,
    eval_X, eval_mul, eval_C, Set.mem_Icc]
  constructor
  · exact add_nonneg (sub_nonneg.mpr hp)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hz.1 _))
        (sub_nonneg.mpr hz.2))
  · nlinarith [pow_nonneg hz.1 n]

theorem wfSelectionMutationGenerator_wfConditionalAbsorptionPolynomial
    (n : ℕ) (z : ℝ) :
    wfSelectionMutationGenerator 0 2 0
      (fun y => (wfConditionalAbsorptionPolynomial n).eval y) z =
      -(wfConditionalOccupationPolynomial n).eval z := by
  have hlin (p q : ℝ[X]) (c : ℝ) :
      wfSelectionMutationGenerator 0 2 0 (fun y => (p + C c * q).eval y) z =
        wfSelectionMutationGenerator 0 2 0 (fun y => p.eval y) z +
          c * wfSelectionMutationGenerator 0 2 0 (fun y => q.eval y) z := by
    unfold wfSelectionMutationGenerator
    rw [wfGenerator_eval, wfGenerator_eval, wfGenerator_eval, Polynomial.deriv,
      Polynomial.deriv, Polynomial.deriv]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_add, eval_mul, eval_C]
    ring
  have hsub (p q : ℝ[X]) :
      wfSelectionMutationGenerator 0 2 0 (fun y => (p - q).eval y) z =
        wfSelectionMutationGenerator 0 2 0 (fun y => p.eval y) z -
          wfSelectionMutationGenerator 0 2 0 (fun y => q.eval y) z := by
    unfold wfSelectionMutationGenerator
    rw [wfGenerator_eval, wfGenerator_eval, wfGenerator_eval, Polynomial.deriv,
      Polynomial.deriv, Polynomial.deriv]
    simp only [derivative_sub, eval_sub]
    ring
  have hstep (k : ℕ) : wfConditionalAbsorptionPolynomial (k + 1) =
      wfConditionalAbsorptionPolynomial k +
        C (2 / ((k : ℝ) + 1)) * (X ^ k - X ^ (k + 1)) := by
    simp only [wfConditionalAbsorptionPolynomial, Finset.sum_range_succ]
    rw [mul_add]
    congr 1
    have hc : C (2 / ((k : ℝ) + 1)) = C (2 : ℝ) * C (1 / ((k : ℝ) + 1)) := by
      rw [← map_mul]
      congr 1
      ring
    rw [hc, pow_succ]
    norm_num only [map_ofNat]
    ring
  induction n with
  | zero => simp [wfConditionalAbsorptionPolynomial, wfConditionalOccupationPolynomial,
      wfSelectionMutationGenerator, wfGenerator]
  | succ n ih =>
    rw [hstep, hlin, ih, hsub, wfSelectionMutationGenerator_monomial,
      wfSelectionMutationGenerator_monomial]
    cases n with
    | zero => norm_num [wfConditionalOccupationPolynomial, wfMomentRate]; ring
    | succ n =>
      simp only [wfConditionalOccupationPolynomial, eval_add, eval_sub, eval_one,
        eval_mul, eval_C, eval_pow, eval_X, Nat.succ_sub_one, wfMomentRate,
        Nat.cast_add, Nat.cast_one]
      have hn : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      simp only [pow_succ]
      ring

theorem tendsto_wfConditionalOccupationPolynomial_eval {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (wfConditionalOccupationPolynomial n).eval z) atTop
      (𝓝 ((Iio (1 : ℝ)).indicator (fun _ : ℝ => 1) z)) := by
  by_cases hz1 : z = 1
  · subst z
    simp [wfConditionalOccupationPolynomial]
  have hzlt : z < 1 := lt_of_le_of_ne hz.2 hz1
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 hzlt
  have hn := tendsto_self_mul_const_pow_of_lt_one hz.1 hzlt
  have htail : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * z ^ n * (1 - z)) atTop (𝓝 0) := by
    convert (hn.add hp).mul_const (1 - z) using 1 <;> simp [add_mul]
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := (hc.sub (hp.comp (tendsto_add_atTop_nat 1))).add htail
  have hshift : Tendsto (fun n : ℕ => (wfConditionalOccupationPolynomial (n + 1)).eval z)
      atTop (𝓝 (1 : ℝ)) := by
    simpa [wfConditionalOccupationPolynomial] using hh
  simpa [hzlt] using (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Source: durrett2008, “Theorem 7.17”; durrett2008, sec. 7.9, Thm 7.17, eq. (7.55), p. 288. -/
theorem tendsto_wfConditionalAbsorptionPolynomial_eval {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => (wfConditionalAbsorptionPolynomial n).eval z) atTop
      (𝓝 (-2 * (1 - z) * Real.log (1 - z) / z)) := by
  by_cases hz1 : z = 1
  · subst z
    simp [wfConditionalAbsorptionPolynomial]
  have hzlt : z < 1 := lt_of_le_of_ne hz.2 hz1
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |z| < 1 by rw [abs_of_pos hz.1]; exact hzlt)).tendsto_sum_nat
  have hrewrite (n : ℕ) : (wfConditionalAbsorptionPolynomial n).eval z =
      (2 * (1 - z) / z) *
        (∑ k ∈ Finset.range n, z ^ (k + 1) / ((k : ℝ) + 1)) := by
    simp only [wfConditionalAbsorptionPolynomial, eval_mul, eval_C, eval_sub, eval_one,
      eval_X, eval_finsetSum, eval_pow]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [ne_of_gt hz.1, hk0]
  have h := hs.const_mul (2 * (1 - z) / z)
  convert h using 1
  · funext n
    exact hrewrite n
  · ring_nf

end Rhone.Diffusion
