/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality
public import Rhone.Diffusion.GeneratorC2

/-!
# Polynomial generator approximation of lower boundary occupation -/

@[expose] public section
namespace Rhone.Diffusion
open Polynomial Filter Topology Set

theorem wrightFisher_lowerOccupation_polynomial_approximation (s theta1 theta2 : ℝ) :
    let p : ℕ → ℝ[X] := fun n =>
      Polynomial.C (1 / ((n : ℝ) + 1)) * (1 - (1 - Polynomial.X) ^ (n + 1))
    (∀ n : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (p n).eval z ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ∧
        ‖wfSelectionMutationGenerator s theta1 theta2 (fun y => (p n).eval y) z‖ ≤
          |s| + |theta1| / 2 + |theta2| / 2 + 1 / 2) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto
          (fun n => wfSelectionMutationGenerator s theta1 theta2
            (fun y => (p n).eval y) z) Filter.atTop
          (nhds (theta1 / 2 * ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) z))) := by
  intro p
  have hlinear (a : ℝ) (q : ℝ[X]) (z : ℝ) :
      wfSelectionMutationGenerator s theta1 theta2 (fun y => (C a * (1-q)).eval y) z =
        -a * wfSelectionMutationGenerator s theta1 theta2 (fun y => q.eval y) z := by
    rw [wfSelectionMutationGenerator, wfSelectionMutationGenerator,
      wfGenerator_eval, wfGenerator_eval, Polynomial.deriv, Polynomial.deriv]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_one,
      zero_mul, zero_sub, zero_add, derivative_neg, eval_mul, eval_C, eval_neg]
    ring
  have hgen (n : ℕ) (z : ℝ) :
      wfSelectionMutationGenerator s theta1 theta2 (fun y => (p n).eval y) z =
        s*z*(1-z)^(n+1) + theta1/2*(1-z)^(n+1) -
          theta2/2*z*(1-z)^n - (n : ℝ)/2*z*(1-z)^n := by
    change wfSelectionMutationGenerator s theta1 theta2
      (fun y => (C (1/((n : ℝ)+1)) * (1-(1-X)^(n+1))).eval y) z = _
    rw [hlinear]
    have hm := wfSelectionMutationGenerator_reflected_monomial s theta1 theta2 (n+1) z
    simp only [eval_pow, eval_X, eval_sub, eval_one] at hm ⊢
    rw [hm]
    simp only [wfMomentRate, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    simp only [pow_succ]
    ring
  have hnBound (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      (n : ℝ)*z*(1-z)^n ≤ 1 := by
    have ha0 : 0 ≤ 1-z := sub_nonneg.mpr hz.2
    have ha1 : 1-z ≤ 1 := by linarith [hz.1]
    have hs : (n : ℝ)*(1-z)^n ≤ ∑ k ∈ Finset.range n, (1-z)^k := by
      calc
        _ = ∑ _k ∈ Finset.range n, (1-z)^n := by simp
        _ ≤ _ := Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one ha0 ha1
          (Nat.le_of_lt (Finset.mem_range.mp hk))
    have hh := mul_le_mul_of_nonneg_left hs hz.1
    have hg := mul_neg_geom_sum (1-z) n
    simp only [sub_sub_cancel] at hg
    nlinarith [pow_nonneg ha0 n]
  constructor
  · intro n z hz
    have ha0 : 0 ≤ 1-z := sub_nonneg.mpr hz.2
    have ha1 : 1-z ≤ 1 := by linarith [hz.1]
    have hp (m : ℕ) : (1-z)^m ∈ Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg ha0 m, pow_le_one₀ ha0 ha1⟩
    constructor
    · simp only [p, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, mem_Icc]
      constructor
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hp _).2)
      · exact mul_le_of_le_one_right (by positivity)
          (sub_le_self _ (hp _).1)
    · rw [hgen]
      have hzp (m : ℕ) : z*(1-z)^m ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hz.1 (hp m).1,
          (mul_le_mul hz.2 (hp m).2 (hp m).1 zero_le_one).trans_eq (one_mul 1)⟩
      have hs : ‖s*z*(1-z)^(n+1)‖ ≤ |s| := by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hzp _).1]
        exact mul_le_of_le_one_right (abs_nonneg s) (hzp _).2
      have hm1 : ‖theta1/2*(1-z)^(n+1)‖ ≤ |theta1|/2 := by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (hp _).1]
        rw [abs_of_pos (by norm_num : 0 < (2 : ℝ))]
        exact mul_le_of_le_one_right (by positivity) (hp _).2
      have hm2 : ‖theta2/2*z*(1-z)^n‖ ≤ |theta2|/2 := by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_div, abs_of_nonneg (hzp _).1]
        rw [abs_of_pos (by norm_num : 0 < (2 : ℝ))]
        exact mul_le_of_le_one_right (by positivity) (hzp _).2
      have hn : ‖(n : ℝ)/2*z*(1-z)^n‖ ≤ 1/2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) hz.1)
            (hp n).1)]
        have hh := hnBound n z hz
        linarith
      have htri := norm_sub_le
        (s*z*(1-z)^(n+1) + theta1/2*(1-z)^(n+1) - theta2/2*z*(1-z)^n)
        ((n : ℝ)/2*z*(1-z)^n)
      have htri2 := norm_sub_le (s*z*(1-z)^(n+1)+theta1/2*(1-z)^(n+1))
        (theta2/2*z*(1-z)^n)
      have htri3 := norm_add_le (s*z*(1-z)^(n+1)) (theta1/2*(1-z)^(n+1))
      linarith
  · intro z hz
    by_cases hz0 : z = 0
    · subst z
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => theta1/2) atTop (𝓝 (theta1/2)))
        using 1
      · funext n
        simp only [hgen, sub_zero, one_pow, mul_zero, zero_add, mul_one]
      · simp
    · have ha0 : 0 ≤ 1-z := sub_nonneg.mpr hz.2
      have ha1 : 1-z < 1 := by
        have hzpos := lt_of_le_of_ne hz.1 (Ne.symm hz0)
        linarith
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
      have hp1 := hp.comp (tendsto_add_atTop_nat 1)
      have hn := tendsto_self_mul_const_pow_of_lt_one ha0 ha1
      have hh := (((hp1.const_mul (s*z)).add (hp1.const_mul (theta1/2))).sub
        (hp.const_mul (theta2/2*z))).sub (hn.const_mul (z/2))
      convert hh using 1
      · funext n
        rw [hgen]
        simp only [Function.comp_apply]
        ring
      · simp [hz0]

end Rhone.Diffusion
