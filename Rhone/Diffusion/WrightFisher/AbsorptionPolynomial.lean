/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality

/-!
# Polynomial approximations for neutral Wright–Fisher occupation -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial Filter Topology Set

noncomputable def wfInteriorPolynomial (m : ℕ) : ℝ[X] :=
  1 - X ^ m - (1 - X) ^ m

noncomputable def wfAbsorptionPolynomial (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n,
    C (2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
      wfInteriorPolynomial (k + 2)

theorem wfInteriorPolynomial_bounds (n : ℕ) (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (wfInteriorPolynomial n).eval z ∈ Set.Icc (0 : ℝ) 1 := by
  have hn0 : n ≠ 0 := by omega
  have hpow := pow_le_of_le_one hz.1 hz.2 hn0
  have hpow' := pow_le_of_le_one (sub_nonneg.mpr hz.2)
    (show 1 - z ≤ 1 by linarith [hz.1]) hn0
  simp only [wfInteriorPolynomial, eval_sub, eval_one, eval_pow, eval_X, Set.mem_Icc]
  constructor <;> nlinarith [pow_nonneg hz.1 n, pow_nonneg (sub_nonneg.mpr hz.2) n]

theorem wfAbsorptionPolynomial_bounds (n : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (wfAbsorptionPolynomial n).eval z ∈ Set.Icc (0 : ℝ) 2 := by
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (2 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        2 * (1 - 1 / ((n : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  simp only [wfAbsorptionPolynomial, eval_finsetSum, eval_mul, eval_C, Set.mem_Icc]
  constructor
  · exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (wfInteriorPolynomial_bounds (k + 2) (by omega) hz).1
  · calc
      _ ≤ ∑ k ∈ Finset.range n, (2 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * 1 :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (wfInteriorPolynomial_bounds (k + 2) (by omega) hz).2
            (by positivity)
      _ = 2 * (1 - 1 / ((n : ℝ) + 1)) := by simpa using hsum n
      _ ≤ 2 := by
        have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith

theorem wfGenerator_wfAbsorptionPolynomial (n : ℕ) (z : ℝ) :
    wfGenerator (fun y => (wfAbsorptionPolynomial n).eval y) z =
      -(wfInteriorPolynomial (n + 1)).eval z := by
  have hlin (p q : ℝ[X]) (c z : ℝ) :
      wfGenerator (fun y => (p + C c * q).eval y) z =
        wfGenerator (fun y => p.eval y) z + c * wfGenerator (fun y => q.eval y) z := by
    rw [wfGenerator_eval, wfGenerator_eval, wfGenerator_eval]
    simp only [derivative_add, derivative_mul, derivative_C,
      zero_mul, zero_add, eval_add, eval_mul, eval_C]
    ring
  have hsub (p q : ℝ[X]) (z : ℝ) :
      wfGenerator (fun y => (p - q).eval y) z =
        wfGenerator (fun y => p.eval y) z - wfGenerator (fun y => q.eval y) z := by
    rw [wfGenerator_eval, wfGenerator_eval, wfGenerator_eval]
    simp only [derivative_sub, eval_sub]
    ring
  have href (m : ℕ) (z : ℝ) :
      wfGenerator (fun y => ((1 - X) ^ m : ℝ[X]).eval y) z =
        wfMomentRate m * ((1 - z) ^ (m - 1) - (1 - z) ^ m) := by
    simpa [wfSelectionMutationGenerator] using
      wfSelectionMutationGenerator_reflected_monomial 0 0 0 m z
  have hgen (m : ℕ) (z : ℝ) :
      wfGenerator (fun y => (wfInteriorPolynomial m).eval y) z =
        -wfMomentRate m * (z ^ (m - 1) - z ^ m +
          ((1 - z) ^ (m - 1) - (1 - z) ^ m)) := by
    unfold wfInteriorPolynomial
    rw [hsub, hsub, wfGenerator_monomial, href]
    have hconst : wfGenerator (fun y => (1 : ℝ[X]).eval y) z = 0 := by
      rw [wfGenerator_eval]
      simp
    rw [hconst]
    ring
  have hterm (k : ℕ) (z : ℝ) :
      (2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
        wfGenerator (fun y => (wfInteriorPolynomial (k + 2)).eval y) z =
          -z * (1 - z) * (z ^ k + (1 - z) ^ k) := by
    rw [hgen]
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hidx]
    simp only [wfMomentRate, Nat.cast_add, Nat.cast_ofNat, pow_succ]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hstep (k : ℕ) : wfAbsorptionPolynomial (k + 1) =
      wfAbsorptionPolynomial k +
        C (2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * wfInteriorPolynomial (k + 2) := by
    simp only [wfAbsorptionPolynomial, Finset.sum_range_succ]
  induction n with
  | zero => simp [wfAbsorptionPolynomial, wfInteriorPolynomial, wfGenerator]
  | succ n ih =>
    rw [hstep, hlin, ih, hterm]
    simp only [wfInteriorPolynomial, eval_sub, eval_one, eval_pow, eval_X, pow_succ, eval_mul]
    ring

theorem tendsto_wfInteriorPolynomial_eval {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (wfInteriorPolynomial (n + 1)).eval z) atTop
      (𝓝 ((Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => 1) z)) := by
  by_cases hz0 : z = 0
  · subst z
    simp [wfInteriorPolynomial]
  by_cases hz1 : z = 1
  · subst z
    simp [wfInteriorPolynomial]
  have hzI : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩
  have hleft : Tendsto (fun n : ℕ => z ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 hzI.2).comp (tendsto_add_atTop_nat 1)
  have hright : Tendsto (fun n : ℕ => (1 - z) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hz.2)
      (show 1 - z < 1 by linarith [hzI.1])).comp (tendsto_add_atTop_nat 1)
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hconst.sub hleft).sub hright
  simpa [wfInteriorPolynomial, hzI] using h

end Rhone.Diffusion
