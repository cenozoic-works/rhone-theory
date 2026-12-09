/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Differentiation of Poisson averages of bounded sequences -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Rhone.Probability

noncomputable def poissonSeries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑' n : ℕ, x ^ n / n.factorial * a n

private theorem term_bound {a : ℕ → ℝ} {C x R : ℝ}
    (ha : ∀ n, |a n| ≤ C) (hx : |x| ≤ R) (n : ℕ) :
    ‖x ^ n / n.factorial * a n‖ ≤ R ^ n / n.factorial * C := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
  have hC : 0 ≤ C := (abs_nonneg (a n)).trans (ha n)
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  gcongr
  exact ha n

private theorem terms_summable {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / n.factorial * a n) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_right C)
    (term_bound ha le_rfl)

private theorem powerSeries_deriv {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, y ^ n / n.factorial * a n)
      (∑' n : ℕ, x ^ n / n.factorial * a (n + 1)) x := by
  let R := |x| + 1
  let g' (n : ℕ) (y : ℝ) : ℝ := n.casesOn 0 (fun k ↦ y ^ k / k.factorial * a (k + 1))
  let u (n : ℕ) : ℝ := n.casesOn 0 (fun k ↦ R ^ k / k.factorial * C)
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    exact (Real.summable_pow_div_factorial R).mul_right C
  have ht : x ∈ Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hd (n : ℕ) (y : ℝ) : HasDerivAt (fun z : ℝ ↦ z ^ n / n.factorial * a n) (g' n y) y := by
    cases n with
    | zero =>
      change HasDerivAt (fun z : ℝ ↦ z ^ 0 / (0 : ℕ).factorial * a 0) 0 y
      simpa using (hasDerivAt_const y (a 0))
    | succ n =>
      have h := (((hasDerivAt_id y).pow (n + 1)).div_const
        (↑(n + 1).factorial : ℝ)).mul_const (a (n + 1))
      have he : g' (n + 1) y =
          (↑(n + 1) * y ^ n * 1) / ↑(n + 1).factorial * a (n + 1) := by
        change y ^ n / n.factorial * a (n + 1) = _
        rw [Nat.factorial_succ]
        push_cast
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hf : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [he]
      simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel n 1] using h
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (x - 1) (x + 1)) : ‖g' n y‖ ≤ u n := by
    have hR : |y| ≤ R := by
      rw [abs_le]
      constructor <;> dsimp [R] <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x]
    cases n with
    | zero => simp [g', u]
    | succ n => exact term_bound (a := fun k ↦ a (k + 1)) (fun k ↦ ha _) hR n
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (x - 1) (x + 1)).isPreconnected (fun n y _ ↦ hd n y) hb ht (terms_summable ha x) ht
  have hs : Summable (fun n ↦ g' n x) := by
    apply (summable_nat_add_iff 1).mp
    exact terms_summable (fun n ↦ ha (n + 1)) x
  convert h using 1
  rw [hs.tsum_eq_zero_add]
  simp [g']

theorem hasDerivAt_poissonSeries {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) (x : ℝ) :
    HasDerivAt (poissonSeries a)
      (poissonSeries (fun n ↦ a (n + 1)) x - poissonSeries a x) x := by
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  unfold poissonSeries
  convert he.mul (powerSeries_deriv ha x) using 1
  ring

theorem poissonSeries_eq_integral {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) (r : ℝ≥0) :
    poissonSeries a r = ∫ n, a n ∂poissonMeasure r := by
  have hi : Integrable a (poissonMeasure r) := Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable C (Filter.Eventually.of_forall (by simpa using ha))
  rw [poissonSeries, integral_poissonMeasure' hi, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [smul_eq_mul]
  ring

end Rhone.Probability
