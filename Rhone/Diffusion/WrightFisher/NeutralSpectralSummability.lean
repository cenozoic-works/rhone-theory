/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BetaPolynomialSupBound
public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialSpectrum

/-! # Normalized neutral Wright–Fisher eigenpolynomials and spectral series -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Polynomial ProbabilityTheory Filter

noncomputable def wfNeutralEigenvalue (a b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2

theorem strictMono_wfNeutralEigenvalue {a b : ℝ} (hab : 0 < a + b) :
    StrictMono (wfNeutralEigenvalue a b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [wfNeutralEigenvalue, Nat.cast_succ]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem exists_neutral_normalized_eigenpolynomial_family
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p : ℕ → ℝ[X], p 0 = 1 ∧
      (∀ n, (p n).natDegree = n ∧
        wfMutationPolynomialGenerator a b (p n) = -C (wfNeutralEigenvalue a b n) * p n ∧
        (∫ x, (p n).eval x ^ 2 ∂betaMeasure a b) = 1) ∧
      (∀ n m, n ≠ m → (∫ x, (p n).eval x * (p m).eval x ∂betaMeasure a b) = 0) := by
  let : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  obtain ⟨c, _, hB⟩ := beta_polynomial_eval_abs_le_of_integral_sq ha hb
  have hExists (n : ℕ) : ∃ q : ℝ[X], (n = 0 → q = 1) ∧ q.natDegree = n ∧
      wfMutationPolynomialGenerator a b q = -C (wfNeutralEigenvalue a b n) * q ∧
      (∫ x, q.eval x ^ 2 ∂betaMeasure a b) = 1 := by
    rcases n with _ | n
    · refine ⟨1, fun _ => rfl, natDegree_one, ?_, ?_⟩
      · simp [wfMutationPolynomialGenerator, wfNeutralEigenvalue]
      · simp
    · obtain ⟨q, hmon, hdeg, hgene⟩ :=
        wfMutationPolynomialGenerator_monic_eigenpolynomial_exists (add_pos ha hb) (n + 1)
      let E := ∫ x, q.eval x ^ 2 ∂betaMeasure a b
      have hE0 : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
      have hE : 0 < E := by
        by_contra! hn
        have hzero : E = 0 := le_antisymm hn hE0
        have hz (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : q.IsRoot x := by
          have hw := hB q (n + 1) hdeg.le x (Ioo_subset_Icc_self hx)
          change |q.eval x| ≤ (((n + 1 : ℕ) : ℝ) + 1) *
            (4 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1) *
            Real.sqrt (4 * (((n + 1 : ℕ) : ℝ) + 1) * E / c) at hw
          rw [hzero, mul_zero, zero_div, Real.sqrt_zero, mul_zero] at hw
          exact abs_nonpos_iff.mp hw
        exact hmon.ne_zero (Polynomial.eq_zero_of_infinite_isRoot q
          ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono hz))
      let r := Real.sqrt E
      have hr : 0 < r := Real.sqrt_pos_of_pos hE
      have hSq : r ^ 2 = E := Real.sq_sqrt hE0
      refine ⟨C r⁻¹ * q, fun h => (Nat.succ_ne_zero n h).elim,
        (natDegree_C_mul (inv_ne_zero hr.ne')).trans hdeg, ?_, ?_⟩
      · have hScale : wfMutationPolynomialGenerator a b (C r⁻¹ * q) =
            C r⁻¹ * wfMutationPolynomialGenerator a b q := by
          simp only [wfMutationPolynomialGenerator, derivative_C_mul]
          ring
        rw [hScale, hgene]
        unfold wfNeutralEigenvalue
        ring
      · simp only [eval_mul, eval_C, mul_pow, integral_const_mul]
        change (r⁻¹) ^ 2 * E = 1
        rw [← hSq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  choose p hp using hExists
  refine ⟨p, (hp 0).1 rfl, fun n => (hp n).2, ?_⟩
  intro n m hnm
  exact wfMutationPolynomialGenerator_eigenpolynomials_orthogonal ha hb
    ((strictMono_wfNeutralEigenvalue (add_pos ha hb)).injective.ne hnm)
    (p n) (p m) (hp n).2.2.1 (hp m).2.2.1

end Rhone.Diffusion
