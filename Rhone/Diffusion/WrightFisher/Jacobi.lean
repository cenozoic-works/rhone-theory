/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.NeutralDensity

/-! # WrightFisherJacobi -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial MeasureTheory ProbabilityTheory Set Rhone.Probability
open scoped BigOperators NNReal ENNReal

noncomputable def wfJacobiStep (a b : ℝ) (n j : ℕ) : ℝ :=
  ((j : ℝ) - n) * ((n : ℝ) + j + a + b - 1) /
    (((j : ℝ) + 1) * (a + j))

noncomputable def wfJacobiCoeff (a b : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, wfJacobiStep a b n j

noncomputable def wfJacobiAtZero (a b : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (wfJacobiCoeff a b n k) * X^k

theorem wfJacobiCoeff_zero (a b : ℝ) (n : ℕ) : wfJacobiCoeff a b n 0 = 1 := by
  simp [wfJacobiCoeff]

theorem wfJacobiCoeff_succ (a b : ℝ) (n k : ℕ) :
    wfJacobiCoeff a b n (k+1) = wfJacobiCoeff a b n k * wfJacobiStep a b n k := by
  simp only [wfJacobiCoeff, Finset.prod_range_succ]

theorem wfJacobiCoeff_eq_zero_of_lt (a b : ℝ) {n k : ℕ} (hk : n < k) :
    wfJacobiCoeff a b n k = 0 := by
  unfold wfJacobiCoeff
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [wfJacobiStep])

theorem wfJacobiAtZero_coeff (a b : ℝ) (n k : ℕ) :
    (wfJacobiAtZero a b n).coeff k = wfJacobiCoeff a b n k := by
  unfold wfJacobiAtZero
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  by_cases hk : k ∈ Finset.range (n+1)
  · simp [hk]
  · rw [ite_eq_right hk]
    exact (wfJacobiCoeff_eq_zero_of_lt a b (by
      simp only [Finset.mem_range] at hk
      omega)).symm

theorem wfJacobiAtZero_eval_zero (a b : ℝ) (n : ℕ) :
    (wfJacobiAtZero a b n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, wfJacobiAtZero_coeff, wfJacobiCoeff_zero]

private theorem coeff_X_derivative (p : ℝ[X]) (k : ℕ) :
    (X * p.derivative).coeff k = p.coeff k * (k : ℝ) := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private theorem coeff_X_derivative_twice (p : ℝ[X]) (k : ℕ) :
    (X * p.derivative.derivative).coeff k =
      p.coeff (k+1) * ((k : ℝ)+1) * (k : ℝ) := by
  rw [coeff_X_derivative, coeff_derivative]

private theorem coeff_XX_derivative_twice (p : ℝ[X]) (k : ℕ) :
    (X * (X * p.derivative.derivative)).coeff k =
      p.coeff k * (k : ℝ) * ((k : ℝ)-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_X_derivative_twice]
    rw [Nat.cast_succ]
    ring

theorem wfMutationPolynomialGenerator_coeff_bidiagonal (a b : ℝ) (p : ℝ[X]) (k : ℕ) :
    (wfMutationPolynomialGenerator a b p).coeff k =
      (((k : ℝ)+1) * (a+k) * p.coeff (k+1) -
        (k : ℝ) * ((k : ℝ)-1+a+b) * p.coeff k) / 2 := by
  rw [show wfMutationPolynomialGenerator a b p =
      C (1/2 : ℝ) * (X * p.derivative.derivative - X * (X * p.derivative.derivative) +
        (C a * p.derivative - C (a+b) * (X * p.derivative))) by
    rw [wfMutationPolynomialGenerator, C_add]
    ring]
  simp only [coeff_C_mul, coeff_add, coeff_sub,
    coeff_XX_derivative_twice, coeff_X_derivative, coeff_derivative]
  ring

theorem wfJacobiAtZero_eigen (a b : ℝ) (ha : 0 < a) (n : ℕ) :
    wfMutationPolynomialGenerator a b (wfJacobiAtZero a b n) =
      -C (wfNeutralEigenvalue a b n) * wfJacobiAtZero a b n := by
  ext k
  simp only [wfMutationPolynomialGenerator_coeff_bidiagonal, neg_mul, coeff_neg, coeff_C_mul,
    wfJacobiAtZero_coeff, wfJacobiCoeff_succ a b n k, wfJacobiStep, wfNeutralEigenvalue]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hak : a + (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem wfJacobiAtZero_natDegree (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (wfJacobiAtZero a b n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [wfJacobiAtZero_coeff, wfJacobiCoeff_eq_zero_of_lt a b hk]
  · rw [wfJacobiAtZero_coeff]
    unfold wfJacobiCoeff
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have hjn : (j : ℝ) < n := by exact_mod_cast hj'
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hsum : 0 < (n : ℝ) + j + a + b - 1 := by linarith
    unfold wfJacobiStep
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hjn)) hsum.ne')
      (mul_ne_zero (by positivity) (by positivity))

theorem wfJacobiAtZero_orthogonal (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {n m : ℕ} (hnm : n ≠ m) :
    (∫ x, (wfJacobiAtZero a b n).eval x * (wfJacobiAtZero a b m).eval x
      ∂betaMeasure a b) = 0 := by
  exact wfMutationPolynomialGenerator_eigenpolynomials_orthogonal ha hb
    ((strictMono_wfNeutralEigenvalue (add_pos ha hb)).injective.ne hnm)
    (wfJacobiAtZero a b n) (wfJacobiAtZero a b m)
    (wfJacobiAtZero_eigen a b ha n) (wfJacobiAtZero_eigen a b ha m)

theorem wfJacobiAtZero_integral_sq_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < ∫ x, (wfJacobiAtZero a b n).eval x ^ 2 ∂betaMeasure a b := by
  obtain ⟨c, _, hc⟩ := beta_polynomial_eval_abs_le_of_integral_sq ha hb
  by_contra! hp
  have hz := le_antisymm hp (integral_nonneg fun x => sq_nonneg
    ((wfJacobiAtZero a b n).eval x))
  have h := hc (wfJacobiAtZero a b n) n (wfJacobiAtZero_natDegree a b ha hb n).le
    0 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  rw [wfJacobiAtZero_eval_zero, hz] at h
  norm_num at h

noncomputable def wfJacobiOrthonormal (a b : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (∫ x, (wfJacobiAtZero a b n).eval x ^ 2 ∂betaMeasure a b))⁻¹ *
    wfJacobiAtZero a b n

theorem wfJacobiOrthonormal_inner (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n m : ℕ) :
    (∫ x, (wfJacobiOrthonormal a b n).eval x * (wfJacobiOrthonormal a b m).eval x
      ∂betaMeasure a b) = if n = m then 1 else 0 := by
  classical
  by_cases he : n = m
  · subst m
    simp only [wfJacobiOrthonormal, eval_mul, eval_C, ite_true, ← pow_two, mul_pow,
      integral_const_mul, inv_pow, Real.sq_sqrt
        (wfJacobiAtZero_integral_sq_pos a b ha hb n).le]
    exact inv_mul_cancel₀ (wfJacobiAtZero_integral_sq_pos a b ha hb n).ne'
  · rw [ite_eq_right he]
    simp only [wfJacobiOrthonormal, eval_mul, eval_C]
    rw [show (fun x =>
        (Real.sqrt (∫ y, (wfJacobiAtZero a b n).eval y ^ 2 ∂betaMeasure a b))⁻¹ *
          (wfJacobiAtZero a b n).eval x *
          ((Real.sqrt (∫ y, (wfJacobiAtZero a b m).eval y ^ 2 ∂betaMeasure a b))⁻¹ *
            (wfJacobiAtZero a b m).eval x)) =
        fun x =>
          ((Real.sqrt (∫ y, (wfJacobiAtZero a b n).eval y ^ 2 ∂betaMeasure a b))⁻¹ *
            (Real.sqrt (∫ y, (wfJacobiAtZero a b m).eval y ^ 2 ∂betaMeasure a b))⁻¹) *
            ((wfJacobiAtZero a b n).eval x * (wfJacobiAtZero a b m).eval x) by
      funext x
      ring]
    rw [integral_const_mul, wfJacobiAtZero_orthogonal a b ha hb he, mul_zero]

theorem wfJacobiOrthonormal_eigen (a b : ℝ) (ha : 0 < a) (n : ℕ) :
    wfMutationPolynomialGenerator a b (wfJacobiOrthonormal a b n) =
      -C (wfNeutralEigenvalue a b n) * wfJacobiOrthonormal a b n := by
  have hScale (c : ℝ) (p : ℝ[X]) :
      wfMutationPolynomialGenerator a b (C c * p) =
        C c * wfMutationPolynomialGenerator a b p := by
    simp only [wfMutationPolynomialGenerator, derivative_C_mul]
    ring
  unfold wfJacobiOrthonormal
  rw [hScale, wfJacobiAtZero_eigen a b ha]
  ring

theorem wfJacobiOrthonormal_natDegree (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (wfJacobiOrthonormal a b n).natDegree = n := by
  unfold wfJacobiOrthonormal
  rw [natDegree_C_mul (inv_ne_zero (Real.sqrt_pos_of_pos
    (wfJacobiAtZero_integral_sq_pos a b ha hb n)).ne')]
  exact wfJacobiAtZero_natDegree a b ha hb n

theorem IsWrightFisherSelectionMutationDiffusionLaw.neutral_transition_eq_jacobi_density
    {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 a b x P)
    {t : ℝ≥0} (ht : 0 < t) :
    let K (y : ℝ) := ∑' n, Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) *
      (wfJacobiOrthonormal a b n).eval x * (wfJacobiOrthonormal a b n).eval (clampUnit y)
    Continuous K ∧ (∀ᵐ y ∂betaMeasure a b, 0 ≤ K y) ∧
      P.map (fun w => w t) = (betaMeasure a b).withDensity (fun y => ENNReal.ofReal (K y)) := by
  refine hP.neutral_transition_eq_spectral_density ha hb (wfJacobiOrthonormal a b)
    (wfJacobiOrthonormal_natDegree a b ha hb) (wfJacobiOrthonormal_eigen a b ha) ?_ ?_ ht
  · intro n
    simpa only [pow_two, ite_true] using (wfJacobiOrthonormal_inner a b ha hb n n)
  · intro n m hnm
    simpa only [ite_eq_right hnm] using (wfJacobiOrthonormal_inner a b ha hb n m)

noncomputable def wfJacobiBetaMoment (a b : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (a + (j : ℝ)) / (a + b + (j : ℝ))

theorem wfJacobiBetaMoment_eq_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ x : ℝ, x^k ∂betaMeasure a b) = wfJacobiBetaMoment a b k := by
  let : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  induction k with
  | zero => simp [wfJacobiBetaMoment]
  | succ k ih =>
    rw [show wfJacobiBetaMoment a b (k+1) =
        wfJacobiBetaMoment a b k * ((a + (k : ℝ)) / (a + b + (k : ℝ))) by
      simp only [wfJacobiBetaMoment, Finset.prod_range_succ]]
    rw [← ih, ← mul_div_assoc]
    have hpos : 0 < a + b + (k : ℝ) := by positivity
    apply (eq_div_iff hpos.ne').2
    have h := wfMutation_moment_recurrence a b (betaMeasure_Icc_compl a b)
      (integral_wfSelectionMutationGenerator_betaMeasure ha hb) k
    convert h using 1 <;> ring

theorem wfJacobiAtZero_integral_sq_finite_sum
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫ x, (wfJacobiAtZero a b n).eval x ^ 2 ∂betaMeasure a b) =
      ∑ k ∈ Finset.range (2*n+1),
        ((wfJacobiAtZero a b n)^2).coeff k * wfJacobiBetaMoment a b k := by
  let : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  set p := wfJacobiAtZero a b n
  have hp : (p^2).natDegree < 2*n+1 := by
    have h := natDegree_mul_le (p := p) (q := p)
    rw [wfJacobiAtZero_natDegree a b ha hb n] at h
    rw [pow_two]
    omega
  simp_rw [← eval_pow, eval_eq_sum_range' hp]
  have hint (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (betaMeasure a b) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))]
    exact (continuous_id.pow k).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finsetSum]
  · simp only [integral_const_mul, wfJacobiBetaMoment_eq_integral a b ha hb]
  · intro k _
    exact (hint k).const_mul _

end Rhone.Diffusion
