/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.WrightFisher.Selection.Dirichlet
public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality

/-!
# Polynomial spectrum of the neutral mutation generator -/

@[expose] public section

namespace Rhone.Diffusion

noncomputable section

open Polynomial MeasureTheory Set

def wfMutationPolynomialGenerator (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (1 / 2 : ℝ) * X * (1 - X) * p.derivative.derivative +
    C (1 / 2 : ℝ) * (C a * (1 - X) - C b * X) * p.derivative

/-- Source: durrett2008, “Example 7.5, eq. (7.3), p. 254”. -/
theorem wfMutationPolynomialGenerator_eval (a b : ℝ) (p : ℝ[X]) (x : ℝ) :
    (wfMutationPolynomialGenerator a b p).eval x =
      wfSelectionMutationGenerator 0 a b (fun y => p.eval y) x := by
  simp only [wfMutationPolynomialGenerator, eval_add, eval_mul, eval_C, eval_X,
    eval_sub, eval_one, wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv,
    zero_mul, zero_add]
  ring

theorem wfMutationPolynomialGenerator_derivative (a b : ℝ) (p : ℝ[X]) :
    (wfMutationPolynomialGenerator a b p).derivative =
      wfMutationPolynomialGenerator (a + 1) (b + 1) p.derivative -
        C ((a + b) / 2) * p.derivative := by
  apply Polynomial.funext
  intro x
  simp only [wfMutationPolynomialGenerator, derivative_add, derivative_mul,
    derivative_C, derivative_X, derivative_sub, derivative_one, zero_mul, zero_add, mul_one]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_zero]
  ring

theorem wfMutationPolynomialGenerator_monic_eigenpolynomial_exists
    {a b : ℝ} (hab : 0 < a + b) (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = n ∧
      wfMutationPolynomialGenerator a b p =
        -C ((n : ℝ) * ((n : ℝ) - 1 + a + b) / 2) * p := by
  have hanti : ∀ r : ℝ[X], ∃ u : ℝ[X], u.derivative = r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hq
      exact ⟨u + v, by rw [derivative_add, hu, hv]⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (a / (n + 1 : ℝ)), ?_⟩
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]
  induction n generalizing a b with
  | zero =>
    refine ⟨1, monic_one, natDegree_one, ?_⟩
    simp [wfMutationPolynomialGenerator]
  | succ n ih =>
    obtain ⟨q, hqm, hqn, hq⟩ := ih (a := a + 1) (b := b + 1) (by linarith)
    let k : ℝ := (n : ℝ) + 1
    have hk : 0 < k := by dsimp [k]; positivity
    have hk0 : k ≠ 0 := ne_of_gt hk
    let lam : ℝ := k * ((n : ℝ) + a + b) / 2
    have hlam : 0 < lam := by
      have hnb : 0 < (n : ℝ) + a + b := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_pos (mul_pos hk hnb) (by norm_num)
    obtain ⟨p, hp⟩ := hanti (C k * q)
    have hpnz : p.derivative ≠ 0 := by
      rw [hp]
      exact mul_ne_zero (by simpa using hk0) hqm.ne_zero
    have hpn0 : p.natDegree ≠ 0 := Polynomial.derivative_ne_zero.mp hpnz
    have hdegree : p.natDegree = n + 1 := by
      have hh := congrArg Polynomial.natDegree hp
      rw [natDegree_derivative, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hk0),
        hqn] at hh
      omega
    have hmonic : p.Monic := by
      have hh := congrArg Polynomial.leadingCoeff hp
      rw [leadingCoeff_derivative, hqm.leadingCoeff_C_mul, hdegree] at hh
      have he : p.leadingCoeff * k = 1 * k := by simpa [k] using hh
      exact mul_right_cancel₀ hk0 he
    have hAscale : wfMutationPolynomialGenerator (a + 1) (b + 1) (C k * q) =
        C k * wfMutationPolynomialGenerator (a + 1) (b + 1) q := by
      apply Polynomial.funext
      intro x
      simp only [wfMutationPolynomialGenerator, derivative_mul, derivative_C,
        zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one]
      ring
    let g : ℝ[X] := wfMutationPolynomialGenerator a b p + C lam * p
    have hgderiv : g.derivative = 0 := by
      dsimp [g]
      rw [derivative_add, wfMutationPolynomialGenerator_derivative,
        derivative_mul, derivative_C, zero_mul, zero_add, hp, hAscale, hq]
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_neg, eval_zero]
      dsimp [lam, k]
      ring
    have hgc : g = C (g.coeff 0) := eq_C_of_derivative_eq_zero hgderiv
    let r : ℝ[X] := p - C (g.coeff 0 / lam)
    have hrdeg : r.natDegree = n + 1 := by
      dsimp [r]
      simpa only [natDegree_sub_C] using hdegree
    have hrmonic : r.Monic := by
      change r.coeff r.natDegree = 1
      rw [hrdeg]
      dsimp [r]
      simp only [coeff_sub, coeff_C, Nat.succ_ne_zero, ite_false, sub_zero]
      have hh : p.coeff p.natDegree = 1 := hmonic
      simpa only [hdegree] using hh
    have hAr : wfMutationPolynomialGenerator a b r =
        wfMutationPolynomialGenerator a b p := by
      simp [r, wfMutationPolynomialGenerator, derivative_sub, derivative_C]
    have hlameq : ((n + 1 : ℕ) : ℝ) *
        (((n + 1 : ℕ) : ℝ) - 1 + a + b) / 2 = lam := by
      dsimp [lam, k]
      push_cast
      ring
    refine ⟨r, hrmonic, hrdeg, ?_⟩
    rw [hlameq, hAr]
    apply Polynomial.funext
    intro x
    have hh := congrArg (fun z : ℝ[X] => z.eval x) hgc
    simp only [g, eval_add, eval_mul, eval_C] at hh
    have hc : lam * (g.coeff 0 / lam) = g.coeff 0 :=
      mul_div_cancel₀ _ (ne_of_gt hlam)
    simp only [r, eval_mul, eval_neg, eval_C, eval_sub]
    nlinarith

theorem wfMutationPolynomialGenerator_eigenpolynomials_orthogonal
    {a b lam mu : ℝ} (ha : 0 < a) (hb : 0 < b) (hlm : lam ≠ mu)
    (p q : ℝ[X])
    (hp : wfMutationPolynomialGenerator a b p = -C lam * p)
    (hq : wfMutationPolynomialGenerator a b q = -C mu * q) :
    (∫ x, p.eval x * q.eval x ∂ProbabilityTheory.betaMeasure a b) = 0 := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hbeta : wrightMeasureSel 0 a b = ProbabilityTheory.betaMeasure a b := by
    simp [wrightMeasureSel]
  have hi : Integrable (fun x => p.eval x * q.eval x)
      (ProbabilityTheory.betaMeasure a b) := by
    have hr : (ProbabilityTheory.betaMeasure a b).restrict (Icc (0 : ℝ) 1) =
        ProbabilityTheory.betaMeasure a b :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
    rw [← hr]
    exact (p.continuous.mul q.continuous).continuousOn.integrableOn_compact isCompact_Icc
  have hpe (x : ℝ) : wfSelectionMutationGenerator 0 a b (fun z => p.eval z) x =
      -lam * p.eval x := by
    rw [← wfMutationPolynomialGenerator_eval, hp]
    simp
  have hqe (x : ℝ) : wfSelectionMutationGenerator 0 a b (fun z => q.eval z) x =
      -mu * q.eval x := by
    rw [← wfMutationPolynomialGenerator_eval, hq]
    simp
  have hs := integral_wfSelectionMutationGenerator_wrightMeasureSel_symm 0 ha hb p q
  rw [hbeta] at hs
  simp_rw [hpe, hqe] at hs
  have hleft : (∫ x, p.eval x * (-mu * q.eval x)
      ∂ProbabilityTheory.betaMeasure a b) =
      -mu * ∫ x, p.eval x * q.eval x ∂ProbabilityTheory.betaMeasure a b := by
    simp_rw [show ∀ x : ℝ, p.eval x * (-mu * q.eval x) =
      -mu * (p.eval x * q.eval x) by intro x; ring]
    exact integral_const_mul _ _
  have hright : (∫ x, q.eval x * (-lam * p.eval x)
      ∂ProbabilityTheory.betaMeasure a b) =
      -lam * ∫ x, p.eval x * q.eval x ∂ProbabilityTheory.betaMeasure a b := by
    simp_rw [show ∀ x : ℝ, q.eval x * (-lam * p.eval x) =
      -lam * (p.eval x * q.eval x) by intro x; ring]
    exact integral_const_mul _ _
  rw [hleft, hright] at hs
  have hmul : (lam - mu) * (∫ x, p.eval x * q.eval x
      ∂ProbabilityTheory.betaMeasure a b) = 0 := by nlinarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlm)

end

end Rhone.Diffusion
