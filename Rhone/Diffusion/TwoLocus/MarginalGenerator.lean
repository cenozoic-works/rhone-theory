/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusGenerator
public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Favored marginal generator and half-speed normalization -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction

theorem twoLocusGenerator_favoredMarginal_half
    {KA KB : ℕ} (thetaA thetaB rho : ℝ)
    (piA : Fin KA → ℝ) {piB : Fin KB → ℝ}
    (hPiB : ∑ j, piB j = 1) (i0 : Fin KA) (sigma : ℝ)
    {x : Fin KA × Fin KB → ℝ} (hx : ∑ g, x g = 1)
    (p : Polynomial ℝ) :
    MvPolynomial.eval x
        (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma
          (p.eval₂ MvPolynomial.C (margA (KB := KB) i0))) / 2 =
      wfSelectionMutationGenerator (sigma / 2)
        (thetaA * piA i0) (thetaA * (1 - piA i0))
        (fun z => p.eval z) (MvPolynomial.eval x (margA (KB := KB) i0)) := by
  classical
  let q := margA (KB := KB) i0
  let e : Polynomial ℝ → MvPolynomial (Fin KA × Fin KB) ℝ :=
    fun p => p.eval₂ MvPolynomial.C q
  let y := MvPolynomial.eval x q
  have hchain (D : Derivation ℝ (MvPolynomial (Fin KA × Fin KB) ℝ)
      (MvPolynomial (Fin KA × Fin KB) ℝ)) (p : Polynomial ℝ) :
      D (e p) = e p.derivative * D q := by
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, MvPolynomial.algebraMap_eq]
      using D.map_aeval p q
  have hpart (g : Fin KA × Fin KB) (p : Polynomial ℝ) :
      pderiv g (e p) = if g.1 = i0 then e p.derivative else 0 := by
    rw [hchain, pderiv_margA]
    split_ifs <;> simp
  have hsecond (g h : Fin KA × Fin KB) :
      pderiv g (pderiv h (e p)) =
        if h.1 = i0 then if g.1 = i0 then e p.derivative.derivative else 0 else 0 := by
    rw [hpart]
    by_cases hh : h.1 = i0
    · simp only [hh, ite_true, hpart]
    · simp only [hh, ite_false, map_zero]
  have heval (p : Polynomial ℝ) : MvPolynomial.eval x (e p) = p.eval y := by
    induction p using Polynomial.induction_on with
    | C r => simp [e]
    | add p r hp hr => simp [e, Polynomial.eval₂_add, Polynomial.eval_add] at *; linarith
    | monomial n r ih => simp [e, y]
  have hy : (∑ j, x (i0, j)) = y := by simp [y, q, margA]
  have hcov : MvPolynomial.eval x
      (∑ g, ∑ h, X g * (C (if g = h then (1 : ℝ) else 0) - X h) *
        pderiv g (pderiv h (e p))) =
      y * (1 - y) * p.derivative.derivative.eval y := by
    have heq : MvPolynomial.eval x
        (∑ g, ∑ h, X g * (C (if g = h then (1 : ℝ) else 0) - X h) *
          pderiv g (pderiv h (e p))) =
        ∑ j, ∑ l, x (i0, j) * ((if j = l then 1 else 0) - x (i0, l)) *
          p.derivative.derivative.eval y := by
      simp only [map_sum, map_mul, map_sub, eval_X, eval_C, hsecond]
      simp only [apply_ite, heval, map_zero, mul_zero]
      simp only [Fintype.sum_prod_type]
      simp [Finset.sum_ite_irrel]
    rw [heq]
    simp_rw [mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hy]
  have hmut : MvPolynomial.eval x
      (∑ g, neutralDrift thetaA thetaB rho piA piB g * pderiv g (e p)) =
      thetaA * (piA i0 - y) * p.derivative.eval y := by
    simp only [map_sum, map_mul, hpart, apply_ite, heval, map_zero, mul_zero]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i0]
    · simp only [ite_true]
      rw [← Finset.sum_mul, sum_eval_neutralDrift_row thetaA thetaB rho piA hPiB hx i0]
    · intro i _ hi
      simp [hi]
    · intro hi
      exact absurd (Finset.mem_univ i0) hi
  have hsel : MvPolynomial.eval x (selDrift i0 (e p)) =
      p.derivative.eval y * (y * (1 - y)) := by
    rw [hchain, selDrift_margA]
    simp only [map_mul, map_sub, eval_C, heval]
    rfl
  change MvPolynomial.eval x (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma
    (e p)) / 2 = _
  rw [twoLocusGenerator, neutralGenerator, map_add, map_add, map_mul, eval_C,
    hcov, hmut, hsel, wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
  change _ = y * (1 - y) / 2 * p.derivative.derivative.eval y +
    ((sigma / 2) * y * (1 - y) +
      (thetaA * piA i0 * (1 - y) - thetaA * (1 - piA i0) * y) / 2) *
      p.derivative.eval y
  ring

end Rhone.Diffusion
