/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.ZeroWeightDrift
public import Mathlib.Algebra.Polynomial.Derivation

/-! # Generator on polynomials of one allele frequency -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ}

private theorem eval_twoLocusGenerator_allelePolynomial
    (q : MvPolynomial (Fin KA × Fin KB) ℝ) (d : Fin KA × Fin KB → ℝ)
    (hd : ∀ g, d g * d g = d g)
    (hq : ∀ g, pderiv g q = C (d g))
    (x : Fin KA × Fin KB → ℝ) (hy : ∑ g, x g * d g = eval x q) (p : Polynomial ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C q)) =
      p.derivative.eval (eval x q) * eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ q) +
      p.derivative.derivative.eval (eval x q) * (eval x q * (1 - eval x q)) := by
  let e : Polynomial ℝ → MvPolynomial (Fin KA × Fin KB) ℝ := fun r => r.eval₂ C q
  let y := eval x q
  change ∑ g, x g * d g = y at hy
  have hchain (D : Derivation ℝ (MvPolynomial (Fin KA × Fin KB) ℝ)
      (MvPolynomial (Fin KA × Fin KB) ℝ)) (r : Polynomial ℝ) :
      D (e r) = e r.derivative * D q := by
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, algebraMap_eq] using D.map_aeval r q
  have heval (r : Polynomial ℝ) : eval x (e r) = r.eval y := by
    induction r using Polynomial.induction_on with
    | C r => simp [e]
    | add r s hr hs => simp [e, Polynomial.eval₂_add, hr, hs]
    | monomial n r ih => simp [e, y]
  have hfirst (g : Fin KA × Fin KB) : eval x (pderiv g (e p)) = p.derivative.eval y * d g := by
    rw [hchain, hq, map_mul, heval, eval_C]
  have hsecond (g h : Fin KA × Fin KB) :
      eval x (pderiv g (pderiv h (e p))) = p.derivative.derivative.eval y * d g * d h := by
    rw [hchain, hq, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add, hchain, hq, map_mul, map_mul, heval, eval_C, eval_C]
    ring
  let b (g : Fin KA × Fin KB) := eval x (twoLocusDrift θA θB ρ πA πB i₀ σ g)
  let v := p.derivative.derivative.eval y
  let u := p.derivative.eval y
  have hb : ∑ g, b g * (u * d g) = u * ∑ g, b g * d g := by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by ring
  have hdiag : ∑ g, x g * (v * d g * d g) = v * y := by
    rw [← hy, mul_sum]
    exact sum_congr rfl fun g _ => by
      rw [show x g * (v * d g * d g) = v * (x g * (d g * d g)) by ring, hd]
  have hrow (g : Fin KA × Fin KB) : ∑ h, x h * (v * d g * d h) = v * d g * y := by
    rw [← hy, mul_sum]
    exact sum_congr rfl fun h _ => by ring
  have hoff : ∑ g, x g * (∑ h, x h * (v * d g * d h)) = v * y * y := by
    simp only [hrow]
    rw [show v * y * y = (v * y) * (∑ g, x g * d g) from congrArg (v * y * ·) hy.symm, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  change eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (e p)) = _
  rw [eval_twoLocusGenerator_eq_sum, eval_twoLocusGenerator_eq_sum (f := q)]
  simp only [hfirst, hsecond, hq, pderiv_C, map_zero, eval_C, mul_zero, sum_const_zero,
    sub_zero, add_zero]
  change (∑ g, b g * (u * d g)) + ((∑ g, x g * (v * d g * d g)) -
    ∑ g, x g * (∑ h, x h * (v * d g * d h))) =
    u * (∑ g, b g * d g) + v * (y * (1 - y))
  rw [hb, hdiag, hoff]
  ring

theorem eval_twoLocusGenerator_margAPolynomial
    (a : Fin KA) (x : Fin KA × Fin KB → ℝ) (p : Polynomial ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C (margA (KB := KB) a))) =
      p.derivative.eval (eval x (margA (KB := KB) a)) *
        eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (margA (KB := KB) a)) +
      p.derivative.derivative.eval (eval x (margA (KB := KB) a)) *
        (eval x (margA (KB := KB) a) * (1 - eval x (margA (KB := KB) a))) := by
  let d (g : Fin KA × Fin KB) : ℝ := if g.1 = a then 1 else 0
  apply eval_twoLocusGenerator_allelePolynomial (margA (KB := KB) a) d _ _ x _ p
  · intro g
    by_cases hg : g.1 = a <;> simp [d, hg]
  · intro g
    rw [pderiv_margA]
    by_cases hg : g.1 = a <;> simp [d, hg]
  · simp only [d, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, margA, map_sum, eval_X]
    rw [sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

theorem eval_twoLocusGenerator_margBPolynomial
    (a : Fin KB) (x : Fin KA × Fin KB → ℝ) (p : Polynomial ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C (margB (KA := KA) a))) =
      p.derivative.eval (eval x (margB (KA := KA) a)) *
        eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (margB (KA := KA) a)) +
      p.derivative.derivative.eval (eval x (margB (KA := KA) a)) *
        (eval x (margB (KA := KA) a) * (1 - eval x (margB (KA := KA) a))) := by
  let d (g : Fin KA × Fin KB) : ℝ := if g.2 = a then 1 else 0
  apply eval_twoLocusGenerator_allelePolynomial (margB (KA := KA) a) d _ _ x _ p
  · intro g
    by_cases hg : g.2 = a <;> simp [d, hg]
  · intro g
    rw [pderiv_margB]
    by_cases hg : g.2 = a <;> simp [d, hg]
  · simp [d, Fintype.sum_prod_type, margB]

end Rhone.Diffusion
