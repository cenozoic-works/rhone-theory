/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Polynomial Weyl operators and their monomial coefficient transpose -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial

noncomputable def monomialPairing (v : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => LinearMap.mulRight ℝ (v n)

theorem monomialPairing_apply (v : ℕ → ℝ) (p : ℝ[X]) :
    monomialPairing v p = p.sum (fun n c => c * v n) := rfl

@[simp]
theorem monomialPairing_monomial (v : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    monomialPairing v (monomial n c) = c * v n := by
  rw [monomialPairing_apply, sum_monomial_index]
  exact zero_mul _

@[simp]
theorem monomialPairing_X_pow (v : ℕ → ℝ) (n : ℕ) : monomialPairing v (X ^ n) = v n := by
  rw [X_pow_eq_monomial, monomialPairing_monomial, one_mul]

theorem monomialPairing_pow (x : ℝ) (p : ℝ[X]) :
    monomialPairing (fun n => x ^ n) p = p.eval x := by
  rw [monomialPairing_apply, eval_eq_sum]

abbrev PolynomialOperator := ℝ[X] →ₗ[ℝ] ℝ[X]

noncomputable def monomialTranspose (L : PolynomialOperator) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  monomialPairing v (L (X ^ n))

theorem monomialPairing_operator (L : PolynomialOperator) (v : ℕ → ℝ) (p : ℝ[X]) :
    monomialPairing v (L p) = monomialPairing (monomialTranspose L v) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← smul_X_eq_monomial, L.map_smul, (monomialPairing v).map_smul,
      (monomialPairing (monomialTranspose L v)).map_smul, monomialPairing_X_pow]
    rfl

theorem monomialTranspose_comp (L K : PolynomialOperator) (v : ℕ → ℝ) :
    monomialTranspose (L.comp K) v = monomialTranspose K (monomialTranspose L v) := by
  funext n
  exact monomialPairing_operator L v (K (X ^ n))

@[simp]
theorem monomialTranspose_id (v : ℕ → ℝ) :
    monomialTranspose LinearMap.id v = v := by
  funext n
  exact monomialPairing_X_pow v n

@[simp]
theorem monomialTranspose_add (L K : PolynomialOperator) (v : ℕ → ℝ) :
    monomialTranspose (L + K) v = monomialTranspose L v + monomialTranspose K v := by
  funext n
  exact (monomialPairing v).map_add (L (X ^ n)) (K (X ^ n))

@[simp]
theorem monomialTranspose_sub (L K : PolynomialOperator) (v : ℕ → ℝ) :
    monomialTranspose (L - K) v = monomialTranspose L v - monomialTranspose K v := by
  funext n
  exact (monomialPairing v).map_sub (L (X ^ n)) (K (X ^ n))

@[simp]
theorem monomialTranspose_smul (c : ℝ) (L : PolynomialOperator) (v : ℕ → ℝ) :
    monomialTranspose (c • L) v = c • monomialTranspose L v := by
  funext n
  exact (monomialPairing v).map_smul c (L (X ^ n))

theorem monomialTranspose_power_kernel (L : PolynomialOperator) (x : ℝ) (n : ℕ) :
    monomialTranspose L (fun m => x ^ m) n = (L (X ^ n)).eval x :=
  monomialPairing_pow x _

noncomputable def weylMultiplyX : PolynomialOperator := LinearMap.mulLeft ℝ X

noncomputable abbrev weylDerivative : PolynomialOperator := Polynomial.derivative

theorem weylDerivative_multiplyX_sub_multiplyX_derivative :
    weylDerivative.comp weylMultiplyX - weylMultiplyX.comp weylDerivative = LinearMap.id := by
  apply LinearMap.ext
  intro p
  change derivative (X * p) - X * derivative p = p
  rw [derivative_mul, derivative_X, one_mul]
  abel

theorem monomialTranspose_weylMultiplyX (v : ℕ → ℝ) (n : ℕ) :
    monomialTranspose weylMultiplyX v n = v (n + 1) := by
  change monomialPairing v (X * X ^ n) = _
  rw [← pow_succ', monomialPairing_X_pow]

theorem monomialTranspose_weylDerivative (v : ℕ → ℝ) (n : ℕ) :
    monomialTranspose weylDerivative v n = (n : ℝ) * v (n - 1) := by
  change monomialPairing v (derivative (X ^ n)) = _
  rw [derivative_X_pow, ← smul_eq_C_mul, map_smul, monomialPairing_X_pow, smul_eq_mul]

theorem monomialTranspose_reverse_commutator (v : ℕ → ℝ) :
    monomialTranspose weylMultiplyX (monomialTranspose weylDerivative v) -
      monomialTranspose weylDerivative (monomialTranspose weylMultiplyX v) = v := by
  rw [← monomialTranspose_comp, ← monomialTranspose_comp, ← monomialTranspose_sub,
    weylDerivative_multiplyX_sub_multiplyX_derivative, monomialTranspose_id]

end Rhone.Diffusion
