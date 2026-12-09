/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.Polynomial.PolynomialWeylTranspose
public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality
public import Rhone.Coalescent.DiffusionBlockProcessDuality

/-! # Wright–Fisher moment operators from the polynomial Weyl relation -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial

noncomputable def weylEuler : PolynomialOperator := weylMultiplyX.comp weylDerivative

theorem monomialTranspose_weylEuler (v : ℕ → ℝ) (n : ℕ) :
    monomialTranspose weylEuler v n = (n : ℝ) * v n := by
  rw [weylEuler, monomialTranspose_comp, monomialTranspose_weylDerivative]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, monomialTranspose_weylMultiplyX]

theorem weylDerivative_euler_sub_id_apply (p : ℝ[X]) :
    weylDerivative ((weylEuler - LinearMap.id : PolynomialOperator) p) =
      weylMultiplyX (weylDerivative (weylDerivative p)) := by
  have h := LinearMap.congr_fun weylDerivative_multiplyX_sub_multiplyX_derivative
    (weylDerivative p)
  change weylDerivative (weylMultiplyX (weylDerivative p)) -
      weylMultiplyX (weylDerivative (weylDerivative p)) = weylDerivative p at h
  change weylDerivative (weylMultiplyX (weylDerivative p) - p) = _
  rw [map_sub]
  rw [sub_eq_iff_eq_add.mp h]
  abel

noncomputable def wfWeylOperator (s a b : ℝ) : PolynomialOperator :=
  (1 / 2 : ℝ) • ((LinearMap.id - weylMultiplyX).comp
    (weylDerivative.comp (weylEuler - LinearMap.id))) +
  (s • (weylMultiplyX - weylMultiplyX.comp weylMultiplyX) +
    (a / 2) • (LinearMap.id - weylMultiplyX) - (b / 2) • weylMultiplyX).comp weylDerivative

theorem eval_wfWeylOperator (s a b : ℝ) (p : ℝ[X]) (x : ℝ) :
    (wfWeylOperator s a b p).eval x =
      wfSelectionMutationGenerator s a b (fun y => p.eval y) x := by
  rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
  simp only [wfWeylOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [weylDerivative_euler_sub_id_apply]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, weylMultiplyX, LinearMap.mulLeft_apply, weylDerivative,
    eval_add, eval_sub, eval_mul, eval_smul, eval_X, smul_eq_mul]
  ring

theorem monomialTranspose_wfWeylOperator (s a b : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    monomialTranspose (wfWeylOperator s a b) v n =
      (wfMomentRate n + (n : ℝ) * a / 2) * (v (n - 1) - v n) +
        (-s) * (n : ℝ) * (v (n + 1) - v n) - (n : ℝ) * b / 2 * v n := by
  simp only [wfWeylOperator, monomialTranspose_add, monomialTranspose_sub, monomialTranspose_smul,
    monomialTranspose_comp, monomialTranspose_id, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, monomialTranspose_weylDerivative, monomialTranspose_weylMultiplyX,
    monomialTranspose_weylEuler]
  cases n with
  | zero => simp [wfMomentRate]
  | succ n =>
    simp only [wfMomentRate, Nat.cast_succ, Nat.succ_sub_one]
    ring

theorem wfSelectionMutationGenerator_monomial_via_weyl (s a b : ℝ) (n : ℕ) (x : ℝ) :
    wfSelectionMutationGenerator s a b (fun y => y ^ n) x =
      (wfMomentRate n + (n : ℝ) * a / 2) * (x ^ (n - 1) - x ^ n) +
        (-s) * (n : ℝ) * (x ^ (n + 1) - x ^ n) - (n : ℝ) * b / 2 * x ^ n := by
  have h := eval_wfWeylOperator s a b (X ^ n) x
  simp only [eval_pow, eval_X] at h
  rw [← h, ← monomialTranspose_power_kernel, monomialTranspose_wfWeylOperator]

theorem wfGenerator_blockChain_duality_via_weyl
    (N : ℕ) (n : Fin (N + 1)) (x : ℝ) :
    wfGenerator (fun y => y ^ (n : ℕ)) x =
      ∑ j, (Coalescent.blockChain N).Q n j * x ^ (j : ℕ) := by
  have h := wfSelectionMutationGenerator_monomial_via_weyl 0 0 0 n.val x
  norm_num [wfSelectionMutationGenerator] at h
  rw [h, ← Coalescent.coalRate_cast_eq_wfMomentRate n.val]
  by_cases hn : 1 ≤ n.val
  · rw [Coalescent.blockChain_Q, Coalescent.sum_blockQ_mul N n hn]
  · have hz : Rhone.Coalescent.coalRate n.val = 0 := Coalescent.coalRate_eq_zero (by omega)
    simp [Coalescent.blockChain_Q, Coalescent.blockQ, hz]

end Rhone.Diffusion
