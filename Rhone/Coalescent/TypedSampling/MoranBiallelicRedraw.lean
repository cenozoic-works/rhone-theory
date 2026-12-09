/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Duality.MoranMutationFunctionDuality
public import Rhone.MarkovChain.BiallelicReset

/-! # Parent-independent redraws in the finite Moran configuration generator -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Rhone.MarkovChain.Biallelic Rhone.MarkovChain.BiallelicReset

/-- Source: etheridge2009_orsay, Definition 1.11, pp. 9–10. -/
theorem moran_biallelic_mutation_redraw (M : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (z z' : Fin M → Fin 2) :
    moranMutQ (rate2 u v) M z z' =
      (u + v) * (∑ i, ((∑ y, equilibrium u v y *
          (if z' = Function.update z i y then 1 else 0)) - if z' = z then 1 else 0)) +
        moranMutQ (0 : Matrix (Fin 2) (Fin 2) ℝ) M z z' := by
  classical
  have hentry (i : Fin M) (y : Fin 2) : rate2 u v (z i) y =
      (u + v) * (equilibrium u v y - if z i = y then 1 else 0) := by
    have h := congrFun (congrFun (rate_is_reset u v hu hv) (z i)) y
    simpa [pimGen] using h
  have hrow (i : Fin M) :
      (∑ y : Fin 2, rate2 u v (z i) y * (if z' = Function.update z i y then 1 else 0)) =
      (u + v) * ((∑ y, equilibrium u v y *
        (if z' = Function.update z i y then 1 else 0)) - if z' = z then 1 else 0) := by
    have hdiag :
        (∑ y : Fin 2, (if z i = y then (1 : ℝ) else 0) *
          (if z' = Function.update z i y then 1 else 0)) = if z' = z then 1 else 0 := by
      rw [Finset.sum_eq_single (z i)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    simp_rw [hentry, mul_assoc, sub_mul]
    rw [← mul_sum, sum_sub_distrib, hdiag]
  unfold moranMutQ
  simp only [Matrix.zero_apply, zero_mul, sum_const_zero, zero_add]
  simp_rw [hrow]
  rw [← mul_sum]

theorem moran_biallelic_zero_mutation (M : ℕ) (π : Fin 2 → ℝ) :
    moranMutQ (pimGen 0 π) M = moranMutQ (0 : Matrix (Fin 2) (Fin 2) ℝ) M := by
  have h : pimGen 0 π = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext i j
    simp [pimGen]
  rw [h]

end Rhone.Coalescent
