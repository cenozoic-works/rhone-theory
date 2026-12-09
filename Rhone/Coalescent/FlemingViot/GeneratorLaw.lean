/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.Semigroup
public import Rhone.Coalescent.Lambda.InfiniteLambdaBlockCount

/-! # The polynomial generator of the neutral Λ frequency semigroup -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Rhone.MarkovChain
open scoped Matrix NNReal ENNReal

namespace Rhone.Coalescent

local notation "I" => Set.Icc (0 : ℝ) 1

theorem lambdaFVIntervalTransition_monomial_derivative {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)
    (x : I) (n : ℕ) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ y : I, (y : ℝ) ^ n ∂(lambdaFVIntervalTransition hΛ t.toNNReal x))
      (∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * lambdaRate Λ n k *
        ((x : ℝ) ^ (n - k + 1) - (x : ℝ) ^ n)) (Set.Ici 0) 0 := by
  let R := lambdaBlockChain Λ n
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun j _ => (R.hasDerivAt_semigroup 0 (Fin.last n) j).mul_const ((x : ℝ) ^ j.val))
  rw [R.semigroup_zero, one_mul] at hd
  have he := lambdaBlockChain_generator_eq_mergers Λ n (Fin.last n) (fun j => (x : ℝ) ^ j)
  simp only [Fin.val_last] at he
  change (∑ j, R.Q (Fin.last n) j * (x : ℝ) ^ j.val) = _ at he
  rw [he] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) Set.self_mem_Ici
  rw [integral_lambdaFVIntervalTransition_pow, lambdaFVMoment_eq_blockCountOperator,
    Real.coe_toNNReal t ht]
  rfl

end Rhone.Coalescent
