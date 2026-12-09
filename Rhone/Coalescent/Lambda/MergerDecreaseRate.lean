/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.MergerRates
public import Rhone.Coalescent.Lambda.SchweinsbergBound

/-! # Merger shapes and the decrease-rate sum -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

/-- Source: sauers2026_descent, “Descent.Coalescent.decreaseRate and
Descent.Coalescent.shapeDrop_lambda”. -/
theorem decreaseRate_eq_shapeDrop_sum (lam : ℕ → ℕ → ℝ) (b : ℕ) :
    decreaseRate lam b =
      ∑ k ∈ Finset.Icc 2 b, (shapeDrop ({k} : MergerShape) : ℝ) * (b.choose k : ℝ) * lam b k := by
  unfold decreaseRate
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [shapeDrop_lambda rfl, Nat.cast_sub hk1, Nat.cast_one]

end Rhone.Coalescent.ExchangeablePartition
