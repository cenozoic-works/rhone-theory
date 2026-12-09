/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.GeneratorLaw
public import Rhone.Coalescent.FlemingViot.MomentGenerator

/-! # The atom and positive-radius forms of the Λ-Fleming–Viot generator -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset
open scoped NNReal ENNReal

noncomputable def lambdaFVNormalizedEvent (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) *
    (x ^ (n - k + 1) - x ^ n)

theorem lambdaFVNormalizedEvent_of_ne_zero (x : ℝ) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : y ≠ 0) :
    lambdaFVNormalizedEvent x n y =
      (x * ((1 - y) * x + y) ^ n + (1 - x) * ((1 - y) * x) ^ n - x ^ n) / y ^ 2 := by
  rw [lambdaFV_jump_monomial x y hn]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)).symm

theorem lambdaFVNormalizedEvent_zero (x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    lambdaFVNormalizedEvent x n 0 = (n.choose 2 : ℝ) * x ^ (n - 1) * (1 - x) := by
  unfold lambdaFVNormalizedEvent
  rw [Finset.sum_eq_single 2]
  · have he : n - 2 + 1 = n - 1 := by omega
    have hx : x ^ n = x ^ (n - 1) * x := by
      conv_lhs => rw [show n = n - 1 + 1 by omega]
      rw [pow_succ]
    simp only [Nat.sub_self, pow_zero, sub_zero, one_pow, mul_one, he]
    rw [hx]
    ring
  · intro k hk hk₂
    have hp : 0 < k - 2 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [zero_pow hp.ne']
  · simp [hn]

theorem integral_lambdaFVNormalizedEvent {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (x : ℝ) (n : ℕ) :
    (∫ y in Set.Icc (0 : ℝ) 1, lambdaFVNormalizedEvent x n y ∂Λ) =
      ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * lambdaRate Λ n k *
        (x ^ (n - k + 1) - x ^ n) := by
  unfold lambdaFVNormalizedEvent
  rw [integral_finsetSum _ (fun k _ => ((integrableOn_lambdaIntegrand hΛ (k - 2) (n - k)).const_mul
    (n.choose k : ℝ)).mul_const (x ^ (n - k + 1) - x ^ n))]
  simp_rw [integral_mul_const, integral_const_mul, lambdaRate]

/-- Source: bertoin_le_gall2003, §5.2, Thm 3, eq. (17), pp. 280–282. -/
theorem lambdaFVIntervalTransition_normalized_monomial_derivative {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (x : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    HasDerivWithinAt
      (fun t : ℝ =>
        ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ n ∂(lambdaFVIntervalTransition hΛ t.toNNReal x))
      (∫ y in Set.Icc (0 : ℝ) 1, lambdaFVNormalizedEvent x n y ∂Λ) (Set.Ici 0) 0 := by
  rw [integral_lambdaFVNormalizedEvent hΛ]
  exact lambdaFVIntervalTransition_monomial_derivative hΛ x n

end Rhone.Coalescent
