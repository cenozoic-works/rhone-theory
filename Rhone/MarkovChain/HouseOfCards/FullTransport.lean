/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.OptimumEffectTransport
public import Rhone.MarkovChain.HouseOfCards.EffectFaceAttraction

/-! # Full deterministic census transport through the block matrix -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Matrix Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem normalizedMatrix_iterate_eq_power_of_pos_row
    (G : Matrix X X ℝ) (hG : ∀ i j, 0 ≤ G i j) (hrows : ∀ i, 0 < ∑ j, G i j)
    (μ : X → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (t : ℕ) :
    ((normalizedPositiveMatrixStep G)^[t]) μ = normalizedPositiveMatrixStep (G ^ t) μ := by
  have hmass (k : ℕ) : 0 < ∑ j, (μ ᵥ* G ^ k) j := by
    induction k with
    | zero => simp [hμ]
    | succ k ih =>
      rw [pow_succ G, ← vecMul_vecMul]
      simp only [vecMul, dotProduct] at ih ⊢
      rw [sum_comm]
      simp_rw [← mul_sum]
      let v (i : X) := ∑ j, μ j * (G ^ k) j i
      have hv (i : X) : 0 ≤ v i := sum_nonneg fun j _ =>
        mul_nonneg (hμ₀ j) (Matrix.pow_apply_nonneg hG k j i)
      obtain ⟨i, hi, hi'⟩ := (sum_pos_iff_of_nonneg (fun i _ => hv i)).1 ih
      exact sum_pos' (fun i _ => mul_nonneg (hv i) (hrows i).le)
        ⟨i, hi, mul_pos hi' (hrows i)⟩
  induction t with
  | zero =>
    funext j
    change μ j = (μ ᵥ* G ^ 0) j / ∑ k, (μ ᵥ* G ^ 0) k
    rw [pow_zero, vecMul_one, hμ, div_one]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    let x := μ ᵥ* G ^ t
    let m := ∑ k, x k
    funext j
    change (∑ i, (x i / m) * G i j) / (∑ k, ∑ i, (x i / m) * G i k) = _
    have he (k : X) : (∑ i, (x i / m) * G i k) = (x ᵥ* G) k / m := by
      rw [vecMul, dotProduct, sum_div]
      exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    simp_rw [he, ← sum_div]
    change _ = (μ ᵥ* G ^ (t + 1)) j / (∑ k, (μ ᵥ* G ^ (t + 1)) k)
    rw [pow_succ G, ← vecMul_vecMul]
    exact div_div_div_cancel_right₀ (hmass t).ne' _ _

namespace HouseOfCards

variable {A : Type*} [Fintype A] [DecidableEq A]

variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1-u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

omit [Fintype A] in
theorem optimumEffectMatrix_eq_fitness_mul_pim (i j : Option A) :
    (M) i j = fitness a S i * Dynamics.MutationModels.pimTransition u (redraw ν) i j := by
  cases i <;> cases j <;>
    simp [optimumEffectMatrix, effectFaceMatrix, Dynamics.MutationModels.pimTransition,
      fitness, redraw]

include hν₀ hν hu₀ hu₁ in
theorem mutationSelection_iterate_eq_optimumEffectPower
    (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (t : ℕ) :
    ((mutationSelection ν a S u)^[t]) p = normalizedPositiveMatrixStep ((M) ^ t) p := by
  have hνredraw₀ (j : Option A) : 0 ≤ redraw ν j := by
    cases j with
    | none => exact le_rfl
    | some i => exact hν₀ i
  have hνredraw : ∑ j, redraw ν j = 1 := by simpa [Fintype.sum_option, redraw] using hν
  have hmarkov := Dynamics.MutationModels.pim_markov u (redraw ν) hνredraw₀ hνredraw hu₀ hu₁
  have hrow (i : Option A) : ∑ j, (M) i j = fitness a S i := by
    simp_rw [optimumEffectMatrix_eq_fitness_mul_pim]
    rw [← mul_sum, hmarkov.2 i, mul_one]
  have hM (i j : Option A) : 0 ≤ (M) i j := by
    rw [optimumEffectMatrix_eq_fitness_mul_pim]
    exact mul_nonneg (fitness_pos a S i).le (hmarkov.1 i j)
  have hn : mutationSelection ν a S u = normalizedPositiveMatrixStep (M) := by
    funext p j
    have hden : (∑ k, ∑ i, p i * (M) i k) = ∑ i, p i * fitness a S i := by
      rw [sum_comm]
      simp_rw [← mul_sum, hrow]
    unfold mutationSelection normalizedPositiveMatrixStep
    rw [hden, sum_div]
    apply sum_congr rfl
    intro i _
    rw [optimumEffectMatrix_eq_fitness_mul_pim]
    ring
  rw [hn, normalizedMatrix_iterate_eq_power_of_pos_row _ hM _ _ hp₀ hp]
  intro i
  rw [hrow]
  exact fitness_pos a S i

end HouseOfCards

end Rhone.MarkovChain
