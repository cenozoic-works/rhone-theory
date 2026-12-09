/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.KLFinite
public import Rhone.Probability.FiniteDivergence.Redraw
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Fisher information under a finite stochastic channel -/

@[expose] public section

namespace Rhone.Probability.Fisher

open Finset Rhone.Probability.FiniteDivergence

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def scoreInformation (p : FiniteLaw α) (score : α → ℝ) : ℝ :=
  ∑ a, p.mass a * (score a) ^ 2

noncomputable def channelScore (p : FiniteLaw α) (K : α → FiniteLaw β)
    (score : α → ℝ) (b : β) : ℝ :=
  (∑ a, p.mass a * (K a).mass b * score a) / (mixture p K).mass b

theorem scoreInformation_mixture_le (p : FiniteLaw α) (K : α → FiniteLaw β)
    (score : α → ℝ) :
    scoreInformation (mixture p K) (channelScore p K score) ≤ scoreInformation p score := by
  classical
  have hquot (q z : ℝ) : q * (z / q) ^ 2 = z ^ 2 / q := by
    by_cases hq : q = 0
    · simp [hq]
    · field_simp [hq]
  have hfiber (b : β) :
      (∑ a, p.mass a * (K a).mass b * score a) ^ 2 / (mixture p K).mass b ≤
        ∑ a, p.mass a * (K a).mass b * (score a) ^ 2 := by
    have hnn : ∀ a, 0 ≤ p.mass a * (K a).mass b :=
      fun a => mul_nonneg (p.nonneg a) ((K a).nonneg b)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (R := ℝ) Finset.univ
      (r := fun a => p.mass a * (K a).mass b * score a)
      (f := fun a => p.mass a * (K a).mass b)
      (g := fun a => p.mass a * (K a).mass b * (score a) ^ 2)
      (fun a _ => hnn a)
      (fun a _ => mul_nonneg (hnn a) (sq_nonneg _))
      (fun a _ => le_of_eq (by ring))
    apply div_le_of_le_mul₀ ((mixture p K).nonneg b)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hnn a) (sq_nonneg _))
    calc
      (∑ a, p.mass a * (K a).mass b * score a) ^ 2
          ≤ (mixture p K).mass b *
              ∑ a, p.mass a * (K a).mass b * (score a) ^ 2 := hcs
      _ = (∑ a, p.mass a * (K a).mass b * (score a) ^ 2) *
          (mixture p K).mass b := mul_comm _ _
  unfold scoreInformation
  calc
    (∑ b, (mixture p K).mass b * (channelScore p K score b) ^ 2)
        = ∑ b, (∑ a, p.mass a * (K a).mass b * score a) ^ 2 /
            (mixture p K).mass b :=
          Finset.sum_congr rfl fun b _ => hquot _ _
    _ ≤ ∑ b, ∑ a, p.mass a * (K a).mass b * (score a) ^ 2 :=
      Finset.sum_le_sum fun b _ => hfiber b
    _ = ∑ a, p.mass a * (score a) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        (∑ b, p.mass a * (K a).mass b * (score a) ^ 2)
            = p.mass a * (score a) ^ 2 * ∑ b, (K a).mass b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
        _ = p.mass a * (score a) ^ 2 := by rw [(K a).total, mul_one]

theorem fisherScore_mixture_le_of_differentiable (p : ℝ → FiniteLaw α)
    (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) :
    fisherScore (fun t b => (mixture (p t) K).mass b) θ ≤
      fisherScore (fun t a => (p t).mass a) θ := by
  classical
  let score : α → ℝ := fun a => deriv (fun t => (p t).mass a) θ / (p θ).mass a
  have hquot (q z : ℝ) : q * (z / q) ^ 2 = z ^ 2 / q := by
    by_cases hq : q = 0
    · simp [hq]
    · field_simp [hq]
  have hdout (b : β) :
      HasDerivAt (fun t => (mixture (p t) K).mass b)
        (∑ a, deriv (fun t => (p t).mass a) θ * (K a).mass b) θ := by
    change HasDerivAt (fun t => ∑ a, (p t).mass a * (K a).mass b) _ θ
    exact HasDerivAt.fun_sum fun a _ => (hd a).hasDerivAt.mul_const ((K a).mass b)
  have hnum (b : β) :
      (∑ a, (p θ).mass a * (K a).mass b * score a) =
        deriv (fun t => (mixture (p t) K).mass b) θ := by
    rw [(hdout b).deriv]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hzero : (p θ).mass a = 0
    · have hmin : IsLocalMin (fun t : ℝ => (p t).mass a) θ :=
        Filter.Eventually.of_forall fun t => by simpa [hzero] using (p t).nonneg a
      have hderiv_zero : deriv (fun t => (p t).mass a) θ = 0 := hmin.deriv_eq_zero
      simp [score, hzero, hderiv_zero]
    · dsimp [score]
      field_simp [hzero]
  have hout : scoreInformation (mixture (p θ) K) (channelScore (p θ) K score) =
      fisherScore (fun t b => (mixture (p t) K).mass b) θ := by
    unfold scoreInformation fisherScore
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold channelScore
    rw [hquot, hnum b]
  have hin : scoreInformation (p θ) score =
      fisherScore (fun t a => (p t).mass a) θ := by
    unfold scoreInformation fisherScore
    exact Finset.sum_congr rfl fun a _ => hquot _ _
  calc
    fisherScore (fun t b => (mixture (p t) K).mass b) θ
        = scoreInformation (mixture (p θ) K) (channelScore (p θ) K score) := hout.symm
    _ ≤ scoreInformation (p θ) score := scoreInformation_mixture_le (p θ) K score
    _ = fisherScore (fun t a => (p t).mass a) θ := hin

theorem fisherScore_mixture_le (p : ℝ → FiniteLaw α) (K : α → FiniteLaw β) (θ : ℝ)
    (hp : ∀ a, (p θ).mass a ≠ 0)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) :
    fisherScore (fun t b => (mixture (p t) K).mass b) θ ≤
      fisherScore (fun t a => (p t).mass a) θ := by
  exact (fun _ : ∀ a, (p θ).mass a ≠ 0 =>
    fisherScore_mixture_le_of_differentiable p K θ hd) hp

end Rhone.Probability.Fisher
