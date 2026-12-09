/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Absorption
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # A finite-chain survival bound from a one-step Laplace test -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

def laplaceCountTest (a z : ℝ) : ℝ := 1 - Real.exp (-(a * z))

def laplaceCountRateStep (η a : ℝ) : ℝ := a - η * a ^ 2

theorem laplaceCountTest_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    0 ≤ laplaceCountTest a z :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hz)))

theorem laplaceCountTest_pos {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    0 < laplaceCountTest a z :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hz)))

theorem laplaceCountTest_le (a z : ℝ) : laplaceCountTest a z ≤ a * z := by
  unfold laplaceCountTest
  linarith [Real.one_sub_le_exp_neg (a * z)]

private theorem laplaceCountRateStep_pos {η a : ℝ} (ha : 0 < a) (hsmall : η * a < 1) :
    0 < laplaceCountRateStep η a := by
  unfold laplaceCountRateStep
  rw [show a - η * a ^ 2 = a * (1 - η * a) by ring]
  exact mul_pos ha (sub_pos.mpr hsmall)

private theorem laplaceCountRateStep_le {η a : ℝ} (hη : 0 ≤ η) :
    laplaceCountRateStep η a ≤ a := sub_le_self _ (mul_nonneg hη (sq_nonneg _))

private theorem inv_rate_iterate_le {η a₀ : ℝ} (hη : 0 < η) (h₀ : 0 < a₀)
    (hsmall : η * a₀ < 1) (t : ℕ) :
    let b := (laplaceCountRateStep η)^[t] a₀
    0 < b ∧ b ≤ a₀ ∧ b ≤ 1 / (1 / a₀ + η * (t : ℝ)) := by
  let B (n : ℕ) := (laplaceCountRateStep η)^[n] a₀
  have hind (n : ℕ) : 0 < B n ∧ B n ≤ a₀ ∧
      1 / a₀ + η * (n : ℝ) ≤ 1 / B n := by
    induction n with
    | zero => simp [B, h₀]
    | succ n ih =>
      have hn : B (n+1) = laplaceCountRateStep η (B n) :=
        Function.iterate_succ_apply' _ _ _
      have hs : η * B n < 1 := (mul_le_mul_of_nonneg_left ih.2.1 hη.le).trans_lt hsmall
      have hp := laplaceCountRateStep_pos ih.1 hs
      refine ⟨hn ▸ hp, hn ▸ (laplaceCountRateStep_le hη.le).trans ih.2.1, ?_⟩
      have hs' : 0 < 1 - η * B n := sub_pos.mpr hs
      have he : 1 / laplaceCountRateStep η (B n) =
          1 / B n + η / (1 - η * B n) := by
        rw [show laplaceCountRateStep η (B n) = B n * (1 - η * B n) by
          unfold laplaceCountRateStep; ring]
        rw [div_add_div 1 η ih.1.ne' hs'.ne']
        congr 1
        ring
      rw [hn, he, Nat.cast_succ]
      have hη' : η ≤ η / (1 - η * B n) := by
        apply (le_div_iff₀ hs').2
        exact mul_le_of_le_one_right hη.le
          (sub_le_self 1 (mul_nonneg hη.le ih.1.le))
      linarith [ih.2.2]
  obtain ⟨hp, hu, hinv⟩ := hind t
  refine ⟨hp, hu, ?_⟩
  have hden : 0 < 1 / a₀ + η * (t : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos one_pos h₀) (mul_nonneg hη.le (Nat.cast_nonneg _))
  have hh := one_div_le_one_div_of_le hden hinv
  rwa [one_div_one_div] at hh

namespace FinChain

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem survival_le_count_div_of_laplace_contraction (C : FinChain S) (D : Finset S)
    (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (d a₀ η : ℝ)
    (hd : 0 < d) (h₀ : 0 < a₀) (hη : 0 < η) (hsmall : η * a₀ < 1)
    (hlive : ∀ x ∈ Dᶜ, d ≤ f x)
    (hstep : ∀ a, 0 < a → a ≤ a₀ → ∀ x,
      C.expect (fun y => laplaceCountTest a (f y)) x ≤
        laplaceCountTest (laplaceCountRateStep η a) (f x))
    (t : ℕ) (x : S) :
    C.survival D t x ≤
      f x / (laplaceCountTest a₀ d * (1 / a₀ + η * (t : ℝ))) := by
  have hiter (n : ℕ) (a : ℝ) (ha : 0 < a) (hle : a ≤ a₀) :
      C.expectN n (fun y => laplaceCountTest a (f y)) x ≤
        laplaceCountTest ((laplaceCountRateStep η)^[n] a) (f x) := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [FinChain.expectN_succ', Function.iterate_succ_apply]
      apply (C.expectN_mono n (hstep a ha hle) x).trans
      exact ih _ (laplaceCountRateStep_pos ha
        ((mul_le_mul_of_nonneg_left hle hη.le).trans_lt hsmall))
        ((laplaceCountRateStep_le hη.le).trans hle)
  let b := (laplaceCountRateStep η)^[t] a₀
  let m := 1 / a₀ + η * (t : ℝ)
  let c := laplaceCountTest a₀ d
  have hc : 0 < c := laplaceCountTest_pos h₀ hd
  have hm : 0 < m := add_pos_of_pos_of_nonneg (div_pos one_pos h₀)
    (mul_nonneg hη.le (Nat.cast_nonneg _))
  have hb : b ≤ 1 / m := (inv_rate_iterate_le hη h₀ hsmall t).2.2
  have hfbound : C.expectN t (fun y => laplaceCountTest a₀ (f y)) x ≤ f x / m := calc
    _ ≤ laplaceCountTest b (f x) := hiter t a₀ h₀ le_rfl
    _ ≤ b * f x := laplaceCountTest_le _ _
    _ ≤ (1 / m) * f x := mul_le_mul_of_nonneg_right hb (hf x)
    _ = _ := by ring
  have hp : C.survival D t x * c ≤ C.expectN t (fun y => laplaceCountTest a₀ (f y)) x := by
    rw [FinChain.survival, sum_mul, FinChain.expectN_apply]
    calc
      _ ≤ ∑ y ∈ Dᶜ, C.stepN t x y * laplaceCountTest a₀ (f y) := by
        apply sum_le_sum
        intro y hy
        apply mul_le_mul_of_nonneg_left _ (C.stepN_nonneg _ _ _)
        unfold c laplaceCountTest
        apply sub_le_sub_left
        exact Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (hlive y hy) h₀.le))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (C.stepN_nonneg _ _ _) (laplaceCountTest_nonneg h₀.le (hf y))
  have h := (le_div_iff₀ hc).2 (hp.trans hfbound)
  exact h.trans_eq (by rw [div_div, mul_comm m c])

end FinChain

end Rhone.MarkovChain
