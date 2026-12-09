/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.LaplaceCountSurvival

/-! # Finite-chain survival when the Laplace rate includes near-critical growth -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

def growthLaplaceCountRateStep (M η a : ℝ) : ℝ := M * laplaceCountRateStep η a

private theorem growthLaplaceCountRateStep_invariant {M η a₀ a : ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (h₀ : 0 < a₀) (hsmall : 2 * η * a₀ < 1)
    (hedge : M * (1 - η * a₀) ≤ 1) (ha : 0 < a) (ha₀ : a ≤ a₀) :
    0 < growthLaplaceCountRateStep M η a ∧ growthLaplaceCountRateStep M η a ≤ a₀ := by
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hh := mul_le_mul_of_nonneg_left ha₀ hη.le
  have hp : 0 < 1 - η * a := by nlinarith [mul_nonneg hη.le h₀.le]
  have hb : 0 ≤ 1 - η * (a + a₀) := by nlinarith
  have hpow : a - η * a ^ 2 ≤ a₀ - η * a₀ ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₀) hb]
  unfold growthLaplaceCountRateStep laplaceCountRateStep
  refine ⟨?_, (mul_le_mul_of_nonneg_left hpow hM'.le).trans ?_⟩
  · rw [show a - η * a ^ 2 = a * (1 - η * a) by ring]
    exact mul_pos hM' (mul_pos ha hp)
  · rw [show M * (a₀ - η * a₀ ^ 2) = (M * (1 - η * a₀)) * a₀ by ring]
    exact mul_le_of_le_one_left h₀.le hedge

theorem growthLaplaceCountRateStep_iterate_le {M η a₀ : ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (h₀ : 0 < a₀) (hsmall : 2 * η * a₀ < 1)
    (hedge : M * (1 - η * a₀) ≤ 1) (t : ℕ) :
    (growthLaplaceCountRateStep M η)^[t] a₀ ≤ M ^ t / (1 / a₀ + η * (t : ℝ)) := by
  let B (n : ℕ) := (growthLaplaceCountRateStep M η)^[n] a₀
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hind (n : ℕ) : 0 < B n ∧ B n ≤ a₀ ∧ 1 / a₀ + η * (n : ℝ) ≤ M ^ n / B n := by
    induction n with
    | zero => simp [B, h₀]
    | succ n ih =>
      have hn : B (n + 1) = growthLaplaceCountRateStep M η (B n) :=
        Function.iterate_succ_apply' _ _ _
      have hnext := growthLaplaceCountRateStep_invariant hM hη h₀ hsmall hedge ih.1 ih.2.1
      refine ⟨hn ▸ hnext.1, hn ▸ hnext.2, ?_⟩
      have hh := mul_le_mul_of_nonneg_left ih.2.1 hη.le
      have hv : 0 < 1 - η * B n := by nlinarith [mul_nonneg hη.le h₀.le]
      have he : M ^ (n + 1) / B (n + 1) =
          M ^ n / B n + (M ^ n) * (η / (1 - η * B n)) := by
        rw [hn, pow_succ, growthLaplaceCountRateStep, laplaceCountRateStep,
          show B n - η * B n ^ 2 = B n * (1 - η * B n) by ring]
        rw [mul_comm (M ^ n) M, mul_div_mul_left _ _ hM'.ne']
        have hs : 1 / (B n * (1 - η * B n)) = 1 / B n + η / (1 - η * B n) := by
          rw [div_add_div 1 η ih.1.ne' hv.ne']
          congr 1
          ring
        rw [show M ^ n / (B n * (1 - η * B n)) =
          M ^ n * (1 / (B n * (1 - η * B n))) by ring, hs]
        ring
      rw [he, Nat.cast_succ]
      have hη' : η ≤ η / (1 - η * B n) := by
        apply (le_div_iff₀ hv).2
        exact mul_le_of_le_one_right hη.le
          (sub_le_self _ (mul_nonneg hη.le ih.1.le))
      have hgain : η ≤ (M ^ n) * (η / (1 - η * B n)) :=
        hη'.trans (le_mul_of_one_le_left (div_nonneg hη.le hv.le) (one_le_pow₀ hM))
      linarith only [ih.2.2, hgain]
  obtain ⟨hp, _, hi⟩ := hind t
  have hden : 0 < 1 / a₀ + η * (t : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos one_pos h₀) (mul_nonneg hη.le (Nat.cast_nonneg _))
  apply (le_div_iff₀ hden).2
  rw [mul_comm]
  exact (le_div_iff₀ hp).1 hi

namespace FinChain

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem survival_le_count_div_of_growth_laplace (C : FinChain S) (D : Finset S)
    (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (d M a₀ η : ℝ)
    (hd : 0 < d) (hM : 1 ≤ M) (h₀ : 0 < a₀) (hη : 0 < η) (hsmall : 2 * η * a₀ < 1)
    (hedge : M * (1 - η * a₀) ≤ 1) (hlive : ∀ x ∈ Dᶜ, d ≤ f x)
    (hstep : ∀ a, 0 < a → a ≤ a₀ → ∀ x,
      C.expect (fun y => laplaceCountTest a (f y)) x ≤
        laplaceCountTest (growthLaplaceCountRateStep M η a) (f x))
    (t : ℕ) (x : S) :
    C.survival D t x ≤
      (M ^ t * f x) / (laplaceCountTest a₀ d * (1 / a₀ + η * (t : ℝ))) := by
  have hiter (n : ℕ) (a : ℝ) (ha : 0 < a) (hle : a ≤ a₀) :
      C.expectN n (fun y => laplaceCountTest a (f y)) x ≤
        laplaceCountTest ((growthLaplaceCountRateStep M η)^[n] a) (f x) := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [FinChain.expectN_succ', Function.iterate_succ_apply]
      have hi := growthLaplaceCountRateStep_invariant hM hη h₀ hsmall hedge ha hle
      exact (C.expectN_mono n (hstep a ha hle) x).trans (ih _ hi.1 hi.2)
  let b := (growthLaplaceCountRateStep M η)^[t] a₀
  let m := 1 / a₀ + η * (t : ℝ)
  let c := laplaceCountTest a₀ d
  have hc : 0 < c := laplaceCountTest_pos h₀ hd
  have hstep' : C.expectN t (fun y => laplaceCountTest a₀ (f y)) x ≤ (M ^ t * f x) / m := calc
    _ ≤ laplaceCountTest b (f x) := hiter t a₀ h₀ le_rfl
    _ ≤ b * f x := laplaceCountTest_le _ _
    _ ≤ (M ^ t / m) * f x := mul_le_mul_of_nonneg_right
      (growthLaplaceCountRateStep_iterate_le hM hη h₀ hsmall hedge t) (hf x)
    _ = _ := div_mul_eq_mul_div ..
  have hprob : C.survival D t x * c ≤
      C.expectN t (fun y => laplaceCountTest a₀ (f y)) x := by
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
  have h := (le_div_iff₀ hc).2 (hprob.trans hstep')
  exact h.trans_eq (by rw [div_div, mul_comm m c])

end FinChain

end Rhone.MarkovChain
