/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixConditionalAttraction

/-! # Uniform mass bounds for unnormalized positive-matrix powers -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Matrix

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

theorem exists_positiveMatrix_power_mass_comparison
    (G : Matrix A A ℝ) {r d : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw G r p) (hd : 0 < d)
    (hfloor : ∀ i j, d ≤ G i j) (hrow : ∀ i, ∑ j, G i j ≤ 1) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ (μ : A → ℝ),
      (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) → ∀ k : ℕ,
        l * r ^ k ≤ ∑ i, (μ ᵥ* G ^ k) i ∧ (∑ i, (μ ᵥ* G ^ k) i) ≤ L * r ^ k := by
  obtain ⟨i₀⟩ := ‹Nonempty A›
  obtain ⟨j₀, _, hj₀⟩ := exists_min_image univ p ⟨i₀, mem_univ _⟩
  let l := min 1 (d / r)
  let L := max 1 (1 / (r * p j₀))
  have hl : 0 < l := lt_min one_pos (div_pos hd hp.1)
  have hL : 0 < L := one_pos.trans_le (le_max_left _ _)
  refine ⟨l, L, hl, hL, ?_⟩
  intro μ hμ₀ hμ k
  have hn (i j : A) : 0 ≤ G i j := hd.le.trans (hfloor i j)
  have hG₁ (i j : A) : G i j ≤ 1 :=
    (single_le_sum (fun k _ => hn i k) (mem_univ j)).trans (hrow i)
  have hp₁ (j : A) : p j ≤ 1 := by
    rw [← hp.2.2.1]
    exact single_le_sum (fun k _ => (hp.2.1 k).le) (mem_univ j)
  have hμG (j : A) : d ≤ (μ ᵥ* G) j ∧ (μ ᵥ* G) j ≤ 1 := by
    rw [vecMul, dotProduct]
    constructor
    · calc
        d = ∑ i, μ i * d := by rw [← sum_mul, hμ, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfloor i j) (hμ₀ i)
    · calc
        _ ≤ ∑ i, μ i * 1 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hG₁ i j) (hμ₀ i)
        _ = 1 := by simp [hμ]
  have hlcoord (j : A) : l * r * p j ≤ d := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (d / r)) hp.1.le
    rw [div_mul_cancel₀ _ hp.1.ne'] at h
    exact (mul_le_of_le_one_right (mul_nonneg hl.le hp.1.le) (hp₁ j)).trans h
  have hLcoord (j : A) : 1 ≤ L * r * p j := by
    have hpr := mul_pos hp.1 (hp.2.1 j₀)
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / (r * p j₀))) hpr.le
    rw [div_mul_cancel₀ _ hpr.ne'] at h
    calc
      _ ≤ L * (r * p j₀) := h
      _ ≤ L * (r * p j) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hj₀ j (mem_univ j)) hp.1.le) hL.le
      _ = _ := by ring
  have hind (n : ℕ) (j : A) :
      l * r ^ (n+1) * p j ≤ (μ ᵥ* G ^ (n+1)) j ∧
        (μ ᵥ* G ^ (n+1)) j ≤ L * r ^ (n+1) * p j := by
    induction n generalizing j with
    | zero =>
      simp only [zero_add, pow_one]
      exact ⟨(hlcoord j).trans (hμG j).1, (hμG j).2.trans (hLcoord j)⟩
    | succ n ih =>
      rw [pow_succ G, ← vecMul_vecMul, vecMul, dotProduct]
      have hterm (s : ℝ) :
          (∑ i, (s * r ^ (n+1) * p i) * G i j) = s * r ^ (n+1+1) * p j := by
        simp_rw [mul_assoc (s * r ^ (n+1)), ← mul_sum]
        rw [hp.2.2.2 j, pow_succ]
        ring
      exact ⟨(hterm l ▸ sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (ih i).1 (hn i j))),
        (hterm L ▸ sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (ih i).2 (hn i j)))⟩
  cases k with
  | zero =>
    simpa only [pow_zero, vecMul_one, hμ, mul_one] using
      And.intro (min_le_left 1 (d / r)) (le_max_left 1 (1 / (r * p j₀)))
  | succ n =>
    have he (s : ℝ) : (∑ j, s * r ^ (n + 1) * p j) = s * r ^ (n + 1) := by
      rw [← mul_sum, hp.2.2.1, mul_one]
    exact ⟨he l ▸ sum_le_sum (fun j _ => (hind n j).1),
      he L ▸ sum_le_sum (fun j _ => (hind n j).2)⟩

end Rhone.MarkovChain
