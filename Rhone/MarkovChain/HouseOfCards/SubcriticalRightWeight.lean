/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.FullTransport

/-! # The positive right-eigenvector weight in the strict subcritical regime -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

theorem exists_subcritical_right_weight (ν a : A → ℝ) (S u : ℝ)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hν : ∑ i, ν i = 1)
    (hνpos : ∀ i, 0 < ν i) (ha : ∀ i, a i ≠ 0)
    {r : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p)
    (hcr : 1 - u < r) :
    ∃ h : Option A → ℝ, (∀ j, 0 < h j) ∧ (∀ j : A, h (some j) < h none) ∧
      ∀ i : Option A,
        (∑ j, optimumEffectMatrix (1 - u) (fun k => u * ν k) (effectFaceMatrix ν a S u) i j *
          h j) = r * h i := by
  let G := effectFaceMatrix ν a S u
  have hG := effectFaceMatrix_pos ν a S u hu hu'.le hνpos
  have hrow (i : A) : ∑ j, G i j ≤ 1 := by
    dsimp [G]
    rw [effectFaceMatrix_sum_row ν a S u (fun i => (hνpos i).le) hν hu.le hu'.le]
    exact fitness_le_one a S hS _
  have hG₁ (i j : A) : G i j ≤ 1 :=
    (single_le_sum (fun k _ => (hG i k).le) (mem_univ j)).trans (hrow i)
  have hGt (i j : A) : 0 < Gᵀ i j := hG j i
  have hbound (i : A) : ∑ j, Gᵀ i j ≤ (Fintype.card A : ℝ) := calc
    _ ≤ ∑ _j : A, (1 : ℝ) := sum_le_sum fun j _ => hG₁ j i
    _ = _ := by simp
  obtain ⟨r', e, he⟩ := exists_isPositiveMatrixEigenlaw Gᵀ hGt _ hbound
  have heig (i : A) : (∑ j, G i j * e j) = r' * e i := by
    simpa only [transpose_apply, mul_comm (e _)] using he.2.2.2 i
  have hre : r = r' := by
    let s := ∑ i, p i * e i
    obtain ⟨i⟩ := ‹Nonempty A›
    have hs : 0 < s := sum_pos' (fun j _ => mul_nonneg (hp.2.1 j).le (he.2.1 j).le)
      ⟨i, mem_univ _, mul_pos (hp.2.1 i) (he.2.1 i)⟩
    apply mul_right_cancel₀ hs.ne'
    calc
      r * s = ∑ j, (∑ i, p i * G i j) * e j := by
        change _ = ∑ j, (∑ i, p i * effectFaceMatrix ν a S u i j) * e j
        simp_rw [hp.2.2.2]
        simp only [s, mul_assoc, mul_sum]
      _ = ∑ i, p i * ∑ j, G i j * e j := by
        simp_rw [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      _ = _ := by
        simp_rw [heig, mul_left_comm (p _) r', ← mul_sum]
        rfl
  let C := u * ∑ j, ν j * e j
  let c := 1 - u
  let b := C / (r - c)
  obtain ⟨i₀⟩ := ‹Nonempty A›
  have hC : 0 < C := mul_pos hu (sum_pos'
    (fun i _ => mul_nonneg (hνpos i).le (he.2.1 i).le)
    ⟨i₀, mem_univ _, mul_pos (hνpos i₀) (he.2.1 i₀)⟩)
  have hb : 0 < b := div_pos hC (sub_pos.mpr hcr)
  refine ⟨Option.elim' b e, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact hb
    | some j => exact he.2.1 j
  · intro i
    let w := fitness a S (some i)
    have hw : 0 < w := fitness_pos _ _ _
    have hw₁ : w < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (ha i))) (by positivity))
    have hl := heig i
    rw [← hre] at hl
    change (∑ j, w * (c * (if i = j then 1 else 0) + u * ν j) * e j) = _ at hl
    have hterm (j : A) : w * (c * (if i = j then 1 else 0) + u * ν j) * e j =
        (if i = j then w * c * e j else 0) + w * u*(ν j * e j) := by
      split_ifs <;> ring
    simp_rw [hterm, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum] at hl
    have hform : (r - c * w) * e i = w * C := by
      dsimp [C]
      linarith [show w * u * (∑ j, ν j * e j) = w * (u * ∑ j, ν j * e j) by ring]
    have hden : 0 < r - c * w := by
      have hc : 0 ≤ c := sub_nonneg.mpr hu'.le
      have hh := mul_le_of_le_one_right hc hw₁.le
      linarith
    change e i < b
    have hbb : b * (r - c) = C := div_mul_cancel₀ _ (sub_pos.mpr hcr).ne'
    apply (mul_lt_mul_iff_right₀ hden).1
    rw [hform, ← hbb]
    have hd : w * (r - c) < r - c * w := by nlinarith [mul_pos hp.1 (sub_pos.mpr hw₁)]
    calc
      w * (b * (r - c)) = b * (w * (r - c)) := by ring
      _ < _ := by
        rw [mul_comm (r - c * w) b]
        exact mul_lt_mul_of_pos_left hd hb
  · intro i
    cases i with
    | none =>
      rw [Fintype.sum_option]
      change c * b + ∑ j, (u * ν j) * e j = r * b
      have he : (∑ j, (u * ν j) * e j) = C := by
        dsimp [C]
        simp_rw [mul_assoc, ← mul_sum]
      rw [he]
      dsimp [b]
      have hden : r - c ≠ 0 := (sub_pos.mpr hcr).ne'
      field_simp [hden]
      ring
    | some i =>
      rw [Fintype.sum_option]
      change 0 * b + ∑ j, G i j * e j = _
      rw [zero_mul, zero_add, heig, hre]
      rfl

end Rhone.MarkovChain.HouseOfCards
