/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.EffectFaceAttraction

/-! # The spectral threshold for persistence of the optimum -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem effectFace_rate_ge_optimum_iff (ν a : A → ℝ) (S u : ℝ)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hν : ∑ j, ν j = 1)
    (hνpos : ∀ i, 0 < ν i) (ha : ∀ i, a i ≠ 0)
    {r : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) :
    1 - u ≤ r ↔ optimumMass ν a S u ≤ 0 := by
  let w (i : A) := fitness a S (some i)
  let c := 1 - u
  have hw (i : A) : 0 < w i := fitness_pos _ _ _
  have hw₁ (i : A) : w i < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (ha i))) (by positivity))
  have hrw : r = ∑ i, p i * w i := by
    calc
      r = ∑ j, r * p j := by rw [← mul_sum, hp.2.2.1, mul_one]
      _ = ∑ j, ∑ i, p i * effectFaceMatrix ν a S u i j :=
        sum_congr rfl fun j _ => (hp.2.2.2 j).symm
      _ = ∑ i, p i * w i := by
        rw [sum_comm]
        simp_rw [← mul_sum,
          effectFaceMatrix_sum_row ν a S u (fun i => (hνpos i).le) hν hu.le hu'.le]
        rfl
  have heig (j : A) : (r - c * w j) * p j = u * ν j * r := by
    have h := hp.2.2.2 j
    change (∑ i, p i * (w i * (c * (if i = j then 1 else 0) + u * ν j))) = _ at h
    simp_rw [mul_add, sum_add_distrib] at h
    have hdiag : (∑ i, p i * (w i * (c * (if i = j then 1 else 0)))) =
        p j * (w j * c) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have hred : (∑ i, p i * (w i * (u * ν j))) = r * (u * ν j) := by
      have hcoord (i : A) : p i * (w i * (u * ν j)) = (p i * w i) * (u * ν j) := by
        ring
      simp_rw [hcoord, ← sum_mul]
      rw [← hrw]
    rw [hdiag, hred] at h
    nlinarith only [h]
  have hden (j : A) : 0 < r - c * w j := by
    by_contra! hn
    have hpos := mul_pos (mul_pos hu (hνpos j)) hp.1
    rw [← heig j] at hpos
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (hp.2.1 j).le)) hpos
  let d (i : A) := u * ν i * w i / ((r - c * w i) * (1 - w i))
  have hd (i : A) : 0 < d i :=
    div_pos (mul_pos (mul_pos hu (hνpos i)) (hw i))
      (mul_pos (hden i) (sub_pos.mpr (hw₁ i)))
  have hα : optimumMass ν a S u = (c - r) * ∑ i, d i := by
    have hcoord (i : A) : p i - u * (ν i / (1 - w i)) = (c - r) * d i := by
      have hpi : p i = u * ν i * r / (r - c * w i) := by
        apply (eq_div_iff (hden i).ne').2
        simpa only [mul_comm (p i)] using heig i
      rw [hpi]
      dsimp [d]
      field_simp [(hden i).ne', (sub_pos.mpr (hw₁ i)).ne']
      ring
    calc
      _ = ∑ i, (p i - u * (ν i / (1 - w i))) := by
        rw [sum_sub_distrib, hp.2.2.1, ← mul_sum]
        rfl
      _ = _ := by simp_rw [hcoord, ← mul_sum]
  have hne : (univ : Finset A).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, hi⟩ := hne
  have hsum : 0 < ∑ i, d i := sum_pos' (fun j _ => (hd j).le) ⟨i, hi, hd i⟩
  change c ≤ r ↔ _
  rw [hα]
  constructor
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hsum.le
  · intro h
    by_contra! hlt
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hlt) hsum)

end Rhone.MarkovChain.HouseOfCards
