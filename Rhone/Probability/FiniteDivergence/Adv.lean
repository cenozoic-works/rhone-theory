/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic

/-! # Advantage of a test is bounded by total variation, with Neyman-Pearson attainment -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α : Type*} [Fintype α]

noncomputable def adv (φ : α → ℝ) (q p : FiniteLaw α) : ℝ :=
  (∑ x, φ x * q.mass x) - ∑ x, φ x * p.mass x

noncomputable def npDetector (q p : FiniteLaw α) : α → ℝ :=
  fun x => if p.mass x < q.mass x then 1 else 0

theorem tv_eq_sum_pos_part (q p : FiniteLaw α) :
    tv q p = ∑ x ∈ Finset.univ.filter (fun x => p.mass x < q.mass x), (q.mass x - p.mass x) := by
  classical
  set D : α → ℝ := fun x => q.mass x - p.mass x with hD
  set A : Finset α := Finset.univ.filter (fun x => p.mass x < q.mass x) with hAdef
  set B : Finset α := Finset.univ.filter (fun x => ¬ p.mass x < q.mass x) with hBdef
  have hsplitD : (∑ x ∈ A, D x) + ∑ x ∈ B, D x = ∑ x, D x :=
    Finset.sum_filter_add_sum_filter_not _ _ D
  have hsplitAbs : (∑ x ∈ A, |D x|) + ∑ x ∈ B, |D x| = ∑ x, |D x| :=
    Finset.sum_filter_add_sum_filter_not _ _ (fun x => |D x|)
  have hsum0 : ∑ x, D x = 0 := by
    simp only [hD]
    rw [Finset.sum_sub_distrib, q.total, p.total]; ring
  have hAeq : ∀ x ∈ A, |D x| = D x := by
    intro x hx
    have hx' : p.mass x < q.mass x := (Finset.mem_filter.mp hx).2
    exact abs_of_nonneg (by simp only [hD]; linarith)
  have hBeq : ∀ x ∈ B, |D x| = -(D x) := by
    intro x hx
    have hx' : ¬ p.mass x < q.mass x := (Finset.mem_filter.mp hx).2
    push Not at hx'
    exact abs_of_nonpos (by simp only [hD]; linarith)
  have hAB : (∑ x ∈ A, |D x|) = ∑ x ∈ A, D x := Finset.sum_congr rfl hAeq
  have hBB : (∑ x ∈ B, |D x|) = ∑ x ∈ B, -(D x) := Finset.sum_congr rfl hBeq
  have hBneg : (∑ x ∈ B, -(D x)) = - ∑ x ∈ B, D x := by
    rw [Finset.sum_neg_distrib]
  have hSAB : (∑ x ∈ A, D x) + ∑ x ∈ B, D x = 0 := by rw [hsplitD, hsum0]
  have : (∑ x, |D x|) = 2 * ∑ x ∈ A, D x := by
    rw [← hsplitAbs, hAB, hBB, hBneg]
    linarith [hSAB]
  change tv q p = ∑ x ∈ A, D x
  unfold tv
  rw [show (fun x => q.mass x - p.mass x) = D from rfl] at *
  rw [this]
  ring

theorem adv_le_tv (q p : FiniteLaw α) (φ : α → ℝ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    adv φ q p ≤ tv q p := by
  classical
  have hadv : adv φ q p = ∑ x, φ x * (q.mass x - p.mass x) := by
    unfold adv
    rw [← Finset.sum_sub_distrib]
    congr 1
    ext x
    ring
  rw [hadv, tv_eq_sum_pos_part q p]
  set A : Finset α := Finset.univ.filter (fun x => p.mass x < q.mass x) with hAdef
  set B : Finset α := Finset.univ.filter (fun x => ¬ p.mass x < q.mass x) with hBdef
  have hsplit : (∑ x ∈ A, φ x * (q.mass x - p.mass x)) + ∑ x ∈ B, φ x * (q.mass x - p.mass x) =
      ∑ x, φ x * (q.mass x - p.mass x) :=
    Finset.sum_filter_add_sum_filter_not _ _ (fun x => φ x * (q.mass x - p.mass x))
  have hAle : ∀ x ∈ A, φ x * (q.mass x - p.mass x) ≤ q.mass x - p.mass x := by
    intro x hx
    have hx' : p.mass x < q.mass x := (Finset.mem_filter.mp hx).2
    have : 0 ≤ q.mass x - p.mass x := by linarith
    calc φ x * (q.mass x - p.mass x) ≤ 1 * (q.mass x - p.mass x) :=
          mul_le_mul_of_nonneg_right (h1 x) this
      _ = q.mass x - p.mass x := by ring
  have hBle : ∀ x ∈ B, φ x * (q.mass x - p.mass x) ≤ 0 := by
    intro x hx
    have hx' : ¬ p.mass x < q.mass x := (Finset.mem_filter.mp hx).2
    push Not at hx'
    have hnp : q.mass x - p.mass x ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (h0 x) hnp
  have hAsum : (∑ x ∈ A, φ x * (q.mass x - p.mass x)) ≤ ∑ x ∈ A, (q.mass x - p.mass x) :=
    Finset.sum_le_sum hAle
  have hBsum : (∑ x ∈ B, φ x * (q.mass x - p.mass x)) ≤ 0 :=
    (Finset.sum_le_sum hBle).trans_eq (by simp)
  linarith [hsplit, hAsum, hBsum]

theorem adv_npDetector (q p : FiniteLaw α) :
    adv (npDetector q p) q p = tv q p := by
  classical
  rw [tv_eq_sum_pos_part q p]
  unfold adv npDetector
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
    (fun x => p.mass x < q.mass x) (fun x => (if p.mass x < q.mass x then (1:ℝ) else 0) * q.mass x -
      (if p.mass x < q.mass x then (1:ℝ) else 0) * p.mass x)]
  have hA : ∀ x ∈ Finset.univ.filter (fun x => p.mass x < q.mass x),
      (if p.mass x < q.mass x then (1:ℝ) else 0) * q.mass x -
        (if p.mass x < q.mass x then (1:ℝ) else 0) * p.mass x = q.mass x - p.mass x := by
    intro x hx
    have : p.mass x < q.mass x := (Finset.mem_filter.mp hx).2
    simp [this]
  have hB : ∀ x ∈ Finset.univ.filter (fun x => ¬ p.mass x < q.mass x),
      (if p.mass x < q.mass x then (1:ℝ) else 0) * q.mass x -
        (if p.mass x < q.mass x then (1:ℝ) else 0) * p.mass x = 0 := by
    intro x hx
    have hx' : ¬ p.mass x < q.mass x := (Finset.mem_filter.mp hx).2
    simp [hx']
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
  simp

end Rhone.Probability.FiniteDivergence
