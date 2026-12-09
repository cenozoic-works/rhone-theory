/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.Adv

/-! # AUROC minus one half is bounded by total variation -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α : Type*} [Fintype α]

noncomputable def cmpK (s : α → ℝ) (x y : α) : ℝ :=
  if s y < s x then 1 else if s x = s y then (1/2 : ℝ) else 0

noncomputable def auroc (s : α → ℝ) (q p : FiniteLaw α) : ℝ :=
  ∑ x, ∑ y, q.mass x * p.mass y * cmpK s x y

omit [Fintype α] in
theorem cmpK_add_symm (s : α → ℝ) (x y : α) : cmpK s x y + cmpK s y x = 1 := by
  unfold cmpK
  rcases lt_trichotomy (s x) (s y) with h | h | h
  · simp [not_lt.mpr h.le, h, h.ne]
  · simp [h]; norm_num
  · simp [not_lt.mpr h.le, h, h.ne]

noncomputable def aurocDetector (s : α → ℝ) (p : FiniteLaw α) : α → ℝ :=
  fun x => ∑ y, p.mass y * cmpK s x y

theorem aurocDetector_nonneg (s : α → ℝ) (p : FiniteLaw α) (x : α) :
    0 ≤ aurocDetector s p x := by
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg (p.nonneg y)
  unfold cmpK; split <;> [norm_num; split] <;> norm_num

theorem aurocDetector_le_one (s : α → ℝ) (p : FiniteLaw α) (x : α) :
    aurocDetector s p x ≤ 1 := by
  have hK1 : ∀ y, cmpK s x y ≤ 1 := by
    intro y; unfold cmpK; split <;> [norm_num; split] <;> norm_num
  calc aurocDetector s p x = ∑ y, p.mass y * cmpK s x y := rfl
    _ ≤ ∑ y, p.mass y * 1 := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hK1 y)
        (p.nonneg y))
    _ = ∑ y, p.mass y := by simp
    _ = 1 := p.total

theorem auroc_eq_adv (s : α → ℝ) (q p : FiniteLaw α) :
    auroc s q p = ∑ x, aurocDetector s p x * q.mass x := by
  unfold auroc aurocDetector
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expect_aurocDetector_p (s : α → ℝ) (p : FiniteLaw α) :
    (∑ x, aurocDetector s p x * p.mass x) = 1 / 2 := by
  unfold aurocDetector
  have hdouble : (∑ x, (∑ y, p.mass y * cmpK s x y) * p.mass x)
      = ∑ x, ∑ y, p.mass x * p.mass y * cmpK s x y := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hdouble]
  have hswap : (∑ x, ∑ y, p.mass x * p.mass y * cmpK s x y) = ∑ x, ∑ y, p.mass x * p.mass y * cmpK
      s y x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hsum2 : 2 * (∑ x, ∑ y, p.mass x * p.mass y * cmpK s x y)
      = (∑ x, ∑ y, p.mass x * p.mass y * cmpK s x y) + ∑ x, ∑ y, p.mass x * p.mass y * cmpK s y x
      := by
    rw [← hswap]; ring
  have hadd : (∑ x, ∑ y, p.mass x * p.mass y * cmpK s x y) + ∑ x, ∑ y, p.mass x * p.mass y * cmpK s
      y x
      = ∑ x, ∑ y, p.mass x * p.mass y * (cmpK s x y + cmpK s y x) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hone : (∑ x, ∑ y, p.mass x * p.mass y * (cmpK s x y + cmpK s y x)) = 1 := by
    have : ∀ x y, p.mass x * p.mass y * (cmpK s x y + cmpK s y x) = p.mass x * p.mass y := by
      intro x y; rw [cmpK_add_symm]; ring
    simp_rw [this]
    rw [← Finset.sum_mul_sum]
    rw [p.total]
    ring
  have h2 : 2 * (∑ x, ∑ y, p.mass x * p.mass y * cmpK s x y) = 1 := by
    rw [hsum2, hadd, hone]
  linarith [h2]

theorem auroc_sub_half_le_tv (s : α → ℝ) (q p : FiniteLaw α) :
    auroc s q p - 1 / 2 ≤ tv q p := by
  rw [auroc_eq_adv s q p, ← expect_aurocDetector_p s p]
  have : (∑ x, aurocDetector s p x * q.mass x) - ∑ x, aurocDetector s p x * p.mass x
      = adv (aurocDetector s p) q p := rfl
  rw [this]
  exact adv_le_tv q p (aurocDetector s p) (aurocDetector_nonneg s p) (aurocDetector_le_one s p)

end Rhone.Probability.FiniteDivergence
