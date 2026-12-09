/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathClock
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # A bounded extinction weight for the ancestral degree process -/

@[expose] public section

namespace Rhone.Diffusion

open Finset

noncomputable def wfDegreeExtinctionRatio (b a : ℝ) : ℝ := min 1 (a / (4 * b))

noncomputable def wfDegreeExtinctionIndex (b : ℝ) : ℕ := ⌈4 * b⌉₊

noncomputable def wfDegreeExtinctionIncrement (b a : ℝ) (n : ℕ) : ℝ :=
  (wfDegreeExtinctionRatio b a) ^ min n (wfDegreeExtinctionIndex b) /
    (((n : ℝ) + 1) * ((n : ℝ) + 2))

noncomputable def wfDegreeExtinctionWeight (b a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, wfDegreeExtinctionIncrement b a j

noncomputable def wfDegreeExtinctionRate (b a : ℝ) : ℝ :=
  (wfDegreeExtinctionRatio b a) ^ wfDegreeExtinctionIndex b * min (a / 2) (1 / 3) / 4

variable (b a : ℝ) (hb : 0 < b) (ha : 0 < a)

local notation "r" => wfDegreeExtinctionRatio b a
local notation "K" => wfDegreeExtinctionIndex b
local notation "δ" => wfDegreeExtinctionIncrement b a
local notation "V" => wfDegreeExtinctionWeight b a
local notation "c" => wfDegreeExtinctionRate b a

include hb ha in
theorem wfDegreeExtinctionRatio_pos : 0 < r := by
  unfold wfDegreeExtinctionRatio
  exact lt_min zero_lt_one (by positivity)

theorem wfDegreeExtinctionRatio_le_one : r ≤ 1 := min_le_left _ _

include hb ha in
theorem wfDegreeExtinctionRate_pos : 0 < c := by
  unfold wfDegreeExtinctionRate
  have h := wfDegreeExtinctionRatio_pos b a hb ha
  exact div_pos (mul_pos (pow_pos h _) (lt_min (by positivity) (by norm_num))) (by norm_num)

include hb ha in
theorem wfDegreeExtinctionIncrement_nonneg (n : ℕ) : 0 ≤ δ n := by
  unfold wfDegreeExtinctionIncrement
  exact div_nonneg (pow_nonneg (wfDegreeExtinctionRatio_pos b a hb ha).le _) (by positivity)

@[simp]
theorem wfDegreeExtinctionIncrement_zero : δ 0 = 1 / 2 := by
  norm_num [wfDegreeExtinctionIncrement]

@[simp]
theorem wfDegreeExtinctionWeight_zero : V 0 = 0 := by simp [wfDegreeExtinctionWeight]

theorem wfDegreeExtinctionWeight_succ (n : ℕ) : V (n + 1) = V n + δ n := by
  simp [wfDegreeExtinctionWeight, Finset.sum_range_succ]

include hb ha in
theorem wfDegreeExtinctionWeight_nonneg (n : ℕ) : 0 ≤ V n :=
  sum_nonneg fun j _ => wfDegreeExtinctionIncrement_nonneg b a hb ha j

include hb ha in
theorem wfDegreeExtinctionWeight_lower (n : ℕ) (hn : 0 < n) : 1 / 2 ≤ V n := by
  rw [← wfDegreeExtinctionIncrement_zero b a]
  exact single_le_sum (fun j _ => wfDegreeExtinctionIncrement_nonneg b a hb ha j) (mem_range.mpr hn)

include hb ha in
theorem wfDegreeExtinctionWeight_le_one (n : ℕ) : V n ≤ 1 := by
  have h (j : ℕ) : δ j ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
    have hEq : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) =
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by field_simp; ring
    rw [wfDegreeExtinctionIncrement, hEq]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (wfDegreeExtinctionRatio_pos b a hb ha).le
        (wfDegreeExtinctionRatio_le_one b a)) (by positivity)
  have hTel (j : ℕ) : V j ≤ 1 - 1 / ((j : ℝ) + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [wfDegreeExtinctionWeight_succ, Nat.cast_succ]
      rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
      linarith [h j]
  exact (hTel n).trans (sub_le_self _ (by positivity))

include hb ha in
theorem wfDegreeExtinctionIncrement_drift (n : ℕ) :
    b * (n + 1 : ℕ) * δ (n + 1) ≤ wfDualDeathRate a (n + 1) * δ n / 2 := by
  have hK : 4 * b ≤ (K : ℝ) := Nat.le_ceil _
  have hR := wfDegreeExtinctionRatio_pos b a hb ha
  have hN : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have hN' : 0 < ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2) := by positivity
  have hDen : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2) := by
    gcongr <;> linarith
  by_cases hn : n < K
  · have hRat : δ (n + 1) ≤ r * δ n := by
      have hNmin : min (n + 1) K = n + 1 := min_eq_left (Nat.succ_le_of_lt hn)
      simp only [wfDegreeExtinctionIncrement, hNmin, min_eq_left hn.le, Nat.cast_add,
        Nat.cast_one, pow_succ, div_mul_eq_mul_div, mul_comm r]
      exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hR.le _) hR.le) hN hDen
    have hbr : b * r ≤ a / 4 := by
      have h := mul_le_mul_of_nonneg_left (min_le_right 1 (a / (4 * b))) hb.le
      exact h.trans_eq (by field_simp)
    have hq : b * (n + 1 : ℕ) * r ≤ wfDualDeathRate a (n + 1) / 2 := by
      calc
        _ = (b * r) * (n + 1 : ℕ) := by ring
        _ ≤ (a / 4) * (n + 1 : ℕ) := mul_le_mul_of_nonneg_right hbr (by positivity)
        _ ≤ _ := by
          simp only [wfDualDeathRate, wfMomentRate, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
            (show 0 ≤ (n : ℝ) + 1 by positivity)]
    calc
      _ ≤ b * (n + 1 : ℕ) * (r * δ n) := mul_le_mul_of_nonneg_left hRat (by positivity)
      _ = (b * (n + 1 : ℕ) * r) * δ n := by ring
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div] using
          mul_le_mul_of_nonneg_right hq (wfDegreeExtinctionIncrement_nonneg b a hb ha n)
  · have hn' : K ≤ n := le_of_not_gt hn
    have hn'' : 4 * b ≤ (n : ℝ) := hK.trans (by exact_mod_cast hn')
    have hRat : δ (n + 1) ≤ δ n := by
      simp only [wfDegreeExtinctionIncrement, min_eq_right hn',
        min_eq_right (hn'.trans n.le_succ),
        Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_left (pow_nonneg hR.le _) hN hDen
    have hq : b * (n + 1 : ℕ) ≤ wfDualDeathRate a (n + 1) / 2 := by
      simp only [wfDualDeathRate, wfMomentRate, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right]
      have h := mul_le_mul_of_nonneg_right hn'' (show 0 ≤ (n : ℝ) + 1 by positivity)
      have h' := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) ha.le
      linarith
    calc
      _ ≤ b * (n + 1 : ℕ) * δ n := mul_le_mul_of_nonneg_left hRat (by positivity)
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div] using
          mul_le_mul_of_nonneg_right hq (wfDegreeExtinctionIncrement_nonneg b a hb ha n)

include hb ha in
theorem wfDegreeExtinctionIncrement_death_lower (n : ℕ) :
    c ≤ wfDualDeathRate a (n + 1) * δ n / 2 := by
  have hq : min (a / 2) (1 / 3) ≤ ((n : ℝ) + a) / ((n : ℝ) + 2) := by
    cases n with
    | zero => simp
    | succ n =>
      refine (min_le_right _ _).trans ((le_div_iff₀ (by positivity)).mpr ?_)
      have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith [ha.le]
  have hr :=
    pow_le_pow_of_le_one (wfDegreeExtinctionRatio_pos b a hb ha).le
      (wfDegreeExtinctionRatio_le_one b a) (min_le_right n K)
  have hR : 0 ≤ min (a / 2) (1 / 3 : ℝ) := le_min (by positivity) (by norm_num)
  have he : wfDualDeathRate a (n + 1) * δ n / 2 =
      r ^ min n K * (((n : ℝ) + a) / ((n : ℝ) + 2)) / 4 := by
    simp only [wfDualDeathRate, wfMomentRate, wfDegreeExtinctionIncrement, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring
  rw [he, wfDegreeExtinctionRate]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hr hq hR (pow_nonneg (wfDegreeExtinctionRatio_pos b a hb ha).le _)) (by norm_num)

end Rhone.Diffusion
