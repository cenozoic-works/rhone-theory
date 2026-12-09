/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaRestriction
public import Rhone.Coalescent.Lambda.SchweinsbergBound
public import Rhone.Coalescent.Lambda.StarCoalescent

/-! # Decrease rates of classical Λ-coalescents -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset
open ExchangeablePartition

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_dirac_zero (b : ℕ) :
    decreaseRate (lambdaRate (Measure.dirac 0)) b = (b.choose 2 : ℝ) := by
  classical
  by_cases hb : 2 ≤ b
  · rw [decreaseRate, Finset.sum_eq_single 2]
    · norm_num [lambdaRate_dirac_zero_two]
    · intro k hk hne
      rw [lambdaRate_dirac_zero_of_three_le b (by have := (mem_Icc.mp hk).1; omega)]
      ring
    · simp [mem_Icc, hb]
  · have hb' : b < 2 := by omega
    simp [decreaseRate, Finset.Icc_eq_empty_of_lt hb', Nat.choose_eq_zero_of_lt hb']

/-- Source: berestycki2009, eq. (66), p. 76; berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem decreaseRate_dirac_one (b : ℕ) (hb : 1 ≤ b) :
    decreaseRate (lambdaRate (Measure.dirac 1)) b = (b : ℝ) - 1 := by
  classical
  rcases Nat.eq_or_lt_of_le hb with rfl | hb
  · simp [decreaseRate]
  · rw [decreaseRate, Finset.sum_eq_single b]
    · simp [lambdaRate_dirac_one]
    · intro k hk hne
      rw [lambdaRate_dirac_one_of_le (mem_Icc.mp hk).2, ite_eq_right hne]
      ring
    · simp [mem_Icc, hb]

/-- Source: berestycki2009, eq. (66), p. 76; berestycki2009, sec. 3.1.4, eq. (62), p. 72. -/
theorem decreaseRate_lebesgue (b : ℕ) :
    decreaseRate (lambdaRate (volume.restrict (Set.Icc 0 1))) b =
      (b : ℝ) * ∑ k ∈ Finset.Icc 2 b, (1 / (k : ℝ)) := by
  classical
  rw [decreaseRate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk2 := (mem_Icc.mp hk).1
  have hkb := (mem_Icc.mp hk).2
  rw [mul_assoc, choose_mul_lambdaRate_lebesgue hk2 hkb]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  field_simp

theorem decreaseRate_sum_Icc_shift (F : ℕ → ℝ) (b : ℕ) :
    ∑ k ∈ Icc 2 b, F (k + 1) = ∑ k ∈ Icc 3 (b + 1), F k := by
  apply Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1)
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    omega
  · intro k hk
    have := mem_Icc.mp hk
    omega
  · intro k hk
    rfl

/-- Source: berestycki2009, eq. (66), p. 76; pitman1999, Lemma 18, eq. (22). -/
theorem decreaseRate_succ (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    decreaseRate (lambdaRate Λ) (b + 1) = decreaseRate (lambdaRate Λ) b +
      ∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 1) k := by
  classical
  have hcons : decreaseRate (lambdaRate Λ) b =
      (∑ k ∈ Icc 2 b, ((k : ℝ) - 1) * (b.choose k : ℝ) * lambdaRate Λ (b + 1) k) +
      ∑ k ∈ Icc 2 b, ((k : ℝ) - 1) * (b.choose k : ℝ) * lambdaRate Λ (b + 1) (k + 1) := by
    rw [decreaseRate, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [lambdaRate_consistency hΛ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]
    ring
  have hshift :
      (∑ k ∈ Icc 2 b, ((k : ℝ) - 1) * (b.choose k : ℝ) * lambdaRate Λ (b + 1) (k + 1)) =
      ∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 2) * (b.choose (k - 1) : ℝ) *
        lambdaRate Λ (b + 1) k := by
    have hs := decreaseRate_sum_Icc_shift (fun k => ((k : ℝ) - 2) * (b.choose (k - 1) : ℝ) *
      lambdaRate Λ (b + 1) k) b
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hs
    have hs' : (∑ k ∈ Icc 2 b,
        ((k : ℝ) - 1) * (b.choose k : ℝ) * lambdaRate Λ (b + 1) (k + 1)) =
        ∑ k ∈ Icc 3 (b + 1), ((k : ℝ) - 2) * (b.choose (k - 1) : ℝ) *
          lambdaRate Λ (b + 1) k := by
      rw [← hs]
      apply sum_congr rfl
      intro k hk
      ring
    rw [hs']
    apply sum_subset (by intro k hk; have := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, this.2⟩)
    intro k hk hnot
    have hk2 : k = 2 := by
      have := mem_Icc.mp hk
      simp only [mem_Icc, not_and_or, not_le] at hnot
      omega
    subst k
    norm_num
  have hfirst :
      (∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 1) * (b.choose k : ℝ) *
        lambdaRate Λ (b + 1) k) =
      ∑ k ∈ Icc 2 b, ((k : ℝ) - 1) * (b.choose k : ℝ) * lambdaRate Λ (b + 1) k := by
    rw [sum_Icc_succ_top (by omega)]
    simp
  rw [hcons, hshift, decreaseRate]
  have hpascal : (∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 1) *
      ((b + 1).choose k : ℝ) * lambdaRate Λ (b + 1) k) =
      (∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 1) * (b.choose k : ℝ) *
        lambdaRate Λ (b + 1) k) +
      ∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 1) * (b.choose (k - 1) : ℝ) *
        lambdaRate Λ (b + 1) k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_succ_left b k (by have := (mem_Icc.mp hk).1; omega), Nat.cast_add]
    ring
  rw [hpascal, hfirst]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  ring

/-- Source: berestycki2009, eq. (66), p. 76; pitman1999, Lemma 18, eq. (22). -/
theorem decreaseRate_mono (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    decreaseRate (lambdaRate Λ) a ≤ decreaseRate (lambdaRate Λ) b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [decreaseRate_succ Λ hΛ b (by omega)]
    have hsum : 0 ≤ ∑ k ∈ Icc 2 (b + 1),
        (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 1) k :=
      sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _)
    linarith

/-- Source: pitman1999, Lemma 18, eq. (22). -/
theorem lambdaRate_pair_eq_sum (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    Λ.real (Set.Icc 0 1) =
      ∑ k ∈ Icc 2 (b + 1), ((b - 1).choose (k - 2) : ℝ) * lambdaRate Λ (b + 1) k := by
  classical
  have hp := lambdaRate_eq_sum_choose hΛ (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) (b - 1)
  have hb1 : 2 + (b - 1) = b + 1 := by omega
  have hb2 : b - 1 + 1 = b := by omega
  rw [hb1, hb2] at hp
  have hp0 : lambdaRate Λ 2 2 = Λ.real (Set.Icc 0 1) := by simp [lambdaRate]
  rw [← hp0, hp]
  apply sum_nbij' (fun k => k + 2) (fun k => k - 2)
  · intro k hk
    have := mem_range.mp hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_range.mpr (by omega)
  · intro k hk
    omega
  · intro k hk
    have := mem_Icc.mp hk
    omega
  · intro k hk
    simp [Nat.add_comm]

/-- Source: berestycki2009, eq. (66), p. 76; pitman1999, Lemma 18, eq. (22). -/
theorem decreaseRate_succ_bounds (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    Λ.real (Set.Icc 0 1) ≤ decreaseRate (lambdaRate Λ) (b + 1) -
        decreaseRate (lambdaRate Λ) b ∧
      decreaseRate (lambdaRate Λ) (b + 1) - decreaseRate (lambdaRate Λ) b ≤
        (b : ℝ) * Λ.real (Set.Icc 0 1) := by
  classical
  rw [decreaseRate_succ Λ hΛ b hb, add_sub_cancel_left, lambdaRate_pair_eq_sum Λ hΛ b hb,
    Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (lambdaRate_nonneg _ _)
    have hk2 := (mem_Icc.mp hk).1
    have hpascal := Nat.choose_succ_left (b - 1) (k - 1) (by omega)
    have hb1 : b - 1 + 1 = b := by omega
    have hk1 : k - 1 - 1 = k - 2 := by omega
    rw [hb1, hk1] at hpascal
    exact_mod_cast (by omega : (b - 1).choose (k - 2) ≤ b.choose (k - 1))
  · apply sum_le_sum
    intro k hk
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (lambdaRate_nonneg _ _)
    have hk2 := (mem_Icc.mp hk).1
    have heq := Nat.add_one_mul_choose_eq (b - 1) (k - 2)
    have hb1 : b - 1 + 1 = b := by omega
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hb1, hk1] at heq
    have hle : b.choose (k - 1) ≤ b * (b - 1).choose (k - 2) := by
      rw [heq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast hle

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_bounds (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    ((b : ℝ) - 1) * Λ.real (Set.Icc 0 1) ≤ decreaseRate (lambdaRate Λ) b ∧
      decreaseRate (lambdaRate Λ) b ≤ (b.choose 2 : ℝ) * Λ.real (Set.Icc 0 1) := by
  induction b, hb using Nat.le_induction with
  | base => simp [decreaseRate]
  | succ b hb ih =>
    have hs := decreaseRate_succ_bounds Λ hΛ b hb
    have hchoose : ((b + 1).choose 2 : ℝ) = (b.choose 2 : ℝ) + b := by
      rw [show 2 = 1 + 1 from rfl, Nat.choose_succ_succ']
      simp [add_comm]
    rw [hchoose]
    push_cast
    constructor <;> nlinarith

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_lambda_nonneg (Λ : Measure ℝ) (b : ℕ) :
    0 ≤ decreaseRate (lambdaRate Λ) b := by
  apply sum_nonneg
  intro k hk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (lambdaRate_nonneg _ _)

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_lambda_pos_iff (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 2 ≤ b) :
    0 < decreaseRate (lambdaRate Λ) b ↔ Λ (Set.Icc 0 1) ≠ 0 := by
  constructor
  · intro hpos hzero
    have hupper := (decreaseRate_bounds Λ hΛ b (by omega)).2
    simp [measureReal_def, hzero] at hupper
    linarith
  · intro hnonzero
    have hreal : 0 < Λ.real (Set.Icc 0 1) := ENNReal.toReal_pos hnonzero hΛ
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    exact (mul_pos (by linarith) hreal).trans_le (decreaseRate_bounds Λ hΛ b (by omega)).1

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_lambda_eq_zero_iff (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 2 ≤ b) :
    decreaseRate (lambdaRate Λ) b = 0 ↔ Λ (Set.Icc 0 1) = 0 := by
  have hpos := decreaseRate_lambda_pos_iff Λ hΛ b hb
  have hnonneg := decreaseRate_lambda_nonneg Λ b
  constructor
  · intro hz
    by_contra h
    have := hpos.mpr h
    linarith
  · intro hz
    by_contra h
    have := hpos.mp (lt_of_le_of_ne hnonneg (Ne.symm h))
    exact this hz

/--
Source: berestycki2009, eq. (66), p. 76; pitman1999, Lemma 18,
eq. (22). -/
theorem decreaseRate_second_difference (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    decreaseRate (lambdaRate Λ) (b + 2) - 2 * decreaseRate (lambdaRate Λ) (b + 1) +
      decreaseRate (lambdaRate Λ) b = lambdaRate Λ (b + 2) 2 := by
  classical
  have hshift :
      (∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 2) (k + 1)) =
      ∑ k ∈ Icc 3 (b + 2), (b.choose (k - 2) : ℝ) * lambdaRate Λ (b + 2) k := by
    have hs := decreaseRate_sum_Icc_shift (fun k => (b.choose (k - 2) : ℝ) *
      lambdaRate Λ (b + 2) k) (b + 1)
    rw [show b + 1 + 1 = b + 2 by omega] at hs
    rw [← hs]
    apply sum_congr rfl
    intro k hk
    have hk2 := (mem_Icc.mp hk).1
    congr 2
  have hfirst :
      (∑ k ∈ Icc 2 (b + 2), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 2) k) =
      ∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 2) k := by
    rw [show b + 2 = (b + 1) + 1 by omega, sum_Icc_succ_top (by omega)]
    simp
  have hhead :
      (∑ k ∈ Icc 2 (b + 2), (b.choose (k - 2) : ℝ) * lambdaRate Λ (b + 2) k) =
      lambdaRate Λ (b + 2) 2 +
      ∑ k ∈ Icc 3 (b + 2), (b.choose (k - 2) : ℝ) * lambdaRate Λ (b + 2) k := by
    have hset : Icc 2 (b + 2) = insert 2 (Icc 3 (b + 2)) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, sum_insert (by simp)]
    simp
  have hcons :
      (∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 1) k) =
      (∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 2) k) +
      ∑ k ∈ Icc 3 (b + 2), (b.choose (k - 2) : ℝ) * lambdaRate Λ (b + 2) k := by
    rw [← hshift, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have h := lambdaRate_consistency hΛ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    rw [show b + 1 + 1 = b + 2 by omega] at h
    rw [h]
    ring
  have hpascal :
      (∑ k ∈ Icc 2 (b + 2), ((b + 1).choose (k - 1) : ℝ) * lambdaRate Λ (b + 2) k) =
      (∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 2) k) +
      (lambdaRate Λ (b + 2) 2 +
        ∑ k ∈ Icc 3 (b + 2), (b.choose (k - 2) : ℝ) * lambdaRate Λ (b + 2) k) := by
    rw [← hfirst, ← hhead, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk2 := (mem_Icc.mp hk).1
    rw [Nat.choose_succ_left b (k - 1) (by omega)]
    have hk1 : k - 1 - 1 = k - 2 := by omega
    rw [hk1, Nat.cast_add]
    ring
  have h1 := decreaseRate_succ Λ hΛ b hb
  have h2 := decreaseRate_succ Λ hΛ (b + 1) (by omega)
  rw [show b + 1 + 1 = b + 2 by omega] at h2
  rw [hcons] at h1
  rw [hpascal] at h2
  linarith

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_discrete_convex (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    decreaseRate (lambdaRate Λ) (b + 1) - decreaseRate (lambdaRate Λ) b ≤
      decreaseRate (lambdaRate Λ) (b + 2) - decreaseRate (lambdaRate Λ) (b + 1) := by
  have heq := decreaseRate_second_difference Λ hΛ b hb
  have hnonneg := lambdaRate_nonneg (Λ := Λ) (b + 2) 2
  linarith

end Rhone.Coalescent
