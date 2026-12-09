/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusCountChain

/-! # Counted ARG continuation after one marginal MRCA -/

@[expose] public section
namespace Rhone.Coalescent.IntervalCounts

open Finset MarkovChain

noncomputable def marginalContrastContinuation (θ : ℝ) (m : ℕ) : ℝ :=
  if m ≤ 1 then 1
  else if m = 2 then (1 + θ)⁻¹
  else 2 / ((1 + θ) * (2 + θ))

noncomputable def marginalContrastCost (θ : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m then θ * m / 2 else 0

private theorem marginalContrastContinuation_step {θ : ℝ} (hθ : 0 ≤ θ)
    {m : ℕ} (hm : m ≤ 3) :
    (m : ℝ) * ((m : ℝ) - 1) / 2 *
        (marginalContrastContinuation θ (m - 1) - marginalContrastContinuation θ m) =
      marginalContrastCost θ m * marginalContrastContinuation θ m := by
  have h1 : 0 < 1 + θ := by positivity
  have h2 : 0 < 2 + θ := by positivity
  interval_cases m <;>
    norm_num [marginalContrastContinuation, marginalContrastCost] <;>
    field_simp <;> ring

theorem countGen_marginalB (ρ : ℝ) (f : ℕ → ℝ) (i j k : ℕ) :
    countGen ρ (fun s => f (s.2.1 + s.2.2)) (i,j,k) =
      ((j + k : ℕ) : ℝ) * (((j + k : ℕ) : ℝ) - 1) / 2 *
        (f (j + k - 1) - f (j + k)) := by
  unfold countGen recCounts
  dsimp only
  have hr : (k : ℝ) * (ρ / 2) * (f (j + 1 + (k - 1)) - f (j + k)) = 0 := by
    by_cases hk : k = 0
    · simp [hk]
    · rw [show j + 1 + (k - 1) = j + k by omega, sub_self, mul_zero]
  have ha : (i : ℝ) * (j : ℝ) * (f (j - 1 + (k + 1)) - f (j + k)) = 0 := by
    by_cases hj : j = 0
    · simp [hj]
    · rw [show j - 1 + (k + 1) = j + k by omega, sub_self, mul_zero]
  have hb : ((j : ℝ) * ((j : ℝ) - 1) / 2 + (j : ℝ) * k) *
      (f (j - 1 + k) - f (j + k)) =
      ((j : ℝ) * ((j : ℝ) - 1) / 2 + (j : ℝ) * k) *
      (f (j + k - 1) - f (j + k)) := by
    by_cases hj : j = 0
    · simp [hj]
    · rw [show j - 1 + k = j + k - 1 by omega]
  have hk : (k : ℝ) * ((k : ℝ) - 1) / 2 * (f (j + (k - 1)) - f (j + k)) =
      (k : ℝ) * ((k : ℝ) - 1) / 2 * (f (j + k - 1) - f (j + k)) := by
    by_cases h : k = 0
    · simp [h]
    · rw [show j + (k - 1) = j + k - 1 by omega]
  rw [hr, ha, hb, hk]
  push_cast
  ring

theorem countGen_marginalB_contrastContinuation (ρ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (i j k : ℕ) (hm : j + k ≤ 3) :
    countGen ρ (fun s => marginalContrastContinuation θ (s.2.1 + s.2.2)) (i,j,k) =
      marginalContrastCost θ (j + k) * marginalContrastContinuation θ (j + k) := by
  rw [countGen_marginalB]
  exact marginalContrastContinuation_step hθ hm

private theorem no_exit_from_marginal_count_box {N : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {x y : CountBox N} (hne : x ≠ y)
    (hbad : ¬ ((boxVal y).1 + (boxVal y).2.2 ≤ (boxVal x).1 + (boxVal x).2.2 ∧
      (boxVal y).2.1 + (boxVal y).2.2 ≤ (boxVal x).2.1 + (boxVal x).2.2)) :
    (countChain ρ hρ N).Q x y = 0 := by
  classical
  change (if x = y then _ else countRate ρ x y) = _
  rw [ite_eq_right hne, countRate, countGen_eq_sum, ite_eq_right]
  · apply sum_eq_zero
    intro i _
    by_cases hz : coef ρ (boxVal x) i = 0
    · rw [hz, zero_mul]
    · have he : tgt (boxVal x) i ≠ boxVal y := fun he => hbad (he ▸ tgt_sum_le hz)
      simp [he]
  · exact fun he => hne (boxVal_injective he)

private theorem marginalContinuation_maximum {N : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (Z : Finset (CountBox N)) (d c : CountBox N → ℝ)
    (hclosed : ∀ x ∈ Z, ∀ y, y ∉ Z → (countChain ρ hρ N).Q x y = 0)
    (heq : ∀ x ∈ Z, c x * d x = ∑ y, (countChain ρ hρ N).Q x y * d y)
    (hpos : ∀ x ∈ Z, 0 < d x → 0 < c x) :
    ∀ x ∈ Z, d x ≤ 0 := by
  classical
  intro x hx
  obtain ⟨m,hm,hmax⟩ := exists_max_image Z d ⟨x,hx⟩
  by_contra h
  have hd : 0 < d m := (lt_of_not_ge h).trans_le (hmax x hx)
  have hQ : (∑ y, (countChain ρ hρ N).Q m y * (d y - d m)) ≤ 0 := by
    apply sum_nonpos
    intro y _
    by_cases hmy : m = y
    · simp [← hmy]
    · by_cases hy : y ∈ Z
      · exact mul_nonpos_of_nonneg_of_nonpos
          ((countChain ρ hρ N).off_diag_nonneg m y hmy) (sub_nonpos.mpr (hmax y hy))
      · rw [hclosed m hm y hy, zero_mul]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, (countChain ρ hρ N).row_sum, zero_mul,
    sub_zero, ← heq m hm] at hQ
  exact (not_lt_of_ge hQ) (mul_pos (hpos m hm hd) hd)

theorem countChain_laplace_marginalB_contrast {N : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {θ : ℝ} (hθ : 0 < θ) (x : CountBox N)
    (ha : (boxVal x).1 + (boxVal x).2.2 ≤ N)
    (hb : (boxVal x).2.1 + (boxVal x).2.2 ≤ N)
    (h3 : (boxVal x).2.1 + (boxVal x).2.2 ≤ 3) :
    (countChain ρ hρ N).laplace
        (fun y => marginalContrastCost θ ((boxVal y).2.1 + (boxVal y).2.2)) x =
      marginalContrastContinuation θ ((boxVal x).2.1 + (boxVal x).2.2) := by
  classical
  let A (q : Counts) := q.1 + q.2.2
  let B (q : Counts) := q.2.1 + q.2.2
  let Z := univ.filter (fun y : CountBox N => A (boxVal y) ≤ N ∧
    B (boxVal y) ≤ N ∧ B (boxVal y) ≤ 3)
  let C := countChain ρ hρ N
  let c := fun y : CountBox N => marginalContrastCost θ (B (boxVal y))
  let g := fun y : CountBox N => marginalContrastContinuation θ (B (boxVal y))
  let f := C.laplace c
  have hc : ∀ y, 0 ≤ c y := by
    intro y
    unfold c marginalContrastCost
    split_ifs <;> positivity
  have hz : ∀ k ∈ Z, ∀ l, l ∉ Z → C.Q k l = 0 := by
    intro k hk l hl
    apply no_exit_from_marginal_count_box ρ hρ (x := k) (y := l) (fun e => hl (e ▸ hk))
    simp only [Z, mem_filter, mem_univ, true_and] at hk hl
    exact fun ⟨h1,h2⟩ => hl ⟨h1.trans hk.1,h2.trans hk.2.1,h2.trans hk.2.2⟩
  have hlow (k : CountBox N) (hk : B (boxVal k) ≤ 1) : f k = 1 := by
    let Z0 := univ.filter (fun y : CountBox N => B (boxVal y) ≤ 1)
    have hZ0 : C.jumpChain.IsClosedSet Z0 := by
      apply C.isClosedSet_jumpChain
      intro a ha b hb
      apply no_exit_from_marginal_count_box ρ hρ (x := a) (y := b) (fun e => hb (e ▸ ha))
      simp only [Z0, mem_filter, mem_univ, true_and] at ha hb
      exact fun h => hb (h.2.trans ha)
    apply C.laplace_eq_one_of_isClosedSet hc hZ0
    · intro y hy
      simp only [Z0, mem_filter, mem_univ, true_and] at hy
      exact ite_eq_right (by omega)
    · simp [Z0,hk]
  have hg (k : CountBox N) (hk : k ∈ Z) :
      c k * g k = ∑ y, C.Q k y * g y := by
    simp only [Z, mem_filter, mem_univ, true_and] at hk
    change _ = ∑ y, (countChain ρ hρ N).Q k y * g y
    rw [sum_countChain_Q_mul ρ hρ hk.1 hk.2.1 (fun p => marginalContrastContinuation θ (B p))]
    exact (countGen_marginalB_contrastContinuation ρ hθ.le _ _ _ hk.2.2).symm
  have hf (k : CountBox N) (hk : k ∈ Z) (hk' : 2 ≤ B (boxVal k)) :
      c k * f k = ∑ y, C.Q k y * f y := by
    apply C.mul_laplace_eq_generator hc
    intro he
    simp only [Z, mem_filter, mem_univ, true_and] at hk
    have hzero := (countCost_eq_zero_of_rate_eq_zero ρ hρ 0 1 hk.1 hk.2.1 he).1
    simp [countCost, show 2 ≤ (boxVal k).2.1 + (boxVal k).2.2 from hk'] at hzero
  let d := fun k => f k - g k
  have hd0 (k : CountBox N) (hk : B (boxVal k) ≤ 1) : d k = 0 := by
    simp [d, hlow k hk, g, marginalContrastContinuation, hk]
  have hed (k : CountBox N) (hk : k ∈ Z) : c k * d k = ∑ y, C.Q k y * d y := by
    by_cases hn : 2 ≤ B (boxVal k)
    · simp only [d, mul_sub, sum_sub_distrib, hf k hk hn, hg k hk]
    · have hl : B (boxVal k) ≤ 1 := by omega
      rw [hd0 k hl, mul_zero]
      symm
      apply sum_eq_zero
      intro y _
      by_cases hy : B (boxVal y) ≤ 1
      · rw [hd0 y hy, mul_zero]
      · have hyk : k ≠ y := fun e => hy (e ▸ hl)
        rw [no_exit_from_marginal_count_box ρ hρ hyk (fun h => hy (h.2.trans hl)), zero_mul]
  have hcp (k : CountBox N) (hk : d k ≠ 0) : 0 < c k := by
    have hn : 2 ≤ B (boxVal k) := by
      by_contra hn
      exact hk (hd0 k (by omega))
    simp only [c, marginalContrastCost, hn, ↓reduceIte]
    have hn0 : 0 < B (boxVal k) := by omega
    positivity
  have hx : x ∈ Z := mem_filter.mpr ⟨mem_univ _,ha,hb,h3⟩
  have hle := marginalContinuation_maximum ρ hρ Z d c hz hed
    (fun k _ hh => hcp k hh.ne') x hx
  have hneg (k : CountBox N) (hk : k ∈ Z) :
      c k * (-d k) = ∑ y, C.Q k y * (-d y) := by
    simp only [mul_neg, sum_neg_distrib, hed k hk]
  have hge := marginalContinuation_maximum ρ hρ Z (fun k => -d k) c hz hneg
    (fun k _ hh => hcp k (by intro h; simp [h] at hh)) x hx
  change f x = g x
  change f x - g x ≤ 0 at hle
  change -(f x - g x) ≤ 0 at hge
  linarith

end Rhone.Coalescent.IntervalCounts
