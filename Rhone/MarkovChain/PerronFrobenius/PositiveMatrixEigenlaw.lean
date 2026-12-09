/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FinChain
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real

/-! # The normalized positive left eigenlaw of a finite positive matrix -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Matrix Set

variable {X : Type*} [Fintype X] [Nonempty X]

def IsPositiveMatrixEigenlaw (K : Matrix X X ℝ) (r : ℝ) (p : X → ℝ) : Prop :=
  0 < r ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ ∀ j, ∑ i, p i * K i j = r * p j

omit [Nonempty X] in
private theorem weightedRowSum_eq (K : Matrix X X ℝ) (p : X → ℝ) :
    (∑ j, ∑ i, p i * K i j) = ∑ i, p i * ∑ j, K i j := by
  simp_rw [mul_sum]
  exact sum_comm

omit [Nonempty X] in
private theorem rowPositive (K : Matrix X X ℝ) (hK : ∀ i j, 0 < K i j)
    (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : 0 < ∑ i, p i) (j : X) :
    0 < ∑ i, p i * K i j := by
  obtain ⟨i, hi, hpi⟩ := (sum_pos_iff_of_nonneg fun i _ => hp i).1 hn
  exact sum_pos' (fun i _ => mul_nonneg (hp i) (hK i j).le)
    ⟨i, hi, mul_pos hpi (hK i j)⟩

theorem isPositiveMatrixEigenlaw_of_nonneg {K : Matrix X X ℝ} (hK : ∀ i j, 0 < K i j)
    {r : ℝ} {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (heig : ∀ j, ∑ i, p i * K i j = r * p j) : IsPositiveMatrixEigenlaw K r p := by
  have hprod (j : X) : 0 < r * p j :=
    heig j ▸ rowPositive K hK p hp (by rw [hpsum]; norm_num) j
  have hr : 0 < r := by
    obtain ⟨j⟩ := ‹Nonempty X›
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) (hp j))) (hprod j)
  refine ⟨hr, fun j => ?_, hpsum, heig⟩
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hn))) (hprod j)

theorem exists_isPositiveMatrixEigenlaw (K : Matrix X X ℝ) (hK : ∀ i j, 0 < K i j)
    (B : ℝ) (hB : ∀ i, ∑ j, K i j ≤ B) :
    ∃ r p, IsPositiveMatrixEigenlaw K r p := by
  classical
  let x₀ : X := Classical.choice inferInstance
  have hB₀ : 0 ≤ B :=
    (sum_nonneg fun j _ => (hK x₀ j).le).trans (hB x₀)
  let box : Set (ℝ × (X → ℝ)) := Icc 0 B ×ˢ Set.pi Set.univ (fun _ => Icc 0 1)
  let cons : Set (ℝ × (X → ℝ)) := {w | ∑ i, w.2 i = 1} ∩
    ⋂ j : X, {w | w.1 * w.2 j ≤ ∑ i, w.2 i * K i j}
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcons : IsClosed cons := by
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  let E := box ∩ cons
  let p₀ (i : X) : ℝ := if i = x₀ then 1 else 0
  have hne : E.Nonempty := by
    refine ⟨(0, p₀), ⟨⟨le_rfl, hB₀⟩, ?_⟩, ?_, ?_⟩
    · intro i _
      dsimp [p₀]
      split_ifs <;> norm_num
    · simp [p₀]
    · apply Set.mem_iInter.2
      intro j
      change (0 : ℝ) * p₀ j ≤ ∑ i, p₀ i * K i j
      rw [zero_mul]
      exact sum_nonneg fun i _ => mul_nonneg (by dsimp [p₀]; split_ifs <;> norm_num) (hK i j).le
  obtain ⟨w, hw, hmax⟩ := (hbox.inter_right hcons).exists_isMaxOn hne
    (continuous_fst : Continuous (fun p : ℝ × (X → ℝ) => p.1)).continuousOn
  let r := w.1
  let p := w.2
  have hr₀ : 0 ≤ r := hw.1.1.1
  have hp₀ (i : X) : 0 ≤ p i := (hw.1.2 i (mem_univ _)).1
  have hpsum : ∑ i, p i = 1 := hw.2.1
  have hle (j : X) : r * p j ≤ ∑ i, p i * K i j := Set.mem_iInter.1 hw.2.2 j
  let q (j : X) := ∑ i, p i * K i j
  have hq (j : X) : 0 < q j := rowPositive K hK p hp₀ (by rw [hpsum]; norm_num) j
  have heq (j : X) : q j = r * p j := by
    by_contra hn
    have hstrict : ∀ k : X, r * q k < ∑ i, q i * K i k := by
      intro k
      have hs : (∑ i, q i * K i k) - r * q k = ∑ i, (q i - r * p i) * K i k := by
        rw [show q k = ∑ i, p i * K i k from rfl, mul_sum]
        simp only [sub_mul, sum_sub_distrib, mul_assoc]
      have hh : 0 < ∑ i, (q i - r * p i) * K i k :=
        sum_pos' (fun i _ => mul_nonneg (sub_nonneg.mpr (hle i)) (hK i k).le)
          ⟨j, Finset.mem_univ _,
            mul_pos (sub_pos.mpr (lt_of_le_of_ne (hle j) (Ne.symm hn))) (hK j k)⟩
      linarith
    let ratio (k : X) := (∑ i, q i * K i k) / q k
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ ratio ⟨x₀, Finset.mem_univ _⟩
    let t := ratio k
    have hrt : r < t := (lt_div_iff₀ (hq k)).2 (hstrict k)
    have hqle (i : X) : t * q i ≤ ∑ j, q j * K j i :=
      (le_div_iff₀ (hq i)).1 (hk i (Finset.mem_univ _))
    let m := ∑ i, q i
    have hm : 0 < m := sum_pos' (fun i _ => (hq i).le) ⟨x₀, Finset.mem_univ _, hq x₀⟩
    let z (i : X) := q i / m
    have hz₀ (i : X) : 0 ≤ z i := div_nonneg (hq i).le hm.le
    have hzsum : ∑ i, z i = 1 := by
      simp only [z, ← sum_div]
      exact div_self hm.ne'
    have hzle (i : X) : t * z i ≤ ∑ j, z j * K j i := by
      change t * (q i / m) ≤ ∑ j, (q j / m) * K j i
      rw [← mul_div_assoc]
      have he : (∑ j, (q j / m) * K j i) = (∑ j, q j * K j i) / m := by
        rw [sum_div]
        exact sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
      rw [he]
      exact div_le_div_of_nonneg_right (hqle i) hm.le
    have htB : t ≤ B := calc
      t = ∑ i, t * z i := by rw [← mul_sum, hzsum, mul_one]
      _ ≤ ∑ i, ∑ j, z j * K j i := sum_le_sum fun i _ => hzle i
      _ = ∑ j, z j * ∑ i, K j i := weightedRowSum_eq K z
      _ ≤ ∑ j, z j * B := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (hz₀ j)
      _ = B := by rw [← sum_mul, hzsum, one_mul]
    have hmem : (t, z) ∈ E := by
      refine ⟨⟨⟨hr₀.trans hrt.le, htB⟩, ?_⟩, hzsum, Set.mem_iInter.2 hzle⟩
      intro i _
      refine ⟨hz₀ i, ?_⟩
      exact (single_le_sum (fun j _ => hz₀ j) (Finset.mem_univ i)).trans_eq hzsum
    exact (not_le_of_gt hrt) (hmax hmem)
  have hr : 0 < r := by
    by_contra hn
    have hz : r = 0 := le_antisymm (not_lt.mp hn) hr₀
    have hh := hq x₀
    rw [heq, hz, zero_mul] at hh
    exact (lt_irrefl _ hh)
  refine ⟨r, p, hr, fun i => ?_, hpsum, heq⟩
  by_contra hn
  have hh : 0 < r * p i := heq i ▸ hq i
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hn))) hh

private theorem rate_le_of_min_ratio {K : Matrix X X ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {r s : ℝ} {p q : X → ℝ}
    (hp : IsPositiveMatrixEigenlaw K r p) (hq : IsPositiveMatrixEigenlaw K s q) :
    s ≤ r := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => p i / q i)
    ⟨x₀, Finset.mem_univ _⟩
  let m := p j / q j
  have hqj : 0 < q j := hq.2.1 j
  have hj' : m * q j = p j := div_mul_cancel₀ _ hqj.ne'
  have hle (i : X) : m * q i ≤ p i :=
    (le_div_iff₀ (hq.2.1 i)).1 (hj i (Finset.mem_univ i))
  have hh : s * p j ≤ r * p j := calc
    _ = m * (s * q j) := by rw [← hj']; ring
    _ = ∑ i, (m * q i) * K i j := by
      rw [← hq.2.2.2 j, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, p i * K i j := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hle i) (hK i j)
    _ = _ := hp.2.2.2 j
  exact le_of_mul_le_mul_right hh (hp.2.1 j)

theorem isPositiveMatrixEigenlaw_unique {K : Matrix X X ℝ} (hK : ∀ i j, 0 < K i j)
    {r s : ℝ} {p q : X → ℝ} (hp : IsPositiveMatrixEigenlaw K r p)
    (hq : IsPositiveMatrixEigenlaw K s q) : r = s ∧ p = q := by
  classical
  have hnon i j := (hK i j).le
  have hrate := le_antisymm (rate_le_of_min_ratio hnon hq hp) (rate_le_of_min_ratio hnon hp hq)
  refine ⟨hrate, ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => p i / q i)
    ⟨x₀, Finset.mem_univ _⟩
  let m := p j / q j
  have hj' : m * q j = p j := div_mul_cancel₀ _ (hq.2.1 j).ne'
  have hle (i : X) : m * q i ≤ p i :=
    (le_div_iff₀ (hq.2.1 i)).1 (hj i (Finset.mem_univ i))
  have hzero : ∑ i, (p i - m * q i) * K i j = 0 := by
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hp.2.2.2 j, hq.2.2.2 j, hrate]
    rw [← hj']
    ring
  have hprop (i : X) : p i = m * q i := by
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hle i)) (hK i j).le).1 hzero i (Finset.mem_univ _)
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right (hK i j).ne')
  have hm : m = 1 := by
    have h := hp.2.2.1
    simp_rw [hprop] at h
    rwa [← mul_sum, hq.2.2.1, mul_one] at h
  funext i
  rw [hprop, hm, one_mul]

def normalizedPositiveMatrixStep (K : Matrix X X ℝ) (p : X → ℝ) (j : X) : ℝ :=
  (∑ i, p i * K i j) / (∑ k, ∑ i, p i * K i k)

theorem normalizedPositiveMatrixStep_eq_iff {K : Matrix X X ℝ}
    (hK : ∀ i j, 0 < K i j) (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    normalizedPositiveMatrixStep K p = p ↔ ∃ r, IsPositiveMatrixEigenlaw K r p := by
  constructor
  · intro h
    let m := ∑ k, ∑ i, p i * K i k
    obtain ⟨j⟩ := ‹Nonempty X›
    have hpos (k : X) : 0 < ∑ i, p i * K i k :=
      rowPositive K hK p hp (by rw [hsum]; norm_num) k
    have hm : 0 < m := sum_pos' (fun k _ => (hpos k).le) ⟨j, Finset.mem_univ _, hpos j⟩
    refine ⟨m, isPositiveMatrixEigenlaw_of_nonneg hK hp hsum fun k => ?_⟩
    have hk := (div_eq_iff hm.ne').1 (congrFun h k)
    simpa only [mul_comm (p k) m] using hk
  · rintro ⟨r, h⟩
    funext j
    unfold normalizedPositiveMatrixStep
    simp_rw [h.2.2.2]
    rw [← mul_sum, hsum, mul_one, mul_div_cancel_left₀ _ h.1.ne']

end Rhone.MarkovChain
