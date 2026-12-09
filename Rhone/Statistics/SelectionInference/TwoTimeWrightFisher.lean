/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.TwoTimeTests
public import Rhone.Statistics.ObservationChannel.BlackwellOrder
public import Rhone.MarkovChain.WrightFisher.Information
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Two-Time Wright-Fisher Process, General Completeness, Folded Threshold, and Inbreeding -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.SelectionInference.TwoTimeWrightFisher

open Finset
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.DependenceBudget
open Rhone.MarkovChain

private lemma binomProb_nonneg {n i : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomProb n i p := by
  unfold binomProb
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma binomProb_zero_eq {n j : ℕ} :
    binomProb n j 0 = if j = 0 then 1 else 0 := by
  unfold binomProb
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, zero_pow hj]

private lemma binomProb_one_eq {n j : ℕ} (hj : j ≤ n) :
    binomProb n j 1 = if j = n then 1 else 0 := by
  unfold binomProb
  by_cases hjn : j = n
  · subst hjn; simp
  · have hsub : n - j ≠ 0 := by omega
    simp [hjn, zero_pow hsub]

theorem twoTimeTest_eq_zero_martingale {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i = 0 :=
  twoTimeTest_eq_zero_neutral hi2 hin hn2 w x y hmart

theorem twoTimeTest_neg_of_submartingale {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hsub : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a ≤
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k)
    (htop : ∑ k ∈ univ.filter (fun k => x k = 1), w k ≤
      ∑ k ∈ univ.filter (fun k => x k = 1), w k * y k)
    (hstrict : ∃ a0 ∈ Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ univ.filter (fun k => x k = a0), w k) * a0 <
      ∑ k ∈ univ.filter (fun k => x k = a0), w k * y k) :
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i < 0 := by
  classical
  rw [twoTimeTest_twoTimeSpectrum (by omega) hin hn2]
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hfib : ∑ k, w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) =
      ∑ a ∈ univ.image x, binomProb (n1 - 1) (i - 1) a *
        ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
         ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
    rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x)
      (fun k _ => mem_image_of_mem x (mem_univ k))]
    refine sum_congr rfl fun a _ => ?_
    have hinner : ∑ k ∈ univ.filter (fun k => x k = a),
        w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) =
        binomProb (n1 - 1) (i - 1) a *
          ∑ k ∈ univ.filter (fun k => x k = a), (w k * a - w k * y k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [(mem_filter.mp hk).2]; ring
    rw [hinner, sum_sub_distrib, ← sum_mul]
  rw [hfib]
  have hle : ∀ a ∈ univ.image x,
      binomProb (n1 - 1) (i - 1) a *
        ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
         ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) ≤ 0 := by
    intro a ha
    rcases mem_image.mp ha with ⟨k, _, rfl⟩
    rcases (hx k).1.eq_or_lt with hx0 | hx0
    · rw [← hx0, binomProb_zero_of_pos (by omega), zero_mul]
    · rcases (hx k).2.eq_or_lt with hx1 | hx1
      · rw [hx1, mul_one]
        exact mul_nonpos_of_nonneg_of_nonpos (binomProb_nonneg zero_le_one le_rfl)
          (sub_nonpos.mpr htop)
      · exact mul_nonpos_of_nonneg_of_nonpos
          (binomProb_pos (by omega) hx0 hx1).le
          (sub_nonpos.mpr (hsub (x k) ⟨hx0, hx1⟩))
  rcases hstrict with ⟨a0, ha0, hlt0⟩
  have ha0_mem : a0 ∈ univ.image x := by
    by_contra hnot
    have hempty : univ.filter (fun k => x k = a0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro k _ heq
      exact hnot (mem_image.mpr ⟨k, mem_univ k, heq⟩)
    simp [hempty] at hlt0
  have hlt : binomProb (n1 - 1) (i - 1) a0 *
      ((∑ k ∈ univ.filter (fun k => x k = a0), w k) * a0 -
       ∑ k ∈ univ.filter (fun k => x k = a0), w k * y k) < 0 :=
    mul_neg_of_pos_of_neg (binomProb_pos (by omega) ha0.1 ha0.2) (sub_neg.mpr hlt0)
  have hsum : ∑ a ∈ univ.image x, binomProb (n1 - 1) (i - 1) a *
      ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
       ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) < 0 := by
    have := sum_lt_sum (f := fun a => binomProb (n1 - 1) (i - 1) a *
        ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
         ∑ k ∈ univ.filter (fun k => x k = a), w k * y k))
      (g := fun _ => (0 : ℝ)) hle ⟨a0, ha0_mem, hlt⟩
    simpa using this
  exact mul_neg_of_pos_of_neg hn1pos hsum

theorem twoTimeTest_pos_of_supermartingale {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hsup : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k ≤
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a)
    (htop : ∑ k ∈ univ.filter (fun k => x k = 1), w k * y k ≤
      ∑ k ∈ univ.filter (fun k => x k = 1), w k)
    (hstrict : ∃ a0 ∈ Set.Ioo (0 : ℝ) 1,
      ∑ k ∈ univ.filter (fun k => x k = a0), w k * y k <
      (∑ k ∈ univ.filter (fun k => x k = a0), w k) * a0) :
    0 < twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i := by
  classical
  rw [twoTimeTest_twoTimeSpectrum (by omega) hin hn2]
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hfib : ∑ k, w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) =
      ∑ a ∈ univ.image x, binomProb (n1 - 1) (i - 1) a *
        ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
         ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
    rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x)
      (fun k _ => mem_image_of_mem x (mem_univ k))]
    refine sum_congr rfl fun a _ => ?_
    have hinner : ∑ k ∈ univ.filter (fun k => x k = a),
        w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) =
        binomProb (n1 - 1) (i - 1) a *
          ∑ k ∈ univ.filter (fun k => x k = a), (w k * a - w k * y k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [(mem_filter.mp hk).2]; ring
    rw [hinner, sum_sub_distrib, ← sum_mul]
  rw [hfib]
  have hge : ∀ a ∈ univ.image x,
      (0 : ℝ) ≤ binomProb (n1 - 1) (i - 1) a *
        ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
         ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
    intro a ha
    rcases mem_image.mp ha with ⟨k, _, rfl⟩
    rcases (hx k).1.eq_or_lt with hx0 | hx0
    · rw [← hx0, binomProb_zero_of_pos (by omega), zero_mul]
    · rcases (hx k).2.eq_or_lt with hx1 | hx1
      · rw [hx1, mul_one]
        exact mul_nonneg (binomProb_nonneg zero_le_one le_rfl) (sub_nonneg.mpr htop)
      · exact mul_nonneg (binomProb_pos (by omega) hx0 hx1).le
          (sub_nonneg.mpr (hsup (x k) ⟨hx0, hx1⟩))
  rcases hstrict with ⟨a0, ha0, hgt0⟩
  have ha0_mem : a0 ∈ univ.image x := by
    by_contra hnot
    have hempty : univ.filter (fun k => x k = a0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro k _ heq
      exact hnot (mem_image.mpr ⟨k, mem_univ k, heq⟩)
    simp [hempty] at hgt0
  have hgt : 0 < binomProb (n1 - 1) (i - 1) a0 *
      ((∑ k ∈ univ.filter (fun k => x k = a0), w k) * a0 -
       ∑ k ∈ univ.filter (fun k => x k = a0), w k * y k) :=
    mul_pos (binomProb_pos (by omega) ha0.1 ha0.2) (sub_pos.mpr hgt0)
  have hsum : 0 < ∑ a ∈ univ.image x, binomProb (n1 - 1) (i - 1) a *
      ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
       ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
    have := sum_lt_sum (f := fun _ => (0 : ℝ))
      (g := fun a => binomProb (n1 - 1) (i - 1) a *
        ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
         ∑ k ∈ univ.filter (fun k => x k = a), w k * y k))
      hge ⟨a0, ha0_mem, hgt⟩
    simpa using this
  exact mul_pos hn1pos hsum

private lemma freq_mem_Icc {N : ℕ} (i : Fin (N + 1)) :
    (i : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  by_cases hN : N = 0
  · simp [hN]
  · exact (div_le_one (by positivity : (0 : ℝ) < N)).2 (by exact_mod_cast Fin.is_le i)

private lemma wfSelectedFrequency_zero_freq (s : ℝ) : wfSelectedFrequency s 0 = 0 := by
  simp [wfSelectedFrequency, wfSelectionNormalizer]

private lemma wfSelectedFrequency_one_freq (s : ℝ) : wfSelectedFrequency s 1 = 1 := by
  simp [wfSelectedFrequency, wfSelectionNormalizer]

private lemma wfSelectedFrequency_neutral (x : ℝ) : wfSelectedFrequency 0 x = x := by
  simp [wfSelectedFrequency, wfSelectionNormalizer]

private lemma wfSelectedFrequency_sub_eq (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wfSelectedFrequency s x - x =
    x * (1 - x) * (Real.exp s - 1) / wfSelectionNormalizer s x := by
  have hz : wfSelectionNormalizer s x ≠ 0 := ne_of_gt (wfSelectionNormalizer_pos s hx)
  unfold wfSelectedFrequency
  field_simp [hz]
  unfold wfSelectionNormalizer
  ring

private lemma wfSelectedFrequency_ge {s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ wfSelectedFrequency s x := by
  have hdiff := wfSelectedFrequency_sub_eq s hx
  have hz : 0 < wfSelectionNormalizer s x := wfSelectionNormalizer_pos s hx
  have hexp : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hnn : 0 ≤ wfSelectedFrequency s x - x := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (mul_nonneg hx.1 h1x) hexp) hz.le
  linarith

private lemma wfSelectedFrequency_gt {s x : ℝ} (hs : 0 < s) (hx0 : 0 < x) (hx1 : x < 1) :
    x < wfSelectedFrequency s x := by
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hdiff := wfSelectedFrequency_sub_eq s hx
  have hz : 0 < wfSelectionNormalizer s x := wfSelectionNormalizer_pos s hx
  have hexp : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hpos : 0 < wfSelectedFrequency s x - x := by
    rw [hdiff]
    exact div_pos (mul_pos (mul_pos hx0 h1x) hexp) hz
  linarith

private lemma wfSelectedFrequency_le {s x : ℝ} (hs : s ≤ 0) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wfSelectedFrequency s x ≤ x := by
  have hdiff := wfSelectedFrequency_sub_eq s hx
  have hz : 0 < wfSelectionNormalizer s x := wfSelectionNormalizer_pos s hx
  have hexp : Real.exp s - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hs)
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hnp : wfSelectedFrequency s x - x ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1 h1x) hexp) hz.le
  linarith

private lemma wfSelectedFrequency_lt {s x : ℝ} (hs : s < 0) (hx0 : 0 < x) (hx1 : x < 1) :
    wfSelectedFrequency s x < x := by
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hdiff := wfSelectedFrequency_sub_eq s hx
  have hz : 0 < wfSelectionNormalizer s x := wfSelectionNormalizer_pos s hx
  have hexp : Real.exp s - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hs)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hneg : wfSelectedFrequency s x - x < 0 := by
    rw [hdiff]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hx0 h1x) hexp) hz
  linarith

theorem sum_binomRow_freq {N : ℕ} (hN : 0 < N) (q : ℝ) :
    ∑ j : Fin (N + 1), binomRow N q j * ((j : ℝ) / (N : ℝ)) = q := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => binomRow N q j * ((j : ℝ) / (N : ℝ)))]
  have hrew : ∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / (N : ℝ)) =
      (∑ j ∈ range (N + 1), binomRow N q j * (j : ℝ)) / (N : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hrew, sum_binomRow_mul]
  field_simp [hN0]

private lemma binomRow_zero_eq {N : ℕ} (j : Fin (N + 1)) :
    binomRow N 0 j = if j = 0 then 1 else 0 := by
  unfold binomRow
  by_cases hj : j = 0
  · subst hj; simp
  · have hval : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
    simp [hj, zero_pow hval]

private lemma binomRow_one_eq {N : ℕ} (j : Fin (N + 1)) :
    binomRow N 1 j = if j = Fin.last N then 1 else 0 := by
  unfold binomRow
  by_cases hj : j = Fin.last N
  · subst hj; simp
  · have hval : (j : ℕ) < N := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
    have hsub : N - (j : ℕ) ≠ 0 := by omega
    simp [hj, zero_pow hsub]

def wfMultiStep : {K : ℕ} → (N : Fin (K + 1) → ℕ) → ℝ →
    Fin (N 0 + 1) → Fin (N (Fin.last K) + 1) → ℝ
  | 0, _, _, i, j => if i = j then 1 else 0
  | K + 1, N, s, i, j =>
      ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
        binomRow (N (0 : Fin (K + 1)).succ)
          (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
        wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j

theorem wfMultiStep_nonneg {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (i : Fin (N 0 + 1)) (j : Fin (N (Fin.last K) + 1)) :
    0 ≤ wfMultiStep N s i j := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    split_ifs <;> norm_num
  | succ K ih =>
    dsimp [wfMultiStep]
    refine sum_nonneg fun m _ => ?_
    have hq := wfSelectedFrequency_mem s (freq_mem_Icc i)
    exact mul_nonneg (binomRow_nonneg hq.1 hq.2 m) (ih (fun t => N t.succ) m j)

private lemma wfMultiStep_succ {K : ℕ} (N : Fin (K + 2) → ℕ) (s : ℝ)
    (i : Fin (N 0 + 1)) (j : Fin (N (Fin.last (K + 1)) + 1)) :
    wfMultiStep N s i j =
    ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
      binomRow (N (0 : Fin (K + 1)).succ)
        (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
      wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j := rfl

theorem wfMultiStep_row_sum {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (i : Fin (N 0 + 1)) :
    ∑ j : Fin (N (Fin.last K) + 1), wfMultiStep N s i j = 1 := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    simp
  | succ K ih =>
    simp_rw [wfMultiStep_succ]
    rw [sum_comm]
    have hinner : ∀ m : Fin (N (0 : Fin (K + 1)).succ + 1),
        ∑ j : Fin (N (Fin.last (K + 1)) + 1),
          binomRow (N (0 : Fin (K + 1)).succ)
            (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
          wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j =
        binomRow (N (0 : Fin (K + 1)).succ)
          (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m := by
      intro m
      have hih : ∑ j : Fin (N (Fin.last (K + 1)) + 1),
          wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j = 1 :=
        ih (fun t => N t.succ) m
      rw [← mul_sum, hih, mul_one]
    rw [sum_congr rfl fun m _ => hinner m, Fin.sum_univ_eq_sum_range]
    exact sum_binomRow _ _

theorem wfMultiStep_absorb_zero {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (j : Fin (N (Fin.last K) + 1)) :
    wfMultiStep N s 0 j = if j = 0 then 1 else 0 := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    by_cases h : j = 0 <;> simp [h, eq_comm]
  | succ K ih =>
    rw [wfMultiStep_succ]
    rw [sum_eq_single (0 : Fin (N (0 : Fin (K + 1)).succ + 1))]
    · have h0 : wfSelectedFrequency s (((0 : Fin (N 0 + 1)) : ℝ) / (N 0 : ℝ)) = 0 := by
        simp [wfSelectedFrequency_zero_freq]
      rw [h0, binomRow_zero_eq, ite_eq_left rfl, one_mul]
      exact ih (fun t => N t.succ) j
    · intro m _ hm
      have h0 : wfSelectedFrequency s (((0 : Fin (N 0 + 1)) : ℝ) / (N 0 : ℝ)) = 0 := by
        simp [wfSelectedFrequency_zero_freq]
      rw [h0, binomRow_zero_eq, ite_eq_right hm, zero_mul]
    · intro hmem
      exact absurd (mem_univ _) hmem

theorem wfMultiStep_absorb_last {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t) (s : ℝ)
    (j : Fin (N (Fin.last K) + 1)) :
    wfMultiStep N s (Fin.last (N 0)) j = if j = Fin.last (N (Fin.last K)) then 1 else 0 := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    by_cases h : j = Fin.last (N 0) <;> simp [h, eq_comm]
  | succ K ih =>
    rw [wfMultiStep_succ]
    have hN0 : (N 0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hN 0)
    have h1 : wfSelectedFrequency s (((Fin.last (N 0) : Fin (N 0 + 1)) : ℝ) / (N 0 : ℝ)) = 1 := by
      simp [div_self hN0, wfSelectedFrequency_one_freq]
    rw [sum_eq_single (Fin.last (N (0 : Fin (K + 1)).succ))]
    · rw [h1, binomRow_one_eq, ite_eq_left rfl, one_mul]
      exact ih (fun t => N t.succ) (fun t => hN t.succ) j
    · intro m _ hm
      rw [h1, binomRow_one_eq, ite_eq_right hm, zero_mul]
    · intro hmem
      exact absurd (mem_univ _) hmem

theorem wfMultiStep_martingale {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (i : Fin (N 0 + 1)) :
    ∑ j : Fin (N (Fin.last K) + 1),
      wfMultiStep N 0 i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) =
    (i : ℝ) / (N 0 : ℝ) := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    simp
  | succ K ih =>
    simp_rw [wfMultiStep_succ, sum_mul]
    rw [sum_comm]
    have hinner : ∀ m : Fin (N (0 : Fin (K + 1)).succ + 1),
        ∑ j : Fin (N (Fin.last (K + 1)) + 1),
          binomRow (N (0 : Fin (K + 1)).succ)
            (wfSelectedFrequency 0 ((i : ℝ) / (N 0 : ℝ))) m *
          wfMultiStep (fun t : Fin (K + 1) => N t.succ) 0 m j *
          ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) =
        binomRow (N (0 : Fin (K + 1)).succ)
          (wfSelectedFrequency 0 ((i : ℝ) / (N 0 : ℝ))) m *
        ((m : ℝ) / (N (0 : Fin (K + 1)).succ : ℝ)) := by
      intro m
      have hassoc : ∑ j : Fin (N (Fin.last (K + 1)) + 1),
          binomRow (N (0 : Fin (K + 1)).succ)
            (wfSelectedFrequency 0 ((i : ℝ) / (N 0 : ℝ))) m *
          wfMultiStep (fun t : Fin (K + 1) => N t.succ) 0 m j *
          ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) =
          binomRow (N (0 : Fin (K + 1)).succ)
            (wfSelectedFrequency 0 ((i : ℝ) / (N 0 : ℝ))) m *
          ∑ j : Fin (N (Fin.last (K + 1)) + 1),
            wfMultiStep (fun t : Fin (K + 1) => N t.succ) 0 m j *
            ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_; ring
      have hih : ∑ j : Fin (N (Fin.last (K + 1)) + 1),
          wfMultiStep (fun t : Fin (K + 1) => N t.succ) 0 m j *
          ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) =
          (m : ℝ) / (N (0 : Fin (K + 1)).succ : ℝ) :=
        ih (fun t => N t.succ) (fun t => hN t.succ) m
      rw [hassoc, hih]
    rw [sum_congr rfl fun m _ => hinner m,
        sum_binomRow_freq (hN (0 : Fin (K + 1)).succ), wfSelectedFrequency_neutral]

theorem wfMultiStep_submartingale_ge {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin (N 0 + 1)) :
    (i : ℝ) / (N 0 : ℝ) ≤
    ∑ j : Fin (N (Fin.last K) + 1),
      wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    simp
  | succ K ih =>
    dsimp [wfMultiStep]
    simp_rw [sum_mul]
    rw [sum_comm]
    have hq := wfSelectedFrequency_mem s (freq_mem_Icc i)
    calc
      (i : ℝ) / (N 0 : ℝ)
        ≤ wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ)) :=
          wfSelectedFrequency_ge hs (freq_mem_Icc i)
      _ = ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ((m : ℝ) / (N (0 : Fin (K + 1)).succ : ℝ)) :=
          (sum_binomRow_freq (hN (0 : Fin (K + 1)).succ) _).symm
      _ ≤ ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ∑ j : Fin (N (Fin.last (K + 1)) + 1),
              wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
              ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
          refine sum_le_sum fun m _ => ?_
          exact mul_le_mul_of_nonneg_left
            (ih (fun t => N t.succ) (fun t => hN t.succ) m)
            (binomRow_nonneg hq.1 hq.2 m)
      _ = ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            ∑ j : Fin (N (Fin.last (K + 1)) + 1),
              binomRow (N (0 : Fin (K + 1)).succ)
                (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
              wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
              ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_; ring

theorem wfMultiStep_submartingale_gt {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : 0 < s) (i : Fin (N 0 + 1))
    (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N 0) :
    (i : ℝ) / (N 0 : ℝ) <
    ∑ j : Fin (N (Fin.last K) + 1),
      wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) := by
  cases K with
  | zero => omega
  | succ K =>
    dsimp [wfMultiStep]
    simp_rw [sum_mul]
    rw [sum_comm]
    have hN0 : (0 : ℝ) < (N 0 : ℝ) := by exact_mod_cast hN 0
    have hx0 : 0 < (i : ℝ) / (N 0 : ℝ) := div_pos (by exact_mod_cast hi0) hN0
    have hx1 : (i : ℝ) / (N 0 : ℝ) < 1 := (div_lt_one hN0).mpr (by exact_mod_cast hiN)
    have hq := wfSelectedFrequency_mem s (freq_mem_Icc i)
    calc
      (i : ℝ) / (N 0 : ℝ)
        < wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ)) :=
          wfSelectedFrequency_gt hs hx0 hx1
      _ = ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ((m : ℝ) / (N (0 : Fin (K + 1)).succ : ℝ)) :=
          (sum_binomRow_freq (hN (0 : Fin (K + 1)).succ) _).symm
      _ ≤ ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ∑ j : Fin (N (Fin.last (K + 1)) + 1),
              wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
              ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
          refine sum_le_sum fun m _ => ?_
          exact mul_le_mul_of_nonneg_left
            (wfMultiStep_submartingale_ge (fun t => N t.succ) (fun t => hN t.succ) hs.le m)
            (binomRow_nonneg hq.1 hq.2 m)
      _ = ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            ∑ j : Fin (N (Fin.last (K + 1)) + 1),
              binomRow (N (0 : Fin (K + 1)).succ)
                (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
              wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
              ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_; ring

theorem wfMultiStep_submartingale {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : 0 < s) :
    (∀ i : Fin (N 0 + 1),
      (i : ℝ) / (N 0 : ℝ) ≤
      ∑ j : Fin (N (Fin.last K) + 1),
        wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ))) ∧
    (∀ i : Fin (N 0 + 1), 0 < (i : ℕ) → (i : ℕ) < N 0 →
      (i : ℝ) / (N 0 : ℝ) <
      ∑ j : Fin (N (Fin.last K) + 1),
        wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ))) :=
  ⟨fun i => wfMultiStep_submartingale_ge N hN hs.le i,
   fun i hi0 hiN => wfMultiStep_submartingale_gt N hN hK hs i hi0 hiN⟩

theorem wfMultiStep_supermartingale_le {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    {s : ℝ} (hs : s ≤ 0) (i : Fin (N 0 + 1)) :
    ∑ j : Fin (N (Fin.last K) + 1),
      wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) ≤
    (i : ℝ) / (N 0 : ℝ) := by
  induction K with
  | zero =>
    dsimp [wfMultiStep]
    simp
  | succ K ih =>
    dsimp [wfMultiStep]
    simp_rw [sum_mul]
    rw [sum_comm]
    have hq := wfSelectedFrequency_mem s (freq_mem_Icc i)
    calc
      ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
          ∑ j : Fin (N (Fin.last (K + 1)) + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
            ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ))
        = ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ∑ j : Fin (N (Fin.last (K + 1)) + 1),
              wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
              ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_; ring
      _ ≤ ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ((m : ℝ) / (N (0 : Fin (K + 1)).succ : ℝ)) := by
          refine sum_le_sum fun m _ => ?_
          exact mul_le_mul_of_nonneg_left
            (ih (fun t => N t.succ) (fun t => hN t.succ) m)
            (binomRow_nonneg hq.1 hq.2 m)
      _ = wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ)) :=
          sum_binomRow_freq (hN (0 : Fin (K + 1)).succ) _
      _ ≤ (i : ℝ) / (N 0 : ℝ) :=
          wfSelectedFrequency_le hs (freq_mem_Icc i)

theorem wfMultiStep_supermartingale_lt {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : s < 0) (i : Fin (N 0 + 1))
    (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N 0) :
    ∑ j : Fin (N (Fin.last K) + 1),
      wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) <
    (i : ℝ) / (N 0 : ℝ) := by
  cases K with
  | zero => omega
  | succ K =>
    dsimp [wfMultiStep]
    simp_rw [sum_mul]
    rw [sum_comm]
    have hN0 : (0 : ℝ) < (N 0 : ℝ) := by exact_mod_cast hN 0
    have hx0 : 0 < (i : ℝ) / (N 0 : ℝ) := div_pos (by exact_mod_cast hi0) hN0
    have hx1 : (i : ℝ) / (N 0 : ℝ) < 1 := (div_lt_one hN0).mpr (by exact_mod_cast hiN)
    have hq := wfSelectedFrequency_mem s (freq_mem_Icc i)
    calc
      ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
          ∑ j : Fin (N (Fin.last (K + 1)) + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
            ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ))
        = ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ∑ j : Fin (N (Fin.last (K + 1)) + 1),
              wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j *
              ((j : ℝ) / (N (Fin.last (K + 1)) : ℝ)) := by
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_; ring
      _ ≤ ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
            binomRow (N (0 : Fin (K + 1)).succ)
              (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
            ((m : ℝ) / (N (0 : Fin (K + 1)).succ : ℝ)) := by
          refine sum_le_sum fun m _ => ?_
          exact mul_le_mul_of_nonneg_left
            (wfMultiStep_supermartingale_le (fun t => N t.succ) (fun t => hN t.succ) hs.le m)
            (binomRow_nonneg hq.1 hq.2 m)
      _ = wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ)) :=
          sum_binomRow_freq (hN (0 : Fin (K + 1)).succ) _
      _ < (i : ℝ) / (N 0 : ℝ) :=
          wfSelectedFrequency_lt hs hx0 hx1

theorem wfMultiStep_supermartingale {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : s < 0) :
    (∀ i : Fin (N 0 + 1),
      ∑ j : Fin (N (Fin.last K) + 1),
        wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) ≤
      (i : ℝ) / (N 0 : ℝ)) ∧
    (∀ i : Fin (N 0 + 1), 0 < (i : ℕ) → (i : ℕ) < N 0 →
      ∑ j : Fin (N (Fin.last K) + 1),
        wfMultiStep N s i j * ((j : ℝ) / (N (Fin.last K) : ℝ)) <
      (i : ℝ) / (N 0 : ℝ)) :=
  ⟨fun i => wfMultiStep_supermartingale_le N hN hs.le i,
   fun i hi0 hiN => wfMultiStep_supermartingale_lt N hN hK hs i hi0 hiN⟩

def wfJointWeight {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1)) : ℝ :=
  μ0.mass p.1 * wfMultiStep N s p.1 p.2

def wfFreq0 {K : ℕ} (N : Fin (K + 1) → ℕ)
    (p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1)) : ℝ :=
  (p.1 : ℝ) / (N 0 : ℝ)

def wfFreqK {K : ℕ} (N : Fin (K + 1) → ℕ)
    (p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1)) : ℝ :=
  (p.2 : ℝ) / (N (Fin.last K) : ℝ)

def wfTwoTimeSpectrum {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (n1 n2 : ℕ) (i j : ℕ) : ℝ :=
  twoTimeSpectrum n1 n2 (wfJointWeight N s μ0) (wfFreq0 N) (wfFreqK N) i j

def wfTwoTimeSampleLaw {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (n1 n2 : ℕ) : Law (Fin (n1 + 1) × Fin (n2 + 1)) where
  mass := fun ab => wfTwoTimeSpectrum N s μ0 n1 n2 ab.1 ab.2
  nonneg := fun ab => by
    unfold wfTwoTimeSpectrum twoTimeSpectrum wfJointWeight wfFreq0 wfFreqK
    refine sum_nonneg fun p _ => ?_
    have h1 := freq_mem_Icc p.1
    have h2 := freq_mem_Icc p.2
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (μ0.nonneg p.1) (wfMultiStep_nonneg N s p.1 p.2))
        (binomProb_nonneg h1.1 h1.2))
      (binomProb_nonneg h2.1 h2.2)
  total := by
    unfold wfTwoTimeSpectrum twoTimeSpectrum
    rw [Fintype.sum_prod_type]
    have hsum2 : ∀ i : Fin (n1 + 1),
        ∑ j : Fin (n2 + 1), ∑ p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1),
          wfJointWeight N s μ0 p * binomProb n1 i (wfFreq0 N p) * binomProb n2 j (wfFreqK N p) =
        ∑ p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1),
          wfJointWeight N s μ0 p * binomProb n1 i (wfFreq0 N p) := by
      intro i
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_sum, sum_binomProb, mul_one]
    simp_rw [hsum2]
    rw [sum_comm]
    have hsum1 : ∀ p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1),
        ∑ i : Fin (n1 + 1), wfJointWeight N s μ0 p * binomProb n1 i (wfFreq0 N p) =
        wfJointWeight N s μ0 p := by
      intro p
      rw [← mul_sum, sum_binomProb, mul_one]
    simp_rw [hsum1]
    unfold wfJointWeight
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a0 : Fin (N 0 + 1),
        ∑ aK : Fin (N (Fin.last K) + 1), μ0.mass a0 * wfMultiStep N s a0 aK = μ0.mass a0 := by
      intro a0
      rw [← mul_sum, wfMultiStep_row_sum, mul_one]
    simp_rw [hrow]
    exact μ0.total

def wfSingleTimeSampleLaw (N0 : ℕ) (μ0 : Law (Fin (N0 + 1))) (n1 : ℕ) :
    Law (Fin (n1 + 1)) where
  mass := fun i => ∑ a0 : Fin (N0 + 1), μ0.mass a0 * binomProb n1 i ((a0 : ℝ) / (N0 : ℝ))
  nonneg := fun i => by
    refine sum_nonneg fun a0 _ => ?_
    have h := freq_mem_Icc a0
    exact mul_nonneg (μ0.nonneg a0) (binomProb_nonneg h.1 h.2)
  total := by
    rw [sum_comm]
    have h : ∀ a0 : Fin (N0 + 1),
        ∑ i : Fin (n1 + 1), μ0.mass a0 * binomProb n1 i ((a0 : ℝ) / (N0 : ℝ)) = μ0.mass a0 := by
      intro a0
      rw [← mul_sum, sum_binomProb, mul_one]
    simp_rw [h]
    exact μ0.total

theorem wfTwoTimeSampleLaw_fst_marginal {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (n1 n2 : ℕ) :
    detPushforward (wfTwoTimeSampleLaw N s μ0 n1 n2) Prod.fst =
    wfSingleTimeSampleLaw (N 0) μ0 n1 := by
  apply law_ext
  intro i
  change (∑ ab : Fin (n1 + 1) × Fin (n2 + 1),
      wfTwoTimeSpectrum N s μ0 n1 n2 ab.1 ab.2 * (if i = ab.1 then 1 else 0)) =
    ∑ a0 : Fin (N 0 + 1), μ0.mass a0 * binomProb n1 i ((a0 : ℝ) / (N 0 : ℝ))
  rw [Fintype.sum_prod_type]
  have hcollapse : ∑ a : Fin (n1 + 1), ∑ b : Fin (n2 + 1),
      wfTwoTimeSpectrum N s μ0 n1 n2 a b * (if i = a then 1 else 0) =
      ∑ b : Fin (n2 + 1), wfTwoTimeSpectrum N s μ0 n1 n2 i b := by
    have hrew : ∀ a : Fin (n1 + 1),
        (∑ b : Fin (n2 + 1), wfTwoTimeSpectrum N s μ0 n1 n2 a b * (if i = a then 1 else 0)) =
        if a = i then ∑ b : Fin (n2 + 1), wfTwoTimeSpectrum N s μ0 n1 n2 a b else 0 := by
      intro a
      by_cases h : a = i
      · subst h; simp
      · have hne : i ≠ a := Ne.symm h
        simp [h, hne]
    simp_rw [hrew]
    simp
  rw [hcollapse]
  unfold wfTwoTimeSpectrum twoTimeSpectrum
  rw [sum_comm]
  have hsum2 : ∀ p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1),
      ∑ b : Fin (n2 + 1),
        wfJointWeight N s μ0 p * binomProb n1 i (wfFreq0 N p) * binomProb n2 b (wfFreqK N p) =
      wfJointWeight N s μ0 p * binomProb n1 i (wfFreq0 N p) := by
    intro p
    rw [← mul_sum, sum_binomProb, mul_one]
  simp_rw [hsum2]
  unfold wfJointWeight wfFreq0
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a0 _ => ?_
  have hrow : ∑ aK : Fin (N (Fin.last K) + 1),
      μ0.mass a0 * wfMultiStep N s a0 aK * binomProb n1 i ((a0 : ℝ) / (N 0 : ℝ)) =
      (μ0.mass a0 * binomProb n1 i ((a0 : ℝ) / (N 0 : ℝ))) *
      ∑ aK : Fin (N (Fin.last K) + 1), wfMultiStep N s a0 aK := by
    rw [mul_sum]
    refine sum_congr rfl fun aK _ => ?_; ring
  rw [hrow, wfMultiStep_row_sum, mul_one]

private lemma wf_fiber_sums {K : ℕ} (N : Fin (K + 1) → ℕ) (hN0 : 0 < N 0) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (k : Fin (N 0 + 1)) :
    (∑ p ∈ univ.filter (fun p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) =>
        wfFreq0 N p = (k : ℝ) / (N 0 : ℝ)), wfJointWeight N s μ0 p) = μ0.mass k ∧
    (∑ p ∈ univ.filter (fun p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) =>
        wfFreq0 N p = (k : ℝ) / (N 0 : ℝ)), wfJointWeight N s μ0 p * wfFreqK N p) =
      μ0.mass k * ∑ j : Fin (N (Fin.last K) + 1),
        wfMultiStep N s k j * ((j : ℝ) / (N (Fin.last K) : ℝ)) := by
  have hN0_ne : (N 0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN0
  have hiff : ∀ p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1),
      wfFreq0 N p = (k : ℝ) / (N 0 : ℝ) ↔ p.1 = k := by
    intro p
    unfold wfFreq0
    constructor
    · intro h
      have hcast : (p.1 : ℝ) = (k : ℝ) := (div_left_inj' hN0_ne).mp h
      exact Fin.ext (by exact_mod_cast hcast)
    · intro h; rw [h]
  let emb : Fin (N (Fin.last K) + 1) ↪ Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) :=
    ⟨fun j => (k, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hfilt : univ.filter (fun p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) =>
      wfFreq0 N p = (k : ℝ) / (N 0 : ℝ)) = univ.map emb := by
    ext p
    simp only [mem_filter, mem_univ, true_and, hiff, mem_map]
    constructor
    · intro hp
      exact ⟨p.2, Prod.ext hp.symm rfl⟩
    · rintro ⟨j, rfl⟩; rfl
  constructor
  · rw [hfilt, sum_map]
    change ∑ j : Fin (N (Fin.last K) + 1), μ0.mass k * wfMultiStep N s k j = μ0.mass k
    rw [← mul_sum, wfMultiStep_row_sum, mul_one]
  · rw [hfilt, sum_map]
    change ∑ j : Fin (N (Fin.last K) + 1),
        μ0.mass k * wfMultiStep N s k j * ((j : ℝ) / (N (Fin.last K) : ℝ)) = _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_; ring

theorem wf_twoTimeTest_zero_neutral {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (μ0 : Law (Fin (N 0 + 1))) {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    twoTimeTest n1 n2 (wfTwoTimeSpectrum N 0 μ0 n1 n2) i = 0 := by
  unfold wfTwoTimeSpectrum
  refine twoTimeTest_eq_zero_martingale hi2 hin hn2 _ _ _ ?_
  intro a
  by_cases hex : ∃ k : Fin (N 0 + 1), (k : ℝ) / (N 0 : ℝ) = a
  · rcases hex with ⟨k, rfl⟩
    have hf := wf_fiber_sums N (hN 0) 0 μ0 k
    rw [hf.1, hf.2, wfMultiStep_martingale N hN k]
  · have hempty : univ.filter (fun p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) =>
        wfFreq0 N p = a) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p _ hp
      exact hex ⟨p.1, hp⟩
    simp [hempty]

theorem wf_twoTimeTest_neg_selected {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : 0 < s) (μ0 : Law (Fin (N 0 + 1)))
    (hsupp : ∃ k0 : Fin (N 0 + 1), 0 < μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N 0)
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    twoTimeTest n1 n2 (wfTwoTimeSpectrum N s μ0 n1 n2) i < 0 := by
  unfold wfTwoTimeSpectrum
  refine twoTimeTest_neg_of_submartingale hi2 hin hn2 _ _ _
    (fun p => freq_mem_Icc p.1) ?_ ?_ ?_
  · intro a _
    by_cases hex : ∃ k : Fin (N 0 + 1), (k : ℝ) / (N 0 : ℝ) = a
    · rcases hex with ⟨k, rfl⟩
      have hf := wf_fiber_sums N (hN 0) s μ0 k
      rw [hf.1, hf.2]
      exact mul_le_mul_of_nonneg_left
        (wfMultiStep_submartingale_ge N hN hs.le k) (μ0.nonneg k)
    · have hempty : univ.filter (fun p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) =>
          wfFreq0 N p = a) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p _ hp
        exact hex ⟨p.1, hp⟩
      simp [hempty]
  · have hN0 : (N 0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hN 0)
    have h1 : ((Fin.last (N 0) : Fin (N 0 + 1)) : ℝ) / (N 0 : ℝ) = 1 := by
      simp [div_self hN0]
    have hf := wf_fiber_sums N (hN 0) s μ0 (Fin.last (N 0))
    rw [h1] at hf
    rw [hf.1, hf.2]
    have hge := wfMultiStep_submartingale_ge N hN hs.le (Fin.last (N 0))
    rw [h1] at hge
    calc
      μ0.mass (Fin.last (N 0)) = μ0.mass (Fin.last (N 0)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hge (μ0.nonneg _)
  · rcases hsupp with ⟨k0, hmass, hk0_pos, hk0_lt⟩
    have hN0 : (0 : ℝ) < (N 0 : ℝ) := by exact_mod_cast hN 0
    refine ⟨(k0 : ℝ) / (N 0 : ℝ),
      ⟨div_pos (by exact_mod_cast hk0_pos) hN0,
       (div_lt_one hN0).mpr (by exact_mod_cast hk0_lt)⟩, ?_⟩
    have hf := wf_fiber_sums N (hN 0) s μ0 k0
    rw [hf.1, hf.2]
    exact mul_lt_mul_of_pos_left
      (wfMultiStep_submartingale_gt N hN hK hs k0 hk0_pos hk0_lt) hmass

theorem wf_twoTimeTest_pos_neg_selected {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : s < 0) (μ0 : Law (Fin (N 0 + 1)))
    (hsupp : ∃ k0 : Fin (N 0 + 1), 0 < μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N 0)
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    0 < twoTimeTest n1 n2 (wfTwoTimeSpectrum N s μ0 n1 n2) i := by
  unfold wfTwoTimeSpectrum
  refine twoTimeTest_pos_of_supermartingale hi2 hin hn2 _ _ _
    (fun p => freq_mem_Icc p.1) ?_ ?_ ?_
  · intro a _
    by_cases hex : ∃ k : Fin (N 0 + 1), (k : ℝ) / (N 0 : ℝ) = a
    · rcases hex with ⟨k, rfl⟩
      have hf := wf_fiber_sums N (hN 0) s μ0 k
      rw [hf.1, hf.2]
      exact mul_le_mul_of_nonneg_left
        (wfMultiStep_supermartingale_le N hN hs.le k) (μ0.nonneg k)
    · have hempty : univ.filter (fun p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1) =>
          wfFreq0 N p = a) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p _ hp
        exact hex ⟨p.1, hp⟩
      simp [hempty]
  · have hN0 : (N 0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hN 0)
    have h1 : ((Fin.last (N 0) : Fin (N 0 + 1)) : ℝ) / (N 0 : ℝ) = 1 := by
      simp [div_self hN0]
    have hf := wf_fiber_sums N (hN 0) s μ0 (Fin.last (N 0))
    rw [h1] at hf
    rw [hf.1, hf.2]
    have hle := wfMultiStep_supermartingale_le N hN hs.le (Fin.last (N 0))
    rw [h1] at hle
    calc
      μ0.mass (Fin.last (N 0)) * _ ≤ μ0.mass (Fin.last (N 0)) * 1 :=
        mul_le_mul_of_nonneg_left hle (μ0.nonneg _)
      _ = μ0.mass (Fin.last (N 0)) := mul_one _
  · rcases hsupp with ⟨k0, hmass, hk0_pos, hk0_lt⟩
    have hN0 : (0 : ℝ) < (N 0 : ℝ) := by exact_mod_cast hN 0
    refine ⟨(k0 : ℝ) / (N 0 : ℝ),
      ⟨div_pos (by exact_mod_cast hk0_pos) hN0,
       (div_lt_one hN0).mpr (by exact_mod_cast hk0_lt)⟩, ?_⟩
    have hf := wf_fiber_sums N (hN 0) s μ0 k0
    rw [hf.1, hf.2]
    exact mul_lt_mul_of_pos_left
      (wfMultiStep_supermartingale_lt N hN hK hs k0 hk0_pos hk0_lt) hmass

def neutralMartSpec (n1 n2 : ℕ) (x r yNew cNew : ℝ) (i j : ℕ) : ℝ :=
  twoTimeSpectrum n1 n2
    (fun b : Bool => if b then x / r else 1 - x / r)
    (fun _ => x)
    (fun b : Bool => if b then r else 0) i j +
  if i = 0 then cNew * binomProb n2 j yNew else 0

private def binomPoly (n j : ℕ) : Polynomial ℝ :=
  Polynomial.C (Nat.choose n j : ℝ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)

private lemma eval_binomPoly (n j : ℕ) (r : ℝ) :
    (binomPoly n j).eval r = binomProb n j r := by
  unfold binomPoly binomProb
  simp

private lemma polynomial_eq_zero_of_Ioo {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ r ∈ Set.Ioo a b, P.eval r = 0) : P = 0 := by
  by_contra hne
  have hinf : Set.Infinite {r : ℝ | P.IsRoot r} :=
    (Set.Ioo_infinite hab).mono fun r hr => h r hr
  have hfin : {r : ℝ | P.IsRoot r}.Finite := by
    have hsub : {r : ℝ | P.IsRoot r} ⊆ (P.roots.toFinset : Set ℝ) := by
      intro r hr
      simpa [Polynomial.mem_roots hne] using hr
    exact (P.roots.toFinset.finite_toSet).subset hsub
  exact hinf hfin

theorem twoTime_linear_tests_complete_all_n2 {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (a : Fin (n1 + 1) → Fin (n2 + 1) → ℝ)
    (ha00 : a 0 0 = 0) (hann : a (Fin.last n1) (Fin.last n2) = 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc x 1, ∀ yNew ∈ Set.Ioo (0 : ℝ) 1,
      ∀ cNew : ℝ, 0 < cNew →
      ∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1),
        a i j * neutralMartSpec n1 n2 x r yNew cNew i j = 0) ↔
    ∃ c : ℕ → ℝ, ∀ S : ℕ → ℕ → ℝ,
      (∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1), a i j * S i j) =
      ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k := by
  constructor
  · intro hvan
    have ha0 : ∀ j : Fin (n2 + 1), a 0 j = 0 := by
      refine bernstein_linear_independent (fun j => a 0 j) fun yNew hyNew => ?_
      have h1 := hvan (1 / 2) (by norm_num) 1 (by norm_num) yNew hyNew 1 (by norm_num)
      have h2 := hvan (1 / 2) (by norm_num) 1 (by norm_num) yNew hyNew 2 (by norm_num)
      have hdiff :
          (∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1),
            a i j * neutralMartSpec n1 n2 (1 / 2) 1 yNew 2 i j) -
          (∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1),
            a i j * neutralMartSpec n1 n2 (1 / 2) 1 yNew 1 i j) =
          ∑ j : Fin (n2 + 1), a 0 j * binomProb n2 j yNew := by
        rw [← sum_sub_distrib]
        have hrow : ∀ i : Fin (n1 + 1),
            (∑ j : Fin (n2 + 1), a i j * neutralMartSpec n1 n2 (1 / 2) 1 yNew 2 i j) -
            (∑ j : Fin (n2 + 1), a i j * neutralMartSpec n1 n2 (1 / 2) 1 yNew 1 i j) =
            if i = 0 then ∑ j : Fin (n2 + 1), a 0 j * binomProb n2 j yNew else 0 := by
          intro i
          rw [← sum_sub_distrib]
          by_cases hi : i = 0
          · subst hi
            simp only [↓reduceIte, neutralMartSpec, Fin.val_zero]
            refine sum_congr rfl fun j _ => ?_; ring
          · have hival : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
            simp only [hi, ↓reduceIte, neutralMartSpec, hival]
            refine sum_eq_zero fun j _ => ?_; ring
        simp_rw [hrow]
        simp
      linarith
    let g : Fin (n1 + 1) → ℝ → ℝ := fun i r =>
      ∑ j : Fin (n2 + 1), a i j * binomProb n2 j r
    have hg0 : ∀ i : Fin (n1 + 1), g i 0 = a i 0 := by
      intro i
      dsimp [g]
      have hterm : ∀ j : Fin (n2 + 1), a i j * binomProb n2 j 0 = if j = 0 then a i 0 else 0 := by
        intro j
        rw [binomProb_zero_eq]
        by_cases hj : j = 0
        · subst hj; simp
        · have hval : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
          simp [hj, hval]
      simp_rw [hterm]
      simp
    have hg1 : ∀ i : Fin (n1 + 1), g i 1 = a i (Fin.last n2) := by
      intro i
      dsimp [g]
      have hterm : ∀ j : Fin (n2 + 1),
          a i j * binomProb n2 j 1 = if j = Fin.last n2 then a i (Fin.last n2) else 0 := by
        intro j
        rw [binomProb_one_eq (Fin.is_le j)]
        by_cases hj : j = Fin.last n2
        · subst hj; simp
        · have hval : (j : ℕ) ≠ n2 := fun h => hj (Fin.ext h)
          simp [hj, hval]
      simp_rw [hterm]
      simp
    have hpoly_all : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℝ,
        ∑ i : Fin (n1 + 1),
          binomProb n1 i x * ((r - x) * a i 0 + x * g i r) = 0 := by
      intro x hx
      let Q : Polynomial ℝ :=
        ∑ i : Fin (n1 + 1), Polynomial.C (binomProb n1 i x) *
          ((Polynomial.X - Polynomial.C x) * Polynomial.C (a i 0) +
           Polynomial.C x * ∑ j : Fin (n2 + 1), Polynomial.C (a i j) * binomPoly n2 j)
      have hQ_eval : ∀ r : ℝ, Q.eval r =
          ∑ i : Fin (n1 + 1), binomProb n1 i x * ((r - x) * a i 0 + x * g i r) := by
        intro r
        dsimp [Q, g]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, eval_binomPoly]
      have hQ_zero : Q = 0 := by
        refine polynomial_eq_zero_of_Ioo hx.2 fun r hr => ?_
        rw [hQ_eval r]
        have hr_mem : r ∈ Set.Ioc x 1 := ⟨hr.1, hr.2.le⟩
        have hr_pos : 0 < r := lt_trans hx.1 hr.1
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have h0 := hvan x hx r hr_mem (1 / 2) (by norm_num) 1 (by norm_num)
        have hrew : ∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1),
            a i j * neutralMartSpec n1 n2 x r (1 / 2) 1 i j =
            ∑ i : Fin (n1 + 1),
              binomProb n1 i x * ((1 - x / r) * a i 0 + (x / r) * g i r) := by
          refine sum_congr rfl fun i _ => ?_
          have hnew : ∑ j : Fin (n2 + 1),
              a i j * neutralMartSpec n1 n2 x r (1 / 2) 1 i j =
              ∑ j : Fin (n2 + 1),
                a i j * twoTimeSpectrum n1 n2
                  (fun b : Bool => if b then x / r else 1 - x / r)
                  (fun _ => x)
                  (fun b : Bool => if b then r else 0) i j := by
            refine sum_congr rfl fun j _ => ?_
            unfold neutralMartSpec
            by_cases hi : i = 0
            · subst hi; simp [ha0 j]
            · have hval : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
              simp [hval]
          rw [hnew]
          have hbool : ∀ j : Fin (n2 + 1),
              a i j * twoTimeSpectrum n1 n2
                (fun b : Bool => if b then x / r else 1 - x / r)
                (fun _ => x)
                (fun b : Bool => if b then r else 0) i j =
              binomProb n1 i x * (1 - x / r) * (a i j * binomProb n2 j 0) +
              binomProb n1 i x * (x / r) * (a i j * binomProb n2 j r) := by
            intro j
            unfold twoTimeSpectrum
            rw [Fintype.sum_bool]
            simp only [↓reduceIte, Bool.false_eq_true]
            ring
          simp_rw [hbool]
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          change binomProb n1 i x * (1 - x / r) * g i 0 +
            binomProb n1 i x * (x / r) * g i r = _
          rw [hg0 i]; ring
        rw [hrew] at h0
        have hmul : ∑ i : Fin (n1 + 1),
            binomProb n1 i x * ((r - x) * a i 0 + x * g i r) =
            r * ∑ i : Fin (n1 + 1),
              binomProb n1 i x * ((1 - x / r) * a i 0 + (x / r) * g i r) := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          field_simp [hr_ne]
        rw [hmul, h0, mul_zero]
      intro r
      rw [← hQ_eval r, hQ_zero, Polynomial.eval_zero]
    have hlinear : ∀ i : Fin (n1 + 1), ∀ j : Fin (n2 + 1),
        a i j = (1 - (j : ℝ) / (n2 : ℝ)) * a i 0 +
          ((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2) := by
      have hg_lin : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin (n1 + 1),
          g i r - (1 - r) * a i 0 - r * a i (Fin.last n2) = 0 := by
        intro r _
        refine bernstein_linear_independent
          (fun i => g i r - (1 - r) * a i 0 - r * a i (Fin.last n2)) fun x hx => ?_
        have hQr := hpoly_all x hx r
        have hQ1 := hpoly_all x hx 1
        simp_rw [hg1] at hQ1
        have hcomb : x * ∑ i : Fin (n1 + 1),
            (g i r - (1 - r) * a i 0 - r * a i (Fin.last n2)) * binomProb n1 i x =
            (∑ i : Fin (n1 + 1), binomProb n1 i x * ((r - x) * a i 0 + x * g i r)) -
            r * (∑ i : Fin (n1 + 1),
              binomProb n1 i x * ((1 - x) * a i 0 + x * a i (Fin.last n2))) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_; ring
        rw [hQr, hQ1, mul_zero, sub_zero] at hcomb
        exact (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt hx.1)
      intro i
      have hcoeff0 : ∀ j : Fin (n2 + 1),
          a i j - (1 - (j : ℝ) / (n2 : ℝ)) * a i 0 -
            ((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2) = 0 := by
        refine bernstein_linear_independent
          (fun j => a i j - (1 - (j : ℝ) / (n2 : ℝ)) * a i 0 -
            ((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2)) fun r hr => ?_
        have hgi := hg_lin r hr i
        have hexp : ∑ j : Fin (n2 + 1),
            (a i j - (1 - (j : ℝ) / (n2 : ℝ)) * a i 0 -
              ((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2)) * binomProb n2 j r =
            g i r - (1 - r) * a i 0 - r * a i (Fin.last n2) := by
          have h1 : ∑ j : Fin (n2 + 1),
              ((1 - (j : ℝ) / (n2 : ℝ)) * a i 0) * binomProb n2 j r =
              (1 - r) * a i 0 := by
            have : ∑ j : Fin (n2 + 1),
                ((1 - (j : ℝ) / (n2 : ℝ)) * a i 0) * binomProb n2 j r =
                a i 0 * ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * binomProb n2 j r := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_; ring
            rw [this, sum_binomProb_comp_moment hn2]; ring
          have h2 : ∑ j : Fin (n2 + 1),
              (((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2)) * binomProb n2 j r =
              r * a i (Fin.last n2) := by
            have : ∑ j : Fin (n2 + 1),
                (((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2)) * binomProb n2 j r =
                a i (Fin.last n2) *
                  ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * binomProb n2 j r := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_; ring
            rw [this, sum_binomProb_first_moment hn2]; ring
          have hsplit : ∑ j : Fin (n2 + 1),
              (a i j - (1 - (j : ℝ) / (n2 : ℝ)) * a i 0 -
                ((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2)) * binomProb n2 j r =
              (∑ j : Fin (n2 + 1), a i j * binomProb n2 j r) -
              (∑ j : Fin (n2 + 1), ((1 - (j : ℝ) / (n2 : ℝ)) * a i 0) * binomProb n2 j r) -
              (∑ j : Fin (n2 + 1),
                (((j : ℝ) / (n2 : ℝ)) * a i (Fin.last n2)) * binomProb n2 j r) := by
            rw [← sum_sub_distrib, ← sum_sub_distrib]
            refine sum_congr rfl fun j _ => ?_; ring
          rw [hsplit, h1, h2]
        rw [hexp, hgi]
      intro j
      linarith [hcoeff0 j]
    let a1 : Fin (n1 + 1) → Fin 2 → ℝ := fun i b =>
      if b = 0 then a i 0 else a i (Fin.last n2)
    have ha1_00 : a1 0 0 = 0 := by simp [a1, ha00]
    have ha1_nn : a1 (Fin.last n1) 1 = 0 := by simp [a1, hann]
    have ha1_van : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ cNew : ℝ, 0 < cNew →
        ∑ i : Fin (n1 + 1), ∑ b : Fin 2, a1 i b * neutralSpec1 n1 x cNew i b = 0 := by
      intro x hx cNew _
      have hQ1 := hpoly_all x hx 1
      simp_rw [hg1] at hQ1
      have hrew : ∑ i : Fin (n1 + 1), ∑ b : Fin 2, a1 i b * neutralSpec1 n1 x cNew i b =
          ∑ i : Fin (n1 + 1),
            binomProb n1 i x * ((1 - x) * a i 0 + x * a i (Fin.last n2)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
        dsimp [a1, neutralSpec1]
        have hb0 : binomProb 1 0 x = 1 - x := by unfold binomProb; simp
        have hb1 : binomProb 1 1 x = x := by unfold binomProb; simp
        by_cases hi : i = 0
        · subst hi
          simp [ha0 0, ha0 (Fin.last n2)]
        · have hval : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp only [hval, false_and, ↓reduceIte, add_zero, hb0, hb1]
          ring
      rw [hrew, hQ1]
    rcases (twoTime_linear_tests_complete hn1 a1 ha1_00 ha1_nn).mp ha1_van with ⟨c, hc⟩
    refine ⟨c, fun S => ?_⟩
    let S1 : ℕ → ℕ → ℝ := fun i b =>
      if b = 0 then ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S i j
      else ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S i j
    have hL : ∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1), a i j * S i j =
        ∑ i : Fin (n1 + 1), ∑ b : Fin 2, a1 i b * S1 i b := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      have ha10 : a1 i 0 = a i 0 := rfl
      have ha11 : a1 i 1 = a i (Fin.last n2) := rfl
      have hS10 : S1 i ((0 : Fin 2) : ℕ) =
          ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S i j := rfl
      have hS11 : S1 i ((1 : Fin 2) : ℕ) =
          ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S i j := rfl
      rw [ha10, ha11, hS10, hS11, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hlinear i j]; ring
    have hR : ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 1 S1 k =
        ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k := by
      refine sum_congr rfl fun k _ => ?_
      congr 1
      rw [twoTimeTest_n2_one]
      rfl
    rw [hL, hc S1, hR]
  · rintro ⟨c, hc⟩ x hx r hr yNew _ cNew _
    rw [hc (neutralMartSpec n1 n2 x r yNew cNew)]
    refine sum_eq_zero fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hkn : k ≤ n1 := (mem_Icc.mp hk).2
    have hdrop : twoTimeTest n1 n2 (neutralMartSpec n1 n2 x r yNew cNew) k =
        twoTimeTest n1 n2 (twoTimeSpectrum n1 n2
          (fun b : Bool => if b then x / r else 1 - x / r)
          (fun _ => x)
          (fun b : Bool => if b then r else 0)) k := by
      unfold twoTimeTest neutralMartSpec
      have h1 : k ≠ 0 := by omega
      have h2 : k - 1 ≠ 0 := by omega
      simp [h1, h2]
    rw [hdrop, twoTimeTest_twoTimeSpectrum (by omega) hkn hn2]
    have hr_ne : r ≠ 0 := ne_of_gt (lt_trans hx.1 hr.1)
    have hsum0 : ∑ b : Bool, (if b then x / r else 1 - x / r) *
        binomProb (n1 - 1) (k - 1) x * (x - if b then r else 0) = 0 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      field_simp [hr_ne]
      ring
    rw [hsum0, mul_zero, mul_zero]

theorem twoTime_n1_one_no_linear_test_all_n2 {n2 : ℕ} (hn2 : 1 ≤ n2)
    (a : Fin 2 → Fin (n2 + 1) → ℝ)
    (ha00 : a 0 0 = 0) (ha1n : a 1 (Fin.last n2) = 0)
    (hvan : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc x 1, ∀ yNew ∈ Set.Ioo (0 : ℝ) 1,
      ∀ cNew : ℝ, 0 < cNew →
      ∑ i : Fin 2, ∑ j : Fin (n2 + 1),
        a i j * neutralMartSpec 1 n2 x r yNew cNew i j = 0) :
    ∀ (i : Fin 2) (j : Fin (n2 + 1)), a i j = 0 := by
  have hcomp := (twoTime_linear_tests_complete_all_n2 (n1 := 1) le_rfl hn2 a ha00 ha1n).mp hvan
  rcases hcomp with ⟨c, hc⟩
  have hzero : ∀ S : ℕ → ℕ → ℝ, ∑ i : Fin 2, ∑ j : Fin (n2 + 1), a i j * S i j = 0 := by
    intro S
    rw [hc S]
    have hempty : Icc 2 1 = ∅ := by decide
    rw [hempty, sum_empty]
  intro i j
  have hS := hzero (fun u v => if u = (i : ℕ) ∧ v = (j : ℕ) then 1 else 0)
  have hpick : ∑ i' : Fin 2, ∑ j' : Fin (n2 + 1),
      a i' j' * (if (i' : ℕ) = (i : ℕ) ∧ (j' : ℕ) = (j : ℕ) then 1 else 0) = a i j := by
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : (j' : ℕ) ≠ (j : ℕ) := fun h => hj' (Fin.ext h)
        simp [hne]
      · intro hj; exact absurd (mem_univ j) hj
    · intro i' _ hi'
      have hne : (i' : ℕ) ≠ (i : ℕ) := fun h => hi' (Fin.ext h)
      simp [hne]
    · intro hi; exact absurd (mem_univ i) hi
  linarith

theorem twoTimeTest_flipSpectrum {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2)
    (S : ℕ → ℕ → ℝ) :
    twoTimeTest n1 n2 (flipSpectrum n1 n2 S) i = -twoTimeTest n1 n2 S (n1 + 1 - i) :=
  twoTimeTest_flip (by omega) hin hn2 S

private lemma twoTimeTest_indicator_zero (n1 n2 m i : ℕ) :
    twoTimeTest n1 n2 (fun u v => if u = m ∧ v = 0 then 1 else 0) i =
    if i = m then (i : ℝ) else 0 := by
  unfold twoTimeTest
  have h1 : ∑ j : Fin (n2 + 1),
      (1 - (j : ℝ) / (n2 : ℝ)) * (if i = m ∧ (j : ℕ) = 0 then (1 : ℝ) else 0) =
      if i = m then 1 else 0 := by
    rw [sum_eq_single (0 : Fin (n2 + 1))]
    · by_cases h : i = m <;> simp [h]
    · intro j _ hj
      have hval : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hval]
    · intro h0; exact absurd (mem_univ 0) h0
  have h2 : ∑ j : Fin (n2 + 1),
      ((j : ℝ) / (n2 : ℝ)) * (if i - 1 = m ∧ (j : ℕ) = 0 then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · simp [hj]
    · simp [hj]
  rw [h1, h2, mul_zero, sub_zero]
  by_cases h : i = m <;> simp [h]

theorem folded_twoTime_no_test_le_three {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn1_le : n1 ≤ 3)
    (hn2 : 1 ≤ n2) (c : ℕ → ℝ)
    (hflip : ∀ S : ℕ → ℕ → ℝ,
      (∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 (flipSpectrum n1 n2 S) k) =
      ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k) :
    ∀ S : ℕ → ℕ → ℝ, ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k = 0 := by
  interval_cases n1
  · intro S
    have hempty : Icc 2 1 = ∅ := by decide
    rw [hempty, sum_empty]
  · have hIcc : Icc 2 2 = {2} := by decide
    have hc2 : c 2 = 0 := by
      have hf := hflip (fun u v => if u = 2 ∧ v = 0 then 1 else 0)
      rw [hIcc, sum_singleton, sum_singleton] at hf
      rw [twoTimeTest_flipSpectrum le_rfl le_rfl hn2] at hf
      rw [twoTimeTest_indicator_zero, twoTimeTest_indicator_zero] at hf
      norm_num at hf
      linarith
    intro S
    rw [hIcc, sum_singleton, hc2, zero_mul]
  · have hIcc : Icc 2 3 = {2, 3} := by decide
    have h23 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
    have hc3 : c 3 = 0 := by
      have hf := hflip (fun u v => if u = 3 ∧ v = 0 then 1 else 0)
      rw [hIcc, sum_insert h23, sum_singleton, sum_insert h23, sum_singleton] at hf
      rw [twoTimeTest_flipSpectrum (by omega) (by omega) hn2,
          twoTimeTest_flipSpectrum (by omega) (by omega) hn2] at hf
      simp only [twoTimeTest_indicator_zero] at hf
      norm_num at hf
      linarith
    have hc2 : c 2 = 0 := by
      have hf := hflip (fun u v => if u = 2 ∧ v = 0 then 1 else 0)
      rw [hIcc, sum_insert h23, sum_singleton, sum_insert h23, sum_singleton] at hf
      rw [twoTimeTest_flipSpectrum (by omega) (by omega) hn2,
          twoTimeTest_flipSpectrum (by omega) (by omega) hn2] at hf
      simp only [twoTimeTest_indicator_zero, hc3] at hf
      norm_num at hf
      linarith
    intro S
    rw [hIcc, sum_insert h23, sum_singleton, hc2, hc3]
    ring

def foldedTest4 (n2 : ℕ) (S : ℕ → ℕ → ℝ) : ℝ :=
  twoTimeTest 4 n2 S 2 - twoTimeTest 4 n2 S 3

theorem foldedTest4_flip {n2 : ℕ} (hn2 : 1 ≤ n2) (S : ℕ → ℕ → ℝ) :
    foldedTest4 n2 (flipSpectrum 4 n2 S) = foldedTest4 n2 S := by
  unfold foldedTest4
  rw [twoTimeTest_flipSpectrum (by omega) (by omega) hn2,
      twoTimeTest_flipSpectrum (by omega) (by omega) hn2]
  norm_num
  ring

theorem foldedTest4_eq_zero_martingale {ι : Type*} [Fintype ι] {n2 : ℕ} (hn2 : 1 ≤ n2)
    (w x y : ι → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    foldedTest4 n2 (twoTimeSpectrum 4 n2 w x y) = 0 := by
  unfold foldedTest4
  rw [twoTimeTest_eq_zero_martingale (by omega) (by omega) hn2 w x y hmart,
      twoTimeTest_eq_zero_martingale (by omega) (by omega) hn2 w x y hmart, sub_self]

theorem foldedTest4_twoTimeSpectrum {ι : Type*} [Fintype ι] {n2 : ℕ} (hn2 : 1 ≤ n2)
    (w x y : ι → ℝ) :
    foldedTest4 n2 (twoTimeSpectrum 4 n2 w x y) =
    12 * ∑ k, w k * x k * (1 - x k) * (1 - 2 * x k) * (x k - y k) := by
  unfold foldedTest4
  rw [twoTimeTest_twoTimeSpectrum (by omega) (by omega) hn2,
      twoTimeTest_twoTimeSpectrum (by omega) (by omega) hn2]
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hb1 : binomProb 3 1 (x k) = 3 * x k * (1 - x k) ^ 2 := by
    unfold binomProb; norm_num
  have hb2 : binomProb 3 2 (x k) = 3 * x k ^ 2 * (1 - x k) := by
    unfold binomProb; norm_num
  norm_num [hb1, hb2]
  ring

theorem foldedTest4_nonzero (n2 : ℕ) :
    ∃ S : ℕ → ℕ → ℝ, foldedTest4 n2 S ≠ 0 := by
  refine ⟨fun u v => if u = 2 ∧ v = 0 then 1 else 0, ?_⟩
  unfold foldedTest4
  rw [twoTimeTest_indicator_zero, twoTimeTest_indicator_zero]
  norm_num

theorem folded_twoTime_explicit_test_n1_four {n2 : ℕ} (hn2 : 1 ≤ n2) :
    (∀ S : ℕ → ℕ → ℝ, foldedTest4 n2 (flipSpectrum 4 n2 S) = foldedTest4 n2 S) ∧
    (∃ S : ℕ → ℕ → ℝ, foldedTest4 n2 S ≠ 0) ∧
    (∀ (ι : Type) [Fintype ι] (w x y : ι → ℝ),
      foldedTest4 n2 (twoTimeSpectrum 4 n2 w x y) =
      12 * ∑ k, w k * x k * (1 - x k) * (1 - 2 * x k) * (x k - y k)) ∧
    (∀ (ι : Type) [Fintype ι] (w x y : ι → ℝ),
      (∀ a : ℝ, ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
        (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) →
      foldedTest4 n2 (twoTimeSpectrum 4 n2 w x y) = 0) :=
  ⟨fun S => foldedTest4_flip hn2 S,
   foldedTest4_nonzero n2,
   fun _ _ w x y => foldedTest4_twoTimeSpectrum hn2 w x y,
   fun _ _ w x y hmart => foldedTest4_eq_zero_martingale hn2 w x y hmart⟩

def inbredDiploidProb (F : ℝ) (i : ℕ) (p : ℝ) : ℝ :=
  (1 - F) * binomProb 2 i p +
  F * (if i = 0 then 1 - p else if i = 2 then p else 0)

def inbredTwoTimeSpectrum {ι : Type*} [Fintype ι] (n2 : ℕ) (F : ℝ)
    (w x y : ι → ℝ) (i j : ℕ) : ℝ :=
  ∑ k, w k * inbredDiploidProb F i (x k) * binomProb n2 j (y k)

theorem twoTimeTest2_inbred_shift {ι : Type*} [Fintype ι] {n2 : ℕ} (hn2 : 1 ≤ n2)
    (F : ℝ) (w x y : ι → ℝ) :
    twoTimeTest 2 n2 (inbredTwoTimeSpectrum n2 F w x y) 2 =
    (1 - F) * twoTimeTest 2 n2 (twoTimeSpectrum 2 n2 w x y) 2 +
    2 * F * ∑ k, w k * x k * (1 - y k) := by
  have hsum2 : ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
      inbredTwoTimeSpectrum n2 F w x y 2 j =
      (1 - F) * (∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
        twoTimeSpectrum 2 n2 w x y 2 j) +
      F * ∑ k, w k * x k * (1 - y k) := by
    unfold inbredTwoTimeSpectrum twoTimeSpectrum inbredDiploidProb
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have hsplit : ∀ j : Fin (n2 + 1),
        (1 - (j : ℝ) / (n2 : ℝ)) *
          (∑ k, w k * ((1 - F) * binomProb 2 2 (x k) + F * x k) * binomProb n2 j (y k)) =
        (1 - F) * ((1 - (j : ℝ) / (n2 : ℝ)) *
          ∑ k, w k * binomProb 2 2 (x k) * binomProb n2 j (y k)) +
        F * ((1 - (j : ℝ) / (n2 : ℝ)) * ∑ k, w k * x k * binomProb n2 j (y k)) := by
      intro j
      rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; ring
    simp_rw [hsplit]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    congr 2
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hk : ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * (w k * x k * binomProb n2 j (y k)) =
        w k * x k * ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * binomProb n2 j (y k) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [hk, sum_binomProb_comp_moment hn2]
  have hsum1 : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
      inbredTwoTimeSpectrum n2 F w x y 1 j =
      (1 - F) * (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
        twoTimeSpectrum 2 n2 w x y 1 j) := by
    unfold inbredTwoTimeSpectrum twoTimeSpectrum inbredDiploidProb
    simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, add_zero]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_; ring
  unfold twoTimeTest
  have hsub : 2 - 1 = 1 := by omega
  rw [hsub, hsum2, hsum1]
  ring

theorem twoTimeTest2_inbred_shift_neutral {ι : Type*} [Fintype ι] {n2 : ℕ} (hn2 : 1 ≤ n2)
    (F : ℝ) (w x y : ι → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    twoTimeTest 2 n2 (inbredTwoTimeSpectrum n2 F w x y) 2 =
    2 * F * ∑ k, w k * x k * (1 - x k) := by
  classical
  rw [twoTimeTest2_inbred_shift hn2 F w x y,
      twoTimeTest_eq_zero_martingale le_rfl le_rfl hn2 w x y hmart, mul_zero, zero_add]
  congr 1
  have hdiff : (∑ k, w k * x k * (1 - y k)) - (∑ k, w k * x k * (1 - x k)) = 0 := by
    rw [← sum_sub_distrib]
    have hrew : ∑ k, (w k * x k * (1 - y k) - w k * x k * (1 - x k)) =
        ∑ a ∈ univ.image x, a *
          ((∑ k ∈ univ.filter (fun k => x k = a), w k) * a -
           ∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
      rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x)
        (fun k _ => mem_image_of_mem x (mem_univ k))]
      refine sum_congr rfl fun a _ => ?_
      have hinner : ∑ k ∈ univ.filter (fun k => x k = a),
          (w k * x k * (1 - y k) - w k * x k * (1 - x k)) =
          a * ∑ k ∈ univ.filter (fun k => x k = a), (w k * a - w k * y k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [(mem_filter.mp hk).2]; ring
      rw [hinner, sum_sub_distrib, ← sum_mul]
    rw [hrew]
    refine sum_eq_zero fun a _ => ?_
    rw [hmart a, sub_self, mul_zero]
  linarith

end Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
