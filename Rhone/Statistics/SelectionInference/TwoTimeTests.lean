/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Two-Time Selection Tests, Four-Lineage Tree Shapes, and Pair Laws -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.SelectionInference.TwoTimeTests

open Finset

def binomProb (n i : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)

def twoTimeSpectrum {ι : Type*} [Fintype ι] (n1 n2 : ℕ)
    (w x y : ι → ℝ) (i j : ℕ) : ℝ :=
  ∑ k, w k * binomProb n1 i (x k) * binomProb n2 j (y k)

def twoTimeTest (n1 n2 : ℕ) (S : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * (∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S i j) -
  ((n1 + 1 - i : ℕ) : ℝ) * (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S (i - 1) j)

lemma binomProb_pos {n i : ℕ} {p : ℝ} (hi : i ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binomProb n i p := by
  unfold binomProb
  have hc : (0 : ℝ) < (Nat.choose n i : ℝ) := by
    exact_mod_cast Nat.choose_pos hi
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

lemma binomProb_zero_of_pos {n i : ℕ} (hi : 0 < i) : binomProb n i 0 = 0 := by
  unfold binomProb
  rw [zero_pow (Nat.ne_of_gt hi)]
  ring

lemma sum_binomProb (n : ℕ) (p : ℝ) :
    ∑ j : Fin (n + 1), binomProb n j p = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => binomProb n j p)]
  unfold binomProb
  calc
    ∑ j ∈ range (n + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      = ∑ j ∈ range (n + 1), p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) := by
          refine sum_congr rfl fun j _ => ?_
          ring
    _ = 1 := h.symm

lemma sum_binomProb_first_moment {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), ((j : ℝ) / (n : ℝ)) * binomProb n j p = p := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) / (n : ℝ)) * binomProb n j p)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hterm : ∀ k ∈ range (m + 1),
      (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * binomProb (m + 1) (k + 1) p =
      p * binomProb m k p := by
    intro k _
    unfold binomProb
    have hchoose : ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
        (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
    rw [hsub, pow_succ]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
    linear_combination p ^ k * p * (1 - p) ^ (m - k) * hchoose.symm
  rw [sum_congr rfl hterm, ← mul_sum, ← Fin.sum_univ_eq_sum_range, sum_binomProb, mul_one]

lemma sum_binomProb_comp_moment {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), (1 - (j : ℝ) / (n : ℝ)) * binomProb n j p = 1 - p := by
  have hsplit : ∀ j : Fin (n + 1),
      (1 - (j : ℝ) / (n : ℝ)) * binomProb n j p =
      binomProb n j p - ((j : ℝ) / (n : ℝ)) * binomProb n j p := by
    intro j; ring
  simp_rw [hsplit]
  rw [sum_sub_distrib, sum_binomProb, sum_binomProb_first_moment hn]

lemma binomProb_step_identity {n1 i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n1) (x y : ℝ) :
    (i : ℝ) * binomProb n1 i x * (1 - y) -
    ((n1 + 1 - i : ℕ) : ℝ) * binomProb n1 (i - 1) x * y =
    (n1 : ℝ) * binomProb (n1 - 1) (i - 1) x * (x - y) := by
  unfold binomProb
  have h1 : (n1 : ℝ) * (Nat.choose (n1 - 1) (i - 1) : ℝ) =
      (Nat.choose n1 i : ℝ) * (i : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n1 - 1) (i - 1)
    rw [Nat.sub_add_cancel (le_trans hi1 hin), Nat.sub_add_cancel hi1] at h
    exact_mod_cast h
  have h2 : (Nat.choose n1 i : ℝ) * (i : ℝ) =
      (Nat.choose n1 (i - 1) : ℝ) * ((n1 + 1 - i : ℕ) : ℝ) := by
    have h := Nat.choose_succ_right_eq n1 (i - 1)
    rw [Nat.sub_add_cancel hi1] at h
    have hsub : n1 - (i - 1) = n1 + 1 - i := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hp1 : x ^ i = x ^ (i - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
  have hp2 : (1 - x) ^ (n1 - (i - 1)) = (1 - x) ^ (n1 - i) * (1 - x) := by
    have hsub : n1 - (i - 1) = (n1 - i) + 1 := by omega
    rw [hsub, pow_succ]
  have hp3 : (n1 - 1) - (i - 1) = n1 - i := by omega
  rw [hp1, hp2, hp3]
  have h1' : (i : ℝ) * (Nat.choose n1 i : ℝ) =
      (n1 : ℝ) * (Nat.choose (n1 - 1) (i - 1) : ℝ) := by linarith
  have h2' : ((n1 + 1 - i : ℕ) : ℝ) * (Nat.choose n1 (i - 1) : ℝ) =
      (n1 : ℝ) * (Nat.choose (n1 - 1) (i - 1) : ℝ) := by linarith
  calc
    (i : ℝ) * ((Nat.choose n1 i : ℝ) * (x ^ (i - 1) * x) * (1 - x) ^ (n1 - i)) * (1 - y) -
      ((n1 + 1 - i : ℕ) : ℝ) *
        ((Nat.choose n1 (i - 1) : ℝ) * x ^ (i - 1) * ((1 - x) ^ (n1 - i) * (1 - x))) * y
      = ((i : ℝ) * (Nat.choose n1 i : ℝ)) *
          (x ^ (i - 1) * (1 - x) ^ (n1 - i) * x * (1 - y)) -
        (((n1 + 1 - i : ℕ) : ℝ) * (Nat.choose n1 (i - 1) : ℝ)) *
          (x ^ (i - 1) * (1 - x) ^ (n1 - i) * (1 - x) * y) := by ring
    _ = (n1 : ℝ) * (Nat.choose (n1 - 1) (i - 1) : ℝ) *
          (x ^ (i - 1) * (1 - x) ^ (n1 - i) * x * (1 - y)) -
        (n1 : ℝ) * (Nat.choose (n1 - 1) (i - 1) : ℝ) *
          (x ^ (i - 1) * (1 - x) ^ (n1 - i) * (1 - x) * y) := by rw [h1', h2']
    _ = (n1 : ℝ) * ((Nat.choose (n1 - 1) (i - 1) : ℝ) * x ^ (i - 1) * (1 - x) ^ (n1 - i)) *
          (x - y) := by ring

theorem twoTimeTest_twoTimeSpectrum {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ) :
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i =
    (n1 : ℝ) * ∑ k, w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) := by
  unfold twoTimeTest twoTimeSpectrum
  have hsum1 : ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
      (∑ k, w k * binomProb n1 i (x k) * binomProb n2 j (y k)) =
      ∑ k, w k * binomProb n1 i (x k) * (1 - y k) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have : ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
        (w k * binomProb n1 i (x k) * binomProb n2 j (y k)) =
        w k * binomProb n1 i (x k) *
        ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * binomProb n2 j (y k) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [this, sum_binomProb_comp_moment hn2]
  have hsum2 : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
      (∑ k, w k * binomProb n1 (i - 1) (x k) * binomProb n2 j (y k)) =
      ∑ k, w k * binomProb n1 (i - 1) (x k) * y k := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
        (w k * binomProb n1 (i - 1) (x k) * binomProb n2 j (y k)) =
        w k * binomProb n1 (i - 1) (x k) *
        ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * binomProb n2 j (y k) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [this, sum_binomProb_first_moment hn2]
  rw [hsum1, hsum2, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hstep := binomProb_step_identity hi1 hin (x k) (y k)
  linear_combination w k * hstep

theorem twoTimeTest_eq_zero_neutral {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i = 0 := by
  classical
  rw [twoTimeTest_twoTimeSpectrum (by omega) hin hn2]
  have hfib : ∑ k, w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) =
      ∑ a ∈ univ.image x, binomProb (n1 - 1) (i - 1) a *
        ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) := by
    rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x)
      (fun k _ => mem_image_of_mem x (mem_univ k))]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hxk : x k = a := (mem_filter.mp hk).2
    rw [hxk]; ring
  rw [hfib]
  have hzero : ∀ a ∈ univ.image x,
      binomProb (n1 - 1) (i - 1) a *
        ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) = 0 := by
    intro a _
    have hinner : ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) = 0 := by
      have h1 : ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) =
          (∑ k ∈ univ.filter (fun k => x k = a), w k * a) -
          (∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [(mem_filter.mp hk).2]; ring
      rw [h1, ← sum_mul, hmart a, sub_self]
    rw [hinner, mul_zero]
  rw [sum_eq_zero hzero, mul_zero]

theorem twoTimeTest_sign_selected {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (habs : ∀ k, x k = 1 → y k = 1)
    (hup : ∀ k, 0 < x k → x k < 1 → x k ≤ y k)
    (hstrict : ∃ k, 0 < w k ∧ 0 < x k ∧ x k < 1 ∧ x k < y k) :
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i < 0 := by
  rw [twoTimeTest_twoTimeSpectrum (by omega) hin hn2]
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hle : ∀ k ∈ (univ : Finset ι),
      w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) ≤ 0 := by
    intro k _
    rcases (hx k).1.eq_or_lt with hx0 | hx0
    · rw [← hx0, binomProb_zero_of_pos (by omega)]
      simp
    · rcases (hx k).2.eq_or_lt with hx1 | hx1
      · rw [habs k hx1, hx1, sub_self, mul_zero]
      · have hb : 0 < binomProb (n1 - 1) (i - 1) (x k) :=
          binomProb_pos (by omega) hx0 hx1
        have hxy : x k - y k ≤ 0 := sub_nonpos.mpr (hup k hx0 hx1)
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw k) hb.le) hxy
  rcases hstrict with ⟨k0, hwk0, hxk0, hxk1, hxyk⟩
  have hlt : w k0 * binomProb (n1 - 1) (i - 1) (x k0) * (x k0 - y k0) < 0 := by
    have hb : 0 < binomProb (n1 - 1) (i - 1) (x k0) :=
      binomProb_pos (by omega) hxk0 hxk1
    have hxy : x k0 - y k0 < 0 := sub_neg.mpr hxyk
    exact mul_neg_of_pos_of_neg (mul_pos hwk0 hb) hxy
  have hsum : ∑ k : ι, w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) < 0 := by
    have := sum_lt_sum (f := fun k => w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k))
      (g := fun _ => (0 : ℝ)) hle ⟨k0, mem_univ k0, hlt⟩
    simpa using this
  exact mul_neg_of_pos_of_neg hn1pos hsum

theorem twoTimeTest_pos_of_downward_drift {ι : Type*} [Fintype ι] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) (w x y : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (habs : ∀ k, x k = 1 → y k = 1)
    (hdown : ∀ k, 0 < x k → x k < 1 → y k ≤ x k)
    (hstrict : ∃ k, 0 < w k ∧ 0 < x k ∧ x k < 1 ∧ y k < x k) :
    0 < twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i := by
  rw [twoTimeTest_twoTimeSpectrum (by omega) hin hn2]
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hge : ∀ k ∈ (univ : Finset ι),
      (0 : ℝ) ≤ w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) := by
    intro k _
    rcases (hx k).1.eq_or_lt with hx0 | hx0
    · rw [← hx0, binomProb_zero_of_pos (by omega)]
      simp
    · rcases (hx k).2.eq_or_lt with hx1 | hx1
      · rw [habs k hx1, hx1, sub_self, mul_zero]
      · have hb : 0 < binomProb (n1 - 1) (i - 1) (x k) :=
          binomProb_pos (by omega) hx0 hx1
        have hxy : 0 ≤ x k - y k := sub_nonneg.mpr (hdown k hx0 hx1)
        exact mul_nonneg (mul_nonneg (hw k) hb.le) hxy
  rcases hstrict with ⟨k0, hwk0, hxk0, hxk1, hxyk⟩
  have hgt : (0 : ℝ) < w k0 * binomProb (n1 - 1) (i - 1) (x k0) * (x k0 - y k0) := by
    have hb : 0 < binomProb (n1 - 1) (i - 1) (x k0) :=
      binomProb_pos (by omega) hxk0 hxk1
    have hxy : 0 < x k0 - y k0 := sub_pos.mpr hxyk
    exact mul_pos (mul_pos hwk0 hb) hxy
  have hsum : 0 < ∑ k : ι, w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k) := by
    have := sum_lt_sum (f := fun _ => (0 : ℝ))
      (g := fun k => w k * binomProb (n1 - 1) (i - 1) (x k) * (x k - y k))
      hge ⟨k0, mem_univ k0, hgt⟩
    simpa using this
  exact mul_pos hn1pos hsum

theorem minimal_twoTime_witness (S : ℕ → ℕ → ℝ) :
    twoTimeTest 2 1 S 2 = 2 * S 2 0 - S 1 1 := by
  unfold twoTimeTest
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

def neutralSpec1 (n1 : ℕ) (x cNew : ℝ) (i j : ℕ) : ℝ :=
  binomProb n1 i x * binomProb 1 j x + if i = 0 ∧ j = 1 then cNew else 0

lemma twoTimeTest_n2_one (n1 : ℕ) (S : ℕ → ℕ → ℝ) (i : ℕ) :
    twoTimeTest n1 1 S i =
    (i : ℝ) * S i 0 - ((n1 + 1 - i : ℕ) : ℝ) * S (i - 1) 1 := by
  unfold twoTimeTest
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, div_one,
    sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add]

lemma bernstein_linear_independent {m : ℕ} (c : Fin (m + 1) → ℝ)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∑ k : Fin (m + 1), c k * binomProb m k x = 0) :
    ∀ k : Fin (m + 1), c k = 0 := by
  let P : Polynomial ℝ := ∑ k : Fin (m + 1),
    Polynomial.C (c k * (Nat.choose m k : ℝ)) * Polynomial.X ^ (k : ℕ)
  have hP_eval : ∀ u : ℝ, 0 < u → P.eval u = 0 := by
    intro u hu
    let x := u / (1 + u)
    have h1u : 0 < 1 + u := by linarith
    have hx0 : 0 < x := div_pos hu h1u
    have hx1 : x < 1 := (div_lt_one h1u).mpr (by linarith)
    have h1x : 1 - x = 1 / (1 + u) := by
      dsimp [x]; field_simp; ring
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have hsum0 := h x ⟨hx0, hx1⟩
    have hratio : x / (1 - x) = u := by
      rw [h1x]; dsimp [x]; field_simp
    have hterm : ∀ k : Fin (m + 1),
        c k * (Nat.choose m k : ℝ) * u ^ (k : ℕ) =
        c k * binomProb m k x / (1 - x) ^ m := by
      intro k
      unfold binomProb
      rw [← hratio, div_pow]
      have hpow : (1 - x) ^ m = (1 - x) ^ (k : ℕ) * (1 - x) ^ (m - (k : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)]
      rw [hpow]
      have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1x_pos
      field_simp [h1x0]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simp_rw [hterm, div_eq_mul_inv]
    rw [← sum_mul, hsum0, zero_mul]
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite {u : ℝ | P.IsRoot u} :=
      (Set.Ioi_infinite (0 : ℝ)).mono fun u hu => hP_eval u hu
    have hfin : {u : ℝ | P.IsRoot u}.Finite := by
      have hsub : {u : ℝ | P.IsRoot u} ⊆ (P.roots.toFinset : Set ℝ) := by
        intro u hu
        simpa [Polynomial.mem_roots hne] using hu
      exact (P.roots.toFinset.finite_toSet).subset hsub
    exact hinf hfin
  intro k
  have hcoeff : P.coeff (k : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  rw [sum_eq_single k] at hcoeff
  · simp only [↓reduceIte, mul_one] at hcoeff
    have hch : (Nat.choose m (k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ k.2))
    exact (mul_eq_zero.mp hcoeff).resolve_right hch
  · intro j _ hjk
    have : (k : ℕ) ≠ (j : ℕ) := fun heq => hjk (Fin.ext heq.symm)
    simp [this]
  · intro hk
    exact absurd (mem_univ k) hk

lemma binomProb_mul_one_sub {n i : ℕ} (hi : i ≤ n) (x : ℝ) :
    binomProb n i x * (1 - x) =
    (((n + 1 - i : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * binomProb (n + 1) i x := by
  unfold binomProb
  have hch : ((n + 1 : ℕ) : ℝ) * (Nat.choose n i : ℝ) =
      (Nat.choose (n + 1) i : ℝ) * ((n + 1 - i : ℕ) : ℝ) := by
    have h1 := Nat.add_one_mul_choose_eq n i
    have h2 := Nat.choose_succ_right_eq (n + 1) i
    have h3 : (n + 1) * Nat.choose n i = Nat.choose (n + 1) i * (n + 1 - i) := by
      linarith
    exact_mod_cast h3
  have hpow : (1 - x) ^ (n + 1 - i) = (1 - x) ^ (n - i) * (1 - x) := by
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub, pow_succ]
  rw [hpow]
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  linear_combination x ^ i * (1 - x) ^ (n - i) * (1 - x) * hch

lemma binomProb_mul_self (n i : ℕ) (x : ℝ) :
    binomProb n i x * x =
    (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * binomProb (n + 1) (i + 1) x := by
  unfold binomProb
  have hch : ((n + 1 : ℕ) : ℝ) * (Nat.choose n i : ℝ) =
      (Nat.choose (n + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  have hsub : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ n i
  rw [hsub, pow_succ]
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  linear_combination x ^ i * x * (1 - x) ^ (n - i) * hch

theorem twoTime_linear_tests_complete {n1 : ℕ} (hn1 : 1 ≤ n1)
    (a : Fin (n1 + 1) → Fin 2 → ℝ)
    (ha00 : a 0 0 = 0) (hann : a (Fin.last n1) 1 = 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ cNew : ℝ, 0 < cNew →
      ∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * neutralSpec1 n1 x cNew i j = 0) ↔
    ∃ c : ℕ → ℝ, ∀ S : ℕ → ℕ → ℝ,
      (∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * S i j) =
      ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 1 S k := by
  constructor
  · intro hvan
    have ha01 : a 0 1 = 0 := by
      have h1 := hvan (1 / 2) (by norm_num) 1 (by norm_num)
      have h2 := hvan (1 / 2) (by norm_num) 2 (by norm_num)
      have hdiff :
          (∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * neutralSpec1 n1 (1 / 2) 2 i j) -
          (∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * neutralSpec1 n1 (1 / 2) 1 i j) =
          a 0 1 := by
        rw [← sum_sub_distrib]
        have hrow : ∀ i : Fin (n1 + 1),
            (∑ j : Fin 2, a i j * neutralSpec1 n1 (1 / 2) 2 i j) -
            (∑ j : Fin 2, a i j * neutralSpec1 n1 (1 / 2) 1 i j) =
            if i = 0 then a 0 1 else 0 := by
          intro i
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          unfold neutralSpec1
          by_cases hi : i = 0
          · subst hi; simp; ring
          · have hival : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
            simp [hi, hival]
        simp_rw [hrow]
        simp
      linarith
    let coeff : Fin (n1 + 2) → ℝ := fun k =>
      (if h1 : (k : ℕ) ≤ n1 then
        (((n1 + 1 - (k : ℕ) : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) * a ⟨k, Nat.lt_succ_of_le h1⟩ 0
      else 0) +
      (if h2 : 1 ≤ (k : ℕ) then
        (((k : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) * a ⟨(k : ℕ) - 1, by omega⟩ 1
      else 0)
    have hpoly : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∑ k : Fin (n1 + 2), coeff k * binomProb (n1 + 1) k x = 0 := by
      intro x hx
      have h0 := hvan x hx 1 (by norm_num)
      have hrewrite :
          ∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * neutralSpec1 n1 x 1 i j =
          ∑ k : Fin (n1 + 2), coeff k * binomProb (n1 + 1) k x := by
        have hstep1 :
            ∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * neutralSpec1 n1 x 1 i j =
            (∑ i : Fin (n1 + 1),
              a i 0 * (((n1 + 1 - (i : ℕ) : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                binomProb (n1 + 1) i x) +
            (∑ i : Fin (n1 + 1),
              a i 1 * ((((i : ℕ) + 1 : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                binomProb (n1 + 1) ((i : ℕ) + 1) x) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          unfold neutralSpec1
          have hb0 : binomProb 1 0 x = 1 - x := by unfold binomProb; simp
          have hb1 : binomProb 1 1 x = x := by unfold binomProb; simp
          have hm0 := binomProb_mul_one_sub (Nat.le_of_lt_succ i.2) x
          have hm1 := binomProb_mul_self n1 i x
          by_cases hi : i = 0
          · subst hi
            simp only [Fin.val_zero, Fin.val_one, ha00, ha01, zero_mul, add_zero]
          · have hival : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
            simp only [Fin.val_zero, Fin.val_one, hival, false_and, ↓reduceIte, add_zero, hb0, hb1]
            calc
              a i 0 * (binomProb n1 i x * (1 - x)) + a i 1 * (binomProb n1 i x * x)
                = a i 0 * ((((n1 + 1 - (i : ℕ) : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                    binomProb (n1 + 1) i x) +
                  a i 1 * (((((i : ℕ) + 1 : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                    binomProb (n1 + 1) ((i : ℕ) + 1) x) := by rw [hm0, hm1]
              _ = _ := by ring
        rw [hstep1]
        have hleft :
            ∑ i : Fin (n1 + 1),
              a i 0 * (((n1 + 1 - (i : ℕ) : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                binomProb (n1 + 1) i x =
            ∑ k : Fin (n1 + 2),
              (if h1 : (k : ℕ) ≤ n1 then
                (((n1 + 1 - (k : ℕ) : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                  a ⟨k, Nat.lt_succ_of_le h1⟩ 0
              else 0) * binomProb (n1 + 1) k x := by
          symm
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ ((Fin.last (n1 + 1) : Fin (n1 + 2)) : ℕ) ≤ n1 := by
            simp
          simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
          refine sum_congr rfl fun i _ => ?_
          have hi : (i : ℕ) ≤ n1 := Nat.le_of_lt_succ i.2
          simp only [Fin.val_castSucc, hi, ↓reduceDIte, Fin.eta]
          ring
        have hright :
            ∑ i : Fin (n1 + 1),
              a i 1 * ((((i : ℕ) + 1 : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) *
                binomProb (n1 + 1) ((i : ℕ) + 1) x =
            ∑ k : Fin (n1 + 2),
              (if h2 : 1 ≤ (k : ℕ) then
                (((k : ℕ) : ℝ) / ((n1 + 1 : ℕ) : ℝ)) * a ⟨(k : ℕ) - 1, by omega⟩ 1
              else 0) * binomProb (n1 + 1) k x := by
          symm
          rw [Fin.sum_univ_succ]
          have hzero : ¬ (1 ≤ ((0 : Fin (n1 + 2)) : ℕ)) := by simp
          simp only [hzero, ↓reduceDIte, zero_mul, zero_add]
          refine sum_congr rfl fun i _ => ?_
          have h1 : 1 ≤ (i : ℕ) + 1 := Nat.succ_le_succ (Nat.zero_le _)
          simp only [Fin.val_succ, h1, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
          ring
        rw [hleft, hright, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        dsimp [coeff]; ring
      rw [← hrewrite, h0]
    have hcoeff0 := bernstein_linear_independent coeff hpoly
    have hrel : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n1) →
        ((n1 + 1 - k : ℕ) : ℝ) * a ⟨k, Nat.lt_succ_of_le hk⟩ 0 +
        (k : ℝ) * a ⟨k - 1, by omega⟩ 1 = 0 := by
      intro k hk1 hkn
      have hc := hcoeff0 ⟨k, by omega⟩
      dsimp [coeff] at hc
      simp only [hkn, hk1, ↓reduceDIte] at hc
      have hden : ((n1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul := congrArg (fun t => ((n1 + 1 : ℕ) : ℝ) * t) hc
      simp only [mul_zero] at hmul
      field_simp [hden] at hmul
      linarith
    have ha10 : a ⟨1, by omega⟩ 0 = 0 := by
      have h1 := hrel 1 le_rfl hn1
      simp only [Nat.sub_self] at h1
      have h0 : (⟨0, by omega⟩ : Fin (n1 + 1)) = 0 := rfl
      rw [h0, ha01, mul_zero, add_zero] at h1
      have hn1_pos : ((n1 + 1 - 1 : ℕ) : ℝ) ≠ 0 := by
        have : n1 + 1 - 1 = n1 := by omega
        rw [this]; exact_mod_cast Nat.ne_of_gt hn1
      exact (mul_eq_zero.mp h1).resolve_left hn1_pos
    let c : ℕ → ℝ := fun k =>
      if hk : k ≤ n1 then a ⟨k, Nat.lt_succ_of_le hk⟩ 0 / (k : ℝ) else 0
    refine ⟨c, fun S => ?_⟩
    have hT : ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 1 S k =
        (∑ k ∈ Icc 2 n1, c k * (k : ℝ) * S k 0) +
        (∑ k ∈ Icc 2 n1, (-(c k * ((n1 + 1 - k : ℕ) : ℝ))) * S (k - 1) 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [twoTimeTest_n2_one]; ring
    rw [hT]
    have hL : (∑ i : Fin (n1 + 1), ∑ j : Fin 2, a i j * S i j) =
        (∑ i : Fin (n1 + 1), a i 0 * S i 0) + (∑ i : Fin (n1 + 1), a i 1 * S i 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]; rfl
    rw [hL]
    have hpart0 : ∑ i : Fin (n1 + 1), a i 0 * S i 0 =
        ∑ k ∈ Icc 2 n1, c k * (k : ℝ) * S k 0 := by
      have hconv : ∑ i : Fin (n1 + 1), a i 0 * S i 0 =
          ∑ m ∈ range (n1 + 1),
            (if hm : m ≤ n1 then a ⟨m, Nat.lt_succ_of_le hm⟩ 0 else 0) * S m 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) ≤ n1 := Nat.le_of_lt_succ i.2
        simp [hi]
      rw [hconv]
      have hrange : range (n1 + 1) = insert 0 (insert 1 (Icc 2 n1)) := by
        ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, sum_insert (by simp), sum_insert (by simp)]
      have h0' : (if h : 0 ≤ n1 then a ⟨0, Nat.lt_succ_of_le h⟩ 0 else 0) = 0 := by
        simp [ha00]
      have h1' : (if h : 1 ≤ n1 then a ⟨1, Nat.lt_succ_of_le h⟩ 0 else 0) = 0 := by
        simp [hn1, ha10]
      rw [h0', h1', zero_mul, zero_mul, zero_add, zero_add]
      refine sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
      have hkn : k ≤ n1 := (mem_Icc.mp hk).2
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      dsimp [c]
      simp only [hkn, ↓reduceDIte]
      rw [div_mul_cancel₀ _ hk0]
    have hpart1 : ∑ i : Fin (n1 + 1), a i 1 * S i 1 =
        ∑ k ∈ Icc 2 n1, (-(c k * ((n1 + 1 - k : ℕ) : ℝ))) * S (k - 1) 1 := by
      have hshift : ∑ k ∈ Icc 2 n1, (-(c k * ((n1 + 1 - k : ℕ) : ℝ))) * S (k - 1) 1 =
          ∑ m ∈ Icc 1 (n1 - 1),
            (if hm : m ≤ n1 then a ⟨m, Nat.lt_succ_of_le hm⟩ 1 else 0) * S m 1 := by
        refine sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 heq
          have h1 : 2 ≤ k1 ∧ k1 ≤ n1 := mem_Icc.mp (mem_coe.mp hk1)
          have h2 : 2 ≤ k2 ∧ k2 ≤ n1 := mem_Icc.mp (mem_coe.mp hk2)
          dsimp at heq
          omega
        · intro m hm
          have hm' : 1 ≤ m ∧ m ≤ n1 - 1 := mem_Icc.mp (mem_coe.mp hm)
          refine ⟨m + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp
        · intro k hk
          have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
          have hkn : k ≤ n1 := (mem_Icc.mp hk).2
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hr := hrel k (by omega) hkn
          dsimp [c]
          have hkm : k - 1 ≤ n1 := by omega
          simp only [hkn, hkm, ↓reduceDIte]
          have hcoef : -(a ⟨k, Nat.lt_succ_of_le hkn⟩ 0 / (k : ℝ) *
              ((n1 + 1 - k : ℕ) : ℝ)) = a ⟨k - 1, by omega⟩ 1 := by
            field_simp [hk0]
            linarith
          rw [hcoef]
      rw [hshift]
      have hconv : ∑ i : Fin (n1 + 1), a i 1 * S i 1 =
          ∑ m ∈ range (n1 + 1),
            (if hm : m ≤ n1 then a ⟨m, Nat.lt_succ_of_le hm⟩ 1 else 0) * S m 1 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) ≤ n1 := Nat.le_of_lt_succ i.2
        simp [hi]
      rw [hconv]
      have hrange : range (n1 + 1) = insert 0 (insert n1 (Icc 1 (n1 - 1))) := by
        ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, sum_insert (by simp; omega), sum_insert (by simp; omega)]
      have h0' : (if h : 0 ≤ n1 then a ⟨0, Nat.lt_succ_of_le h⟩ 1 else 0) = 0 := by
        simp [ha01]
      have hn' : (if h : n1 ≤ n1 then a ⟨n1, Nat.lt_succ_of_le h⟩ 1 else 0) = 0 := by
        simp only [le_refl, ↓reduceDIte]
        exact hann
      rw [h0', hn', zero_mul, zero_mul, zero_add, zero_add]
    rw [hpart0, hpart1]
  · rintro ⟨c, hc⟩ x _ cNew _
    rw [hc (neutralSpec1 n1 x cNew)]
    refine sum_eq_zero fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hkn : k ≤ n1 := (mem_Icc.mp hk).2
    rw [twoTimeTest_n2_one]
    unfold neutralSpec1
    have hk0 : k ≠ 0 := by omega
    have hk1 : k - 1 ≠ 0 := by omega
    simp only [hk0, hk1, false_and, ↓reduceIte, add_zero]
    have hb0 : binomProb 1 0 x = 1 - x := by unfold binomProb; simp
    have hb1 : binomProb 1 1 x = x := by unfold binomProb; simp
    rw [hb0, hb1]
    have hstep := binomProb_step_identity (by omega) hkn x x
    rw [sub_self, mul_zero] at hstep
    have : (k : ℝ) * (binomProb n1 k x * (1 - x)) -
        ((n1 + 1 - k : ℕ) : ℝ) * (binomProb n1 (k - 1) x * x) = 0 := by
      linear_combination hstep
    rw [this, mul_zero]

theorem twoTime_n1_one_no_linear_test
    (a : Fin 2 → Fin 2 → ℝ) (ha00 : a 0 0 = 0) (ha11 : a 1 1 = 0)
    (hvan : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ cNew : ℝ, 0 < cNew →
      ∑ i : Fin 2, ∑ j : Fin 2, a i j * neutralSpec1 1 x cNew i j = 0) :
    ∀ i j : Fin 2, a i j = 0 := by
  have hcomp := (twoTime_linear_tests_complete (n1 := 1) le_rfl a ha00 ha11).mp hvan
  rcases hcomp with ⟨c, hc⟩
  have hzero : ∀ S : ℕ → ℕ → ℝ, ∑ i : Fin 2, ∑ j : Fin 2, a i j * S i j = 0 := by
    intro S
    rw [hc S]
    have hempty : Icc 2 1 = ∅ := by decide
    rw [hempty, sum_empty]
  intro i j
  have hS := hzero (fun u v => if u = (i : ℕ) ∧ v = (j : ℕ) then 1 else 0)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hS
  fin_cases i <;> fin_cases j <;> simp_all

def flipSpectrum (n1 n2 : ℕ) (S : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  S (n1 - i) (n2 - j)

def mispolarizedSpectrum (n1 n2 : ℕ) (ε : ℝ) (S : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (1 - ε) * S i j + ε * flipSpectrum n1 n2 S i j

def twoTimeSpectrumWithNew {ι ι' : Type*} [Fintype ι] [Fintype ι'] (n1 n2 : ℕ)
    (w x y : ι → ℝ) (wNew yNew : ι' → ℝ) (i j : ℕ) : ℝ :=
  twoTimeSpectrum n1 n2 w x y i j +
  if i = 0 then ∑ m, wNew m * binomProb n2 j (yNew m) else 0

lemma twoTimeTest_flip {n1 n2 i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2)
    (S : ℕ → ℕ → ℝ) :
    twoTimeTest n1 n2 (flipSpectrum n1 n2 S) i = -twoTimeTest n1 n2 S (n1 + 1 - i) := by
  unfold twoTimeTest flipSpectrum
  have hn20 : (n2 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn2
  have h1 : ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S (n1 - i) (n2 - (j : ℕ)) =
      ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S (n1 - i) (j : ℕ) := by
    rw [← Equiv.sum_comp (Fin.revPerm)]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hjle : (j : ℕ) ≤ n2 := Nat.le_of_lt_succ j.2
    have hrev : n2 + 1 - ((j : ℕ) + 1) = n2 - (j : ℕ) := Nat.succ_sub_succ n2 j
    have hsub1 : n2 - (n2 - (j : ℕ)) = (j : ℕ) := Nat.sub_sub_self hjle
    have hcast : ((n2 - (j : ℕ) : ℕ) : ℝ) = (n2 : ℝ) - (j : ℝ) := Nat.cast_sub hjle
    rw [hrev, hsub1, hcast]
    field_simp [hn20]
    ring
  have h2 : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S (n1 - (i - 1)) (n2 - (j : ℕ)) =
      ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S (n1 - (i - 1)) (j : ℕ) := by
    rw [← Equiv.sum_comp (Fin.revPerm)]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hjle : (j : ℕ) ≤ n2 := Nat.le_of_lt_succ j.2
    have hrev : n2 + 1 - ((j : ℕ) + 1) = n2 - (j : ℕ) := Nat.succ_sub_succ n2 j
    have hsub1 : n2 - (n2 - (j : ℕ)) = (j : ℕ) := Nat.sub_sub_self hjle
    have hcast : ((n2 - (j : ℕ) : ℕ) : ℝ) = (n2 : ℝ) - (j : ℝ) := Nat.cast_sub hjle
    rw [hrev, hsub1, hcast]
    field_simp [hn20]
  rw [h1, h2]
  have ha : n1 - (i - 1) = n1 + 1 - i := by omega
  have hb : n1 - i = (n1 + 1 - i) - 1 := by omega
  have hc : n1 + 1 - (n1 + 1 - i) = i := by omega
  rw [ha, hb, hc]
  ring

lemma twoTimeTest_mispolarized {n1 n2 i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2)
    (ε : ℝ) (S : ℕ → ℕ → ℝ) :
    twoTimeTest n1 n2 (mispolarizedSpectrum n1 n2 ε S) i =
    (1 - ε) * twoTimeTest n1 n2 S i - ε * twoTimeTest n1 n2 S (n1 + 1 - i) := by
  have hlin : twoTimeTest n1 n2 (mispolarizedSpectrum n1 n2 ε S) i =
      (1 - ε) * twoTimeTest n1 n2 S i + ε * twoTimeTest n1 n2 (flipSpectrum n1 n2 S) i := by
    unfold twoTimeTest mispolarizedSpectrum
    have hA : ∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) *
        ((1 - ε) * S i j + ε * flipSpectrum n1 n2 S i j) =
        (1 - ε) * (∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S i j) +
        ε * (∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * flipSpectrum n1 n2 S i j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    have hB : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
        ((1 - ε) * S (i - 1) j + ε * flipSpectrum n1 n2 S (i - 1) j) =
        (1 - ε) * (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S (i - 1) j) +
        ε * (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * flipSpectrum n1 n2 S (i - 1) j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [hA, hB]; ring
  rw [hlin, twoTimeTest_flip hi1 hin hn2]
  ring

lemma twoTimeTest_withNew_eq_base {ι ι' : Type*} [Fintype ι] [Fintype ι'] {n1 n2 i : ℕ}
    (hi2 : 2 ≤ i) (w x y : ι → ℝ) (wNew yNew : ι' → ℝ) :
    twoTimeTest n1 n2 (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew) i =
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) i := by
  unfold twoTimeTest twoTimeSpectrumWithNew
  have h1 : i ≠ 0 := by omega
  have h2 : i - 1 ≠ 0 := by omega
  simp [h1, h2]

lemma twoTimeTest_withNew_one {ι ι' : Type*} [Fintype ι] [Fintype ι'] {n1 n2 : ℕ}
    (hn2 : 1 ≤ n2) (w x y : ι → ℝ) (wNew yNew : ι' → ℝ) :
    twoTimeTest n1 n2 (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew) 1 =
    twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) 1 -
    (n1 : ℝ) * ∑ m, wNew m * yNew m := by
  unfold twoTimeTest twoTimeSpectrumWithNew
  simp only [Nat.one_ne_zero, ↓reduceIte, add_zero, Nat.sub_self, Nat.add_sub_cancel]
  have hsplit : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
      (twoTimeSpectrum n1 n2 w x y 0 j + ∑ m, wNew m * binomProb n2 j (yNew m)) =
      (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * twoTimeSpectrum n1 n2 w x y 0 j) +
      (∑ m, wNew m * yNew m) := by
    have h1 : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
        (twoTimeSpectrum n1 n2 w x y 0 j + ∑ m, wNew m * binomProb n2 j (yNew m)) =
        (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * twoTimeSpectrum n1 n2 w x y 0 j) +
        (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) *
          ∑ m, wNew m * binomProb n2 j (yNew m)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [h1]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    have h2 : ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * (wNew m * binomProb n2 j (yNew m)) =
        wNew m * ∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * binomProb n2 j (yNew m) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [h2, sum_binomProb_first_moment hn2]
  rw [hsplit]
  ring

theorem twoTime_mispolarization_robust_interior {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hi_top : i ≤ n1 - 1) (hn2 : 1 ≤ n2) (ε : ℝ)
    (w x y : ι → ℝ) (wNew yNew : ι' → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) i = 0 := by
  have hin : i ≤ n1 := by omega
  rw [twoTimeTest_mispolarized (by omega) hin hn2]
  rw [twoTimeTest_withNew_eq_base hi2, twoTimeTest_withNew_eq_base (by omega)]
  rw [twoTimeTest_eq_zero_neutral hi2 hin hn2 w x y hmart]
  rw [twoTimeTest_eq_zero_neutral (by omega) (by omega) hn2 w x y hmart]
  ring

theorem twoTime_mispolarization_bias_top {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {n1 n2 : ℕ} (hn1 : 2 ≤ n1) (hn2 : 1 ≤ n2) {ε : ℝ} (hε : 0 < ε)
    (w x y : ι → ℝ) (wNew yNew : ι' → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a)
    (hflux : 0 < ∑ m, wNew m * yNew m) :
    twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) n1 =
      ε * (n1 : ℝ) * (∑ m, wNew m * yNew m) ∧
    0 < twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) n1 := by
  classical
  have h1 : twoTimeTest n1 n2 (twoTimeSpectrum n1 n2 w x y) 1 = 0 := by
    rw [twoTimeTest_twoTimeSpectrum le_rfl (by omega) hn2]
    have hfib : ∑ k, w k * binomProb (n1 - 1) 0 (x k) * (x k - y k) =
        ∑ a ∈ univ.image x, binomProb (n1 - 1) 0 a *
          ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) := by
      rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x)
        (fun k _ => mem_image_of_mem x (mem_univ k))]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [(mem_filter.mp hk).2]; ring
    rw [hfib]
    have hzero : ∀ a ∈ univ.image x,
        binomProb (n1 - 1) 0 a *
          ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) = 0 := by
      intro a _
      have hinner : ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) = 0 := by
        have hsub : ∑ k ∈ univ.filter (fun k => x k = a), w k * (x k - y k) =
            (∑ k ∈ univ.filter (fun k => x k = a), w k * a) -
            (∑ k ∈ univ.filter (fun k => x k = a), w k * y k) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun k hk => ?_
          rw [(mem_filter.mp hk).2]; ring
        rw [hsub, ← sum_mul, hmart a, sub_self]
      rw [hinner, mul_zero]
    rw [sum_eq_zero hzero, mul_zero]
  have heq : twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) n1 =
      ε * (n1 : ℝ) * (∑ m, wNew m * yNew m) := by
    rw [twoTimeTest_mispolarized (by omega) le_rfl hn2]
    have hidx : n1 + 1 - n1 = 1 := by omega
    rw [hidx, twoTimeTest_withNew_eq_base hn1,
      twoTimeTest_eq_zero_neutral hn1 le_rfl hn2 w x y hmart,
      twoTimeTest_withNew_one hn2, h1]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hn1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  positivity

abbrev Pair4 := { s : Finset (Fin 4) // s.card = 2 }

abbrev TwoStepBinary :=
  { p : Pair4 × Option (Fin 4) // ∀ k, p.2 = some k → k ∉ p.1.1 }

def isBalanced (o : TwoStepBinary) : Bool := o.1.2.isNone

def permAct (σ : Equiv.Perm (Fin 4)) (o : TwoStepBinary) : TwoStepBinary :=
  ⟨(⟨o.1.1.1.map σ.toEmbedding, by simp [o.1.1.2]⟩, o.1.2.map σ), by
    intro k hk
    rcases Option.map_eq_some_iff.mp hk with ⟨k₀, hk₀, rfl⟩
    simp [o.2 k₀ hk₀]⟩

def balancedProb (p : TwoStepBinary → ℝ) : ℝ :=
  ∑ o : TwoStepBinary, if isBalanced o then p o else 0

def totalBinaryProb (p : TwoStepBinary → ℝ) : ℝ :=
  ∑ o : TwoStepBinary, p o

lemma card_twoStepBinary : Fintype.card TwoStepBinary = 18 := by decide

lemma card_balanced_twoStepBinary :
    (univ.filter (fun o : TwoStepBinary => isBalanced o = true)).card = 6 := by decide

lemma card_caterpillar_twoStepBinary :
    (univ.filter (fun o : TwoStepBinary => isBalanced o = false)).card = 12 := by decide

theorem exchangeable_balanced_prob_eq_one_third (p : TwoStepBinary → ℝ)
    (h3 : ∀ (e : Pair4) (k : Fin 4) (hk : k ∉ e.1),
      p ⟨(e, some k), fun k' hk' => by cases hk'; exact hk⟩ =
      p ⟨(e, none), fun _ hk' => by cases hk'⟩)
    (hpos : 0 < totalBinaryProb p) :
    balancedProb p / totalBinaryProb p = 1 / 3 := by
  have hbal : balancedProb p = ∑ e : Pair4, p ⟨(e, none), fun _ hk => by cases hk⟩ := by
    unfold balancedProb
    rw [← sum_fiberwise (g := fun o : TwoStepBinary => o.1.1)]
    refine sum_congr rfl fun e _ => ?_
    let o0 : TwoStepBinary := ⟨(e, none), fun _ hk => by cases hk⟩
    rw [sum_eq_single o0]
    · simp [o0, isBalanced]
    · intro o ho hne
      have he : o.1.1 = e := (mem_filter.mp ho).2
      cases h2 : o.1.2 with
      | none =>
        exfalso
        apply hne
        exact Subtype.ext (Prod.ext he h2)
      | some k =>
        simp [isBalanced, h2]
    · intro hmem
      simp [o0] at hmem
  have htot : totalBinaryProb p = 3 * ∑ e : Pair4, p ⟨(e, none), fun _ hk => by cases hk⟩ := by
    unfold totalBinaryProb
    rw [← sum_fiberwise (g := fun o : TwoStepBinary => o.1.1), mul_sum]
    refine sum_congr rfl fun e _ => ?_
    let o0 : TwoStepBinary := ⟨(e, none), fun _ hk => by cases hk⟩
    have hconst : ∀ o ∈ univ.filter (fun o : TwoStepBinary => o.1.1 = e), p o = p o0 := by
      intro o ho
      have he : o.1.1 = e := (mem_filter.mp ho).2
      cases h2 : o.1.2 with
      | none =>
        have : o = o0 := Subtype.ext (Prod.ext he h2)
        rw [this]
      | some k =>
        have hk : k ∉ e.1 := he ▸ o.2 k h2
        have : o = ⟨(e, some k), fun k' hk' => by cases hk'; exact hk⟩ :=
          Subtype.ext (Prod.ext he h2)
        rw [this]
        exact h3 e k hk
    rw [sum_congr rfl hconst, sum_const]
    have hcard : (univ.filter (fun o : TwoStepBinary => o.1.1 = e)).card = 3 := by
      have hcard_all : ∀ e' : Pair4,
          (univ.filter (fun o : TwoStepBinary => o.1.1 = e')).card = 3 := by decide
      exact hcard_all e
    rw [hcard, nsmul_eq_mul]
    norm_num
    rfl
  have hne : totalBinaryProb p ≠ 0 := ne_of_gt hpos
  rw [div_eq_div_iff hne (by norm_num), hbal, htot]
  ring

theorem exchangeable_mixture_balanced_prob_eq_one_third {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → TwoStepBinary → ℝ)
    (hcomp : ∀ r, 3 * balancedProb (p r) = totalBinaryProb (p r))
    (hpos : 0 < totalBinaryProb (fun o => ∑ r, w r * p r o)) :
    balancedProb (fun o => ∑ r, w r * p r o) /
    totalBinaryProb (fun o => ∑ r, w r * p r o) = 1 / 3 := by
  have hbal : balancedProb (fun o => ∑ r, w r * p r o) = ∑ r, w r * balancedProb (p r) := by
    unfold balancedProb
    have h1 : ∀ o : TwoStepBinary,
        (if isBalanced o then ∑ r, w r * p r o else 0) =
        ∑ r, w r * (if isBalanced o then p r o else 0) := by
      intro o; by_cases h : isBalanced o <;> simp [h]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => (mul_sum ..).symm
  have htot : totalBinaryProb (fun o => ∑ r, w r * p r o) =
      ∑ r, w r * totalBinaryProb (p r) := by
    unfold totalBinaryProb
    rw [sum_comm]
    refine sum_congr rfl fun r _ => (mul_sum ..).symm
  have h3eq : 3 * balancedProb (fun o => ∑ r, w r * p r o) =
      totalBinaryProb (fun o => ∑ r, w r * p r o) := by
    rw [hbal, htot, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    linear_combination w r * hcomp r
  have hne : totalBinaryProb (fun o => ∑ r, w r * p r o) ≠ 0 := ne_of_gt hpos
  rw [div_eq_div_iff hne (by norm_num)]
  linarith

def balancedRef : TwoStepBinary :=
  ⟨(⟨{0, 1}, by decide⟩, none), fun _ hk => by cases hk⟩

def caterpillarRef : TwoStepBinary :=
  ⟨(⟨{0, 1}, by decide⟩, some 2), fun k hk => by cases hk; decide⟩

theorem s4_exchangeable_binary_decomp (p : TwoStepBinary → ℝ)
    (hs4 : ∀ (σ : Equiv.Perm (Fin 4)) (o : TwoStepBinary), p (permAct σ o) = p o) :
    balancedProb p = 6 * p balancedRef ∧
    totalBinaryProb p = 6 * p balancedRef + 12 * p caterpillarRef := by
  have horb_bal : ∀ o : TwoStepBinary, isBalanced o = true →
      ∃ σ : Equiv.Perm (Fin 4), permAct σ balancedRef = o := by decide
  have horb_cat : ∀ o : TwoStepBinary, isBalanced o = false →
      ∃ σ : Equiv.Perm (Fin 4), permAct σ caterpillarRef = o := by decide
  have hval_bal : ∀ o : TwoStepBinary, isBalanced o = true → p o = p balancedRef := by
    intro o ho
    rcases horb_bal o ho with ⟨σ, rfl⟩
    exact hs4 σ balancedRef
  have hval_cat : ∀ o : TwoStepBinary, isBalanced o = false → p o = p caterpillarRef := by
    intro o ho
    rcases horb_cat o ho with ⟨σ, rfl⟩
    exact hs4 σ caterpillarRef
  have hb : balancedProb p = 6 * p balancedRef := by
    unfold balancedProb
    rw [← sum_filter]
    have hcongr : ∑ o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = true), p o =
        ∑ _o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = true), p balancedRef :=
      sum_congr rfl fun o ho => hval_bal o (mem_filter.mp ho).2
    rw [hcongr, sum_const, card_balanced_twoStepBinary, nsmul_eq_mul]
    norm_num
  have ht : totalBinaryProb p = 6 * p balancedRef + 12 * p caterpillarRef := by
    unfold totalBinaryProb
    rw [← sum_filter_add_sum_filter_not univ (fun o : TwoStepBinary => isBalanced o = true)]
    have h1 : ∑ o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = true), p o =
        6 * p balancedRef := by
      have hcongr : ∑ o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = true), p o =
          ∑ _o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = true), p balancedRef :=
        sum_congr rfl fun o ho => hval_bal o (mem_filter.mp ho).2
      rw [hcongr, sum_const, card_balanced_twoStepBinary, nsmul_eq_mul]; norm_num
    have h2 : ∑ o ∈ univ.filter (fun o : TwoStepBinary => ¬ isBalanced o = true), p o =
        12 * p caterpillarRef := by
      have hfilt : univ.filter (fun o : TwoStepBinary => ¬ isBalanced o = true) =
          univ.filter (fun o : TwoStepBinary => isBalanced o = false) := by
        ext o; simp
      rw [hfilt]
      have hcongr : ∑ o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = false), p o =
          ∑ _o ∈ univ.filter (fun o : TwoStepBinary => isBalanced o = false), p caterpillarRef :=
        sum_congr rfl fun o ho => hval_cat o (mem_filter.mp ho).2
      rw [hcongr, sum_const, card_caterpillar_twoStepBinary, nsmul_eq_mul]; norm_num
    rw [h1, h2]
  exact ⟨hb, ht⟩

def islandQ (M : ℝ) : ℝ := (4 * M + 1) * (8 * M ^ 2 + 12 * M + 3)

lemma islandQ_pos {M : ℝ} (hM : 0 < M) : 0 < islandQ M := by
  unfold islandQ; positivity

structure IslandBalanceSol (M : ℝ) where
  a : ℝ
  c : ℝ
  V4 : ℝ
  V3 : ℝ
  V2 : ℝ
  eq_a : (3 * M + 1) * a = M * (a + c + 1 / 3)
  eq_c : (3 * M + 1) * c = 1 + M * (1 / 3 + 2 * a)
  eq_V4 : (4 * M + 6) * V4 = 4 * M * V3 + 2
  eq_V3 : (4 * M + 3) * V3 = 3 * M * V2 + M * V4 + 3 * a
  eq_V2 : (4 * M + 2) * V2 = 4 * M * V3 + 2 * c

def IslandBalanceSol.stationary {M : ℝ} (s : IslandBalanceSol M) : ℝ :=
  (s.V4 + 4 * s.V3 + 6 * s.V2 + 4 * s.V3 + s.V4) / 16

def islandBalanceCanonical {M : ℝ} (hM : 0 < M) : IslandBalanceSol M where
  a := 4 * M / (3 * (4 * M + 1))
  c := (4 * M + 3) / (3 * (4 * M + 1))
  V4 := 1 / 3 - 2 * M / (3 * islandQ M)
  V3 := 1 / 3 - (2 * M + 3) / (3 * islandQ M)
  V2 := 1 / 3 + 2 * (M + 1) / islandQ M
  eq_a := by
    have h1 : (4 * M + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]; ring
  eq_c := by
    have h1 : (4 * M + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]; ring
  eq_V4 := by
    have hQ : islandQ M ≠ 0 := ne_of_gt (islandQ_pos hM)
    unfold islandQ at hQ ⊢
    field_simp [hQ]; ring
  eq_V3 := by
    have h1 : (4 * M + 1 : ℝ) ≠ 0 := by linarith
    have h2 : (8 * M ^ 2 + 12 * M + 3 : ℝ) ≠ 0 := by nlinarith
    unfold islandQ
    field_simp [h1, h2]; ring
  eq_V2 := by
    have h1 : (4 * M + 1 : ℝ) ≠ 0 := by linarith
    have h2 : (8 * M ^ 2 + 12 * M + 3 : ℝ) ≠ 0 := by nlinarith
    unfold islandQ
    field_simp [h1, h2]; ring

theorem island_balance_unique {M : ℝ} (hM : 0 < M) (s : IslandBalanceSol M) :
    s.a = 4 * M / (3 * (4 * M + 1)) ∧
    s.c = (4 * M + 3) / (3 * (4 * M + 1)) ∧
    s.V4 = 1 / 3 - 2 * M / (3 * islandQ M) ∧
    s.V3 = 1 / 3 - (2 * M + 3) / (3 * islandQ M) ∧
    s.V2 = 1 / 3 + 2 * (M + 1) / islandQ M := by
  have h4M1 : (4 * M + 1 : ℝ) ≠ 0 := by linarith
  have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith
  have hQ2 : (8 * M ^ 2 + 12 * M + 3 : ℝ) ≠ 0 := by nlinarith
  have h4M6 : (4 * M + 6 : ℝ) ≠ 0 := by linarith
  have h4M2 : (4 * M + 2 : ℝ) ≠ 0 := by linarith
  have ha : s.a = 4 * M / (3 * (4 * M + 1)) := by
    have hdet : (4 * M + 1) * (M + 1) * (3 * s.a) = 4 * M * (M + 1) := by
      have h1 := s.eq_a
      have h2 := s.eq_c
      nlinarith
    have h3a : 3 * (4 * M + 1) * s.a = 4 * M := by
      have hmul : (M + 1) * (3 * (4 * M + 1) * s.a - 4 * M) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hM1]
    field_simp [h4M1]; linarith
  have hc : s.c = (4 * M + 3) / (3 * (4 * M + 1)) := by
    have h2 := s.eq_c
    rw [ha] at h2
    have h3M1 : (3 * M + 1 : ℝ) ≠ 0 := by linarith
    have h3c : 3 * (4 * M + 1) * (3 * M + 1) * s.c = (3 * M + 1) * (4 * M + 3) := by
      field_simp [h4M1] at h2
      linarith
    have hfac : (3 * M + 1) * (3 * (4 * M + 1) * s.c - (4 * M + 3)) = 0 := by linarith
    have hzero := (mul_eq_zero.mp hfac).resolve_left h3M1
    field_simp [h4M1]; linarith
  have hV3 : s.V3 = 1 / 3 - (2 * M + 3) / (3 * islandQ M) := by
    have e4 := s.eq_V4
    have e3 := s.eq_V3
    have e2 := s.eq_V2
    rw [ha] at e3
    rw [hc] at e2
    have hV4_expr : s.V4 = (4 * M * s.V3 + 2) / (4 * M + 6) := by
      field_simp [h4M6]; linarith
    have hV2_expr :
        s.V2 = (4 * M * s.V3 + 2 * ((4 * M + 3) / (3 * (4 * M + 1)))) / (4 * M + 2) := by
      field_simp [h4M1] at e2
      field_simp [h4M2, h4M1]
      linarith
    rw [hV4_expr, hV2_expr] at e3
    unfold islandQ
    field_simp [h4M1, hQ2, h4M6, h4M2] at e3 ⊢
    nlinarith
  have hV4 : s.V4 = 1 / 3 - 2 * M / (3 * islandQ M) := by
    have e4 := s.eq_V4
    rw [hV3] at e4
    unfold islandQ at e4 ⊢
    field_simp [h4M1, hQ2, h4M6] at e4 ⊢
    nlinarith
  have hV2 : s.V2 = 1 / 3 + 2 * (M + 1) / islandQ M := by
    have e2 := s.eq_V2
    rw [hV3, hc] at e2
    unfold islandQ at e2 ⊢
    field_simp [h4M1, hQ2, h4M2] at e2 ⊢
    nlinarith
  exact ⟨ha, hc, hV4, hV3, hV2⟩

theorem symmetric_island_pbal_one_deme {M : ℝ} (hM : 0 < M) (s : IslandBalanceSol M) :
    s.V4 - 1 / 3 = -(2 * M) / (3 * islandQ M) ∧ s.V4 < 1 / 3 := by
  have hV4 := (island_balance_unique hM s).2.2.1
  have hdiff : s.V4 - 1 / 3 = -(2 * M) / (3 * islandQ M) := by
    rw [hV4]; ring
  refine ⟨hdiff, ?_⟩
  have hQ : 0 < islandQ M := islandQ_pos hM
  have hneg : -(2 * M) / (3 * islandQ M) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

theorem symmetric_island_pbal_stationary {M : ℝ} (hM : 0 < M) (s : IslandBalanceSol M) :
    s.stationary - 1 / 3 = (4 * M + 3) / (12 * islandQ M) ∧ 1 / 3 < s.stationary := by
  rcases island_balance_unique hM s with ⟨_, _, hV4, hV3, hV2⟩
  have hQ : islandQ M ≠ 0 := ne_of_gt (islandQ_pos hM)
  have hdiff : s.stationary - 1 / 3 = (4 * M + 3) / (12 * islandQ M) := by
    unfold IslandBalanceSol.stationary
    rw [hV4, hV3, hV2]
    field_simp [hQ]
    ring
  refine ⟨hdiff, ?_⟩
  have hQpos : 0 < islandQ M := islandQ_pos hM
  have hpos : 0 < (4 * M + 3) / (12 * islandQ M) := by positivity
  linarith

theorem symmetric_island_pbal_ne_one_third {M : ℝ} (hM : 0 < M) (s : IslandBalanceSol M) :
    s.V4 ≠ 1 / 3 ∧ s.stationary ≠ 1 / 3 := by
  exact ⟨ne_of_lt (symmetric_island_pbal_one_deme hM s).2,
    ne_of_gt (symmetric_island_pbal_stationary hM s).2⟩

structure SeedBankBalanceSol where
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  d0 : ℝ
  d1 : ℝ
  d2 : ℝ
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  eq_a0 : 3 * a0 = d0 + 2 * a1
  eq_a1 : 4 * a1 = d1 + a0 + a2
  eq_a2 : 6 * a2 = d2 + 2 * a1 + 1
  eq_d0 : 3 * d0 = a0 + 2 * d1
  eq_d1 : 3 * d1 = a1 + d0 + d2
  eq_d2 : 4 * d2 = a2 + 2 * d1 + 1
  eq_x0 : 4 * x0 = 4 * x1
  eq_x1 : 4 * x1 = x0 + 3 * x2
  eq_x2 : 5 * x2 = 2 * x1 + 2 * x3 + a0
  eq_x3 : 7 * x3 = 3 * x2 + x4 + 3 * a1
  eq_x4 : 10 * x4 = 4 * x3 + 6 * a2

def SeedBankBalanceSol.stationary (s : SeedBankBalanceSol) : ℝ :=
  (s.x0 + 4 * s.x1 + 6 * s.x2 + 4 * s.x3 + s.x4) / 16

def seedBankBalanceCanonical : SeedBankBalanceSol where
  a0 := 3 / 11
  a1 := 8 / 33
  a2 := 1 / 3
  d0 := 1 / 3
  d1 := 4 / 11
  d2 := 17 / 33
  x0 := 67 / 253
  x1 := 67 / 253
  x2 := 67 / 253
  x3 := 6 / 23
  x4 := 7 / 23
  eq_a0 := by norm_num
  eq_a1 := by norm_num
  eq_a2 := by norm_num
  eq_d0 := by norm_num
  eq_d1 := by norm_num
  eq_d2 := by norm_num
  eq_x0 := by norm_num
  eq_x1 := by norm_num
  eq_x2 := by norm_num
  eq_x3 := by norm_num
  eq_x4 := by norm_num

theorem seed_bank_balance_unique (s : SeedBankBalanceSol) :
    s.a0 = 3 / 11 ∧ s.a1 = 8 / 33 ∧ s.a2 = 1 / 3 ∧
    s.d0 = 1 / 3 ∧ s.d1 = 4 / 11 ∧ s.d2 = 17 / 33 ∧
    s.x0 = 67 / 253 ∧ s.x1 = 67 / 253 ∧ s.x2 = 67 / 253 ∧
    s.x3 = 6 / 23 ∧ s.x4 = 7 / 23 := by
  have ea0 := s.eq_a0; have ea1 := s.eq_a1; have ea2 := s.eq_a2
  have ed0 := s.eq_d0; have ed1 := s.eq_d1; have ed2 := s.eq_d2
  have ex0 := s.eq_x0; have ex1 := s.eq_x1; have ex2 := s.eq_x2
  have ex3 := s.eq_x3; have ex4 := s.eq_x4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem seed_bank_pbal_active (s : SeedBankBalanceSol) :
    s.x4 = 7 / 23 :=
  (seed_bank_balance_unique s).2.2.2.2.2.2.2.2.2.2

theorem seed_bank_pbal_stationary (s : SeedBankBalanceSol) :
    s.stationary = 49 / 184 := by
  rcases seed_bank_balance_unique s with
    ⟨_, _, _, _, _, _, hx0, hx1, hx2, hx3, hx4⟩
  unfold SeedBankBalanceSol.stationary
  rw [hx0, hx1, hx2, hx3, hx4]
  norm_num

theorem seed_bank_pbal_ne_one_third (s : SeedBankBalanceSol) :
    s.x4 ≠ 1 / 3 ∧ s.stationary ≠ 1 / 3 := by
  rw [seed_bank_pbal_active s, seed_bank_pbal_stationary s]
  norm_num

def twoAlleleDiffProb (μ t : ℝ) : ℝ :=
  (1 - Real.exp (-4 * μ * t)) / 2

def kAlleleDiffProb (K : ℕ) (r t : ℝ) : ℝ :=
  (1 - 1 / (K : ℝ)) * (1 - Real.exp (-2 * (K : ℝ) * r * t))

lemma kAlleleDiffProb_two (μ t : ℝ) :
    kAlleleDiffProb 2 μ t = twoAlleleDiffProb μ t := by
  unfold kAlleleDiffProb twoAlleleDiffProb
  norm_num
  ring_nf

lemma kAlleleDiffProb_bounds {K : ℕ} (hK : 1 ≤ K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ kAlleleDiffProb K r t ∧ kAlleleDiffProb K r t ≤ 1 - 1 / (K : ℝ) := by
  unfold kAlleleDiffProb
  have hKpos : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hfac : 0 ≤ 1 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ hKpos (by linarith)
    linarith
  have hexp_arg : -2 * (K : ℝ) * r * t ≤ 0 := by
    have hnn : 0 ≤ 2 * (K : ℝ) * r * t := by positivity
    linarith
  have hexp_le : Real.exp (-2 * (K : ℝ) * r * t) ≤ 1 := Real.exp_le_one_iff.mpr hexp_arg
  have hexp_pos : 0 < Real.exp (-2 * (K : ℝ) * r * t) := Real.exp_pos _
  constructor
  · exact mul_nonneg hfac (sub_nonneg.mpr hexp_le)
  · nlinarith

lemma twoAlleleDiffProb_bounds {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    0 ≤ twoAlleleDiffProb μ t ∧ twoAlleleDiffProb μ t ≤ 1 / 2 := by
  rw [← kAlleleDiffProb_two]
  have h := kAlleleDiffProb_bounds (K := 2) (by omega) hμ ht
  norm_num at h
  exact h

def condAlleleDiffProb {ι : Type*} (B : Finset ι) (w t : ι → ℝ) (pDiff : ℝ → ℝ) : ℝ :=
  (∑ k ∈ B, w k * pDiff (t k)) / (∑ k ∈ B, w k)

theorem neutral_kAllele_diff_prob_le {ι : Type*} (B : Finset ι) (w t : ι → ℝ)
    {K : ℕ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ k ∈ B, 0 ≤ w k) (ht : ∀ k ∈ B, 0 ≤ t k) (hB : 0 < ∑ k ∈ B, w k) :
    0 ≤ condAlleleDiffProb B w t (kAlleleDiffProb K r) ∧
    condAlleleDiffProb B w t (kAlleleDiffProb K r) ≤ 1 - 1 / (K : ℝ) := by
  unfold condAlleleDiffProb
  constructor
  · apply div_nonneg _ hB.le
    refine sum_nonneg fun k hk => ?_
    exact mul_nonneg (hw k hk) (kAlleleDiffProb_bounds hK hr (ht k hk)).1
  · rw [div_le_iff₀ hB]
    calc
      ∑ k ∈ B, w k * kAlleleDiffProb K r (t k)
        ≤ ∑ k ∈ B, w k * (1 - 1 / (K : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (kAlleleDiffProb_bounds hK hr (ht k hk)).2 (hw k hk)
      _ = (1 - 1 / (K : ℝ)) * ∑ k ∈ B, w k := by
          rw [← sum_mul, mul_comm]

theorem neutral_twoAllele_diff_prob_le_half {ι : Type*} (B : Finset ι) (w t : ι → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hw : ∀ k ∈ B, 0 ≤ w k) (ht : ∀ k ∈ B, 0 ≤ t k) (hB : 0 < ∑ k ∈ B, w k) :
    0 ≤ condAlleleDiffProb B w t (twoAlleleDiffProb μ) ∧
    condAlleleDiffProb B w t (twoAlleleDiffProb μ) ≤ 1 / 2 := by
  have h := neutral_kAllele_diff_prob_le B w t (K := 2) (by omega) hμ hw ht hB
  have heq : condAlleleDiffProb B w t (kAlleleDiffProb 2 μ) =
      condAlleleDiffProb B w t (twoAlleleDiffProb μ) := by
    unfold condAlleleDiffProb
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [kAlleleDiffProb_two]
  rw [heq] at h
  norm_num at h
  exact h

def neutralHazard (S f : ℝ → ℝ) (t : ℝ) : ℝ := f t / S t

def neutralSize (S f : ℝ → ℝ) (t : ℝ) : ℝ := S t / f t

theorem hazard_matched_neutral_pair_time {S f : ℝ → ℝ} {t : ℝ}
    (hS : 0 < S t) (hf : 0 < f t) (hderiv : HasDerivAt S (-f t) t) :
    0 < neutralHazard S f t ∧
    0 < neutralSize S f t ∧
    neutralHazard S f t * neutralSize S f t = 1 ∧
    HasDerivAt (fun u => Real.log (S u)) (-neutralHazard S f t) t ∧
    f t = neutralHazard S f t * S t := by
  have hS0 : S t ≠ 0 := ne_of_gt hS
  have hf0 : f t ≠ 0 := ne_of_gt hf
  refine ⟨div_pos hf hS, div_pos hS hf, ?_, ?_, ?_⟩
  · unfold neutralHazard neutralSize
    field_simp [hS0, hf0]
  · have hlog := hderiv.log hS0
    have heq : -f t / S t = -neutralHazard S f t := by
      unfold neutralHazard; ring
    rwa [heq] at hlog
  · unfold neutralHazard
    exact (div_mul_cancel₀ (f t) hS0).symm

theorem hazard_matched_survival_eq_exp {S f H : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hS0 : S 0 = 1) (hH0 : H 0 = 0)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 < S u)
    (hS : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt S (-f u) u)
    (hH : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt H (neutralHazard S f u) u) :
    S T = Real.exp (-H T) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp [hS0, hH0]
  let g : ℝ → ℝ := fun u => S u * Real.exp (H u)
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt g 0 u := by
    intro u hu
    have hd := (hS u hu).mul ((hH u hu).exp)
    have hzero : -f u * Real.exp (H u) + S u * (Real.exp (H u) * neutralHazard S f u) = 0 := by
      unfold neutralHazard
      have hSu : S u ≠ 0 := ne_of_gt (hpos u hu)
      field_simp [hSu]
      ring
    rwa [hzero] at hd
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun u hu =>
    (hg_deriv u hu).continuousAt.continuousWithinAt
  have hg_diff : ∀ u ∈ Set.Ioo (0 : ℝ) T, HasDerivAt g 0 u := fun u hu =>
    hg_deriv u (Set.Ioo_subset_Icc_self hu)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hTpos hg_cont hg_diff
  have hg_eq : g T = g 0 := by
    have hT0 : (T - 0 : ℝ) ≠ 0 := by linarith
    have := (div_eq_zero_iff.mp hslope.symm).resolve_right hT0
    linarith
  have hg0 : g 0 = 1 := by simp [g, hS0, hH0]
  have hgT : S T * Real.exp (H T) = 1 := by simpa [g, hg0] using hg_eq
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left hgT

end Rhone.Statistics.SelectionInference.TwoTimeTests
