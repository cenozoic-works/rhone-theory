/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Adv
public import Rhone.Probability.FiniteDivergence.Gibbs
public import Rhone.Probability.FiniteDivergence.LeCam
public import Rhone.Probability.FiniteDivergence.Pinsker
public import Rhone.Probability.FiniteDivergence.Tensorisation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sample sizes for testing one finite law against another from independent draws

Source: tsybakov2009, ch. 2. -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α : Type*} [Fintype α]

theorem bc_nonneg (q p : FiniteLaw α) : 0 ≤ bc q p :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem bc_le_one (q p : FiniteLaw α) : bc q p ≤ 1 := by
  have h : ∀ x, Real.sqrt (q.mass x * p.mass x) ≤ (q.mass x + p.mass x) / 2 := by
    intro x
    have hq := q.nonneg x
    have hp := p.nonneg x
    calc Real.sqrt (q.mass x * p.mass x) ≤ Real.sqrt (((q.mass x + p.mass x) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q.mass x - p.mass x)])
      _ = (q.mass x + p.mass x) / 2 := Real.sqrt_sq (by linarith)
  calc bc q p = ∑ x, Real.sqrt (q.mass x * p.mass x) := rfl
    _ ≤ ∑ x, (q.mass x + p.mass x) / 2 := Finset.sum_le_sum fun x _ => h x
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, q.total, p.total]; norm_num

theorem absCont_prodN {q p : FiniteLaw α} (hac : AbsCont q p) (N : ℕ) :
    AbsCont (prodN q N) (prodN p N) := by
  intro v hv
  have hv' : (∏ i, p.mass (v i)) = 0 := hv
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hv'
  change (∏ i, q.mass (v i)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hac (v i) hi)

theorem tv_prodN_sq_le (q p : FiniteLaw α) (N : ℕ) :
    tv (prodN q N) (prodN p N) ^ 2 ≤ 1 - bc q p ^ (2 * N) := by
  have ht := le_cam (prodN q N) (prodN p N)
  rw [bc_prodN, ← pow_mul, mul_comm N 2] at ht
  have htv : 0 ≤ tv (prodN q N) (prodN p N) := by
    unfold tv
    have : 0 ≤ ∑ x, |(prodN q N).mass x - (prodN p N).mass x| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hnn : 0 ≤ 1 - bc q p ^ (2 * N) := by
    have := pow_le_one₀ (bc_nonneg q p) (bc_le_one q p) (n := 2 * N)
    linarith
  calc tv (prodN q N) (prodN p N) ^ 2 ≤ Real.sqrt (1 - bc q p ^ (2 * N)) ^ 2 :=
        pow_le_pow_left₀ htv ht 2
    _ = 1 - bc q p ^ (2 * N) := Real.sq_sqrt hnn

theorem adv_prodN_sq_le (q p : FiniteLaw α) (N : ℕ) (φ : (Fin N → α) → ℝ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ adv φ (prodN q N) (prodN p N)) :
    δ ^ 2 ≤ 1 - bc q p ^ (2 * N) :=
  (pow_le_pow_left₀ hδ (hadv.trans (adv_le_tv _ _ φ h0 h1)) 2).trans (tv_prodN_sq_le q p N)

theorem sample_size_necessary_bc (q p : FiniteLaw α) (N : ℕ) (φ : (Fin N → α) → ℝ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hb0 : 0 < bc q p) (hb1 : bc q p < 1)
    (hadv : δ ≤ adv φ (prodN q N) (prodN p N)) :
    Real.log (1 / (1 - δ ^ 2)) / (2 * Real.log (1 / bc q p)) ≤ N := by
  have hsq := adv_prodN_sq_le q p N φ h0 h1 hδ0 hadv
  have hle : bc q p ^ (2 * N) ≤ 1 - δ ^ 2 := by linarith
  have hlog := Real.log_le_log (pow_pos hb0 _) hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hneg : Real.log (bc q p) < 0 := Real.log_neg hb0 hb1
  rw [one_div, Real.log_inv, one_div, Real.log_inv, div_le_iff₀ (by linarith)]
  nlinarith

theorem adv_prodN_sq_le_kl (q p : FiniteLaw α) (hac : AbsCont q p) (N : ℕ)
    (φ : (Fin N → α) → ℝ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ adv φ (prodN q N) (prodN p N)) :
    δ ^ 2 ≤ 1 - Real.exp (-(N * kl q p)) := by
  have ht := hadv.trans ((adv_le_tv _ _ φ h0 h1).trans
    (bretagnolle_huber _ _ (absCont_prodN hac N)))
  rw [kl_prodN q p N hac] at ht
  have hnn : 0 ≤ 1 - Real.exp (-(N * kl q p)) := by
    have hk : 0 ≤ (N : ℝ) * kl q p := mul_nonneg (Nat.cast_nonneg N) (gibbs q p hac)
    have : Real.exp (-(N * kl q p)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  calc δ ^ 2 ≤ Real.sqrt (1 - Real.exp (-(N * kl q p))) ^ 2 := pow_le_pow_left₀ hδ ht 2
    _ = 1 - Real.exp (-(N * kl q p)) := Real.sq_sqrt hnn

theorem sample_size_necessary_kl (q p : FiniteLaw α) (hac : AbsCont q p) (hk : 0 < kl q p)
    (N : ℕ) (φ : (Fin N → α) → ℝ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hadv : δ ≤ adv φ (prodN q N) (prodN p N)) :
    Real.log (1 / (1 - δ ^ 2)) / kl q p ≤ N := by
  have hsq := adv_prodN_sq_le_kl q p hac N φ h0 h1 hδ0 hadv
  have hle : Real.exp (-(N * kl q p)) ≤ 1 - δ ^ 2 := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  rw [one_div, Real.log_inv, div_le_iff₀ hk]
  linarith

theorem npDetector_nonneg (q p : FiniteLaw α) (x : α) : 0 ≤ npDetector q p x := by
  unfold npDetector
  split_ifs <;> norm_num

theorem npDetector_le_one (q p : FiniteLaw α) (x : α) : npDetector q p x ≤ 1 := by
  unfold npDetector
  split_ifs <;> norm_num

theorem adv_npDetector_prodN_ge (q p : FiniteLaw α) (N : ℕ) :
    1 - bc q p ^ N ≤ adv (npDetector (prodN q N) (prodN p N)) (prodN q N) (prodN p N) := by
  rw [adv_npDetector]
  exact tv_prodN_ge q p N

theorem sample_size_sufficient_bc (q p : FiniteLaw α) (N : ℕ) {δ : ℝ} (hδ1 : δ < 1)
    (hb0 : 0 < bc q p) (hb1 : bc q p < 1)
    (hN : Real.log (1 / (1 - δ)) / Real.log (1 / bc q p) ≤ N) :
    δ ≤ adv (npDetector (prodN q N) (prodN p N)) (prodN q N) (prodN p N) := by
  have hneg : Real.log (bc q p) < 0 := Real.log_neg hb0 hb1
  rw [one_div, Real.log_inv, one_div, Real.log_inv, div_le_iff₀ (by linarith)] at hN
  have hlog : Real.log (bc q p ^ N) ≤ Real.log (1 - δ) := by
    rw [Real.log_pow]
    linarith
  have hpow : bc q p ^ N ≤ 1 - δ :=
    (Real.log_le_log_iff (pow_pos hb0 N) (by linarith)).mp hlog
  have h := adv_npDetector_prodN_ge q p N
  linarith

theorem neg_log_one_sub_ratio_strict {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    t * -Real.log (1 - s) < s * -Real.log (1 - t) := by
  have ht0 : 0 < t := hs.trans hst
  have htne : t ≠ 0 := ht0.ne'
  have hm1 : (1 - t) ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  have hm2 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; norm_num
  have hne : (1 - t) ≠ 1 := by linarith
  have ha : 0 < s / t := div_pos hs ht0
  have hb : 0 < 1 - s / t := by rw [sub_pos, div_lt_one ht0]; exact hst
  have key := strictConcaveOn_log_Ioi.2 hm1 hm2 hne ha hb (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at key
  have harg : s / t * (1 - t) + (1 - s / t) * 1 = 1 - s := by field_simp; ring
  rw [harg] at key
  have hmul := mul_lt_mul_of_pos_left key ht0
  have hsimp : t * (s / t * Real.log (1 - t)) = s * Real.log (1 - t) := by field_simp
  rw [hsimp] at hmul
  linarith

theorem neg_log_one_sub_ratio_le_iff {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hy1 : y < 1) :
    x * -Real.log (1 - y) ≤ y * -Real.log (1 - x) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hlt
    have := neg_log_one_sub_ratio_strict hx0 (not_le.mp hlt) hy1
    linarith
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · exact (neg_log_one_sub_ratio_strict hy0 hlt hx1).le
    · rw [heq]

theorem hellinger_threshold_le_log_threshold_iff {b δ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 / (2 * (1 - b)) ≤ Real.log (1 / (1 - δ ^ 2)) / (2 * Real.log (1 / b)) ↔
      1 - b ≤ δ ^ 2 := by
  have hneg : Real.log b < 0 := Real.log_neg hb0 hb1
  have hx0 : 0 < δ ^ 2 := by positivity
  have hx1 : δ ^ 2 < 1 := by nlinarith
  have key := neg_log_one_sub_ratio_le_iff hx0 hx1 (y := 1 - b) (by linarith) (by linarith)
  rw [sub_sub_cancel] at key
  rw [one_div, Real.log_inv, one_div, Real.log_inv,
    div_le_div_iff₀ (by linarith) (by linarith), ← key]
  constructor <;> intro h <;> linarith

theorem hellinger_threshold_le_of_log_threshold_le {b δ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ)
    (hN : Real.log (1 / (1 - δ ^ 2)) / (2 * Real.log (1 / b)) ≤ N) :
    δ ^ 2 / (2 * (1 - b)) ≤ N := by
  rcases le_or_gt (1 - b) (δ ^ 2) with h | h
  · exact ((hellinger_threshold_le_log_threshold_iff hb0 hb1 hδ0 hδ1).mpr h).trans hN
  · have hx1 : δ ^ 2 < 1 := by nlinarith
    have hnum : 0 < Real.log (1 / (1 - δ ^ 2)) := by
      apply Real.log_pos
      rw [one_lt_div (by linarith)]
      have : 0 < δ ^ 2 := by positivity
      linarith
    have hden : 0 < 2 * Real.log (1 / b) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_neg hb0 hb1]
    have hNpos : (0 : ℝ) < N := (div_pos hnum hden).trans_le hN
    have hN1 : (1 : ℝ) ≤ N := by
      have : 0 < N := by exact_mod_cast hNpos
      have h1 : 1 ≤ N := by omega
      exact_mod_cast h1
    have hhalf : δ ^ 2 / (2 * (1 - b)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

end Rhone.Probability.FiniteDivergence
