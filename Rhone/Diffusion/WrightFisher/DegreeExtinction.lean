/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeExtinctionWeight
public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualSemigroup

/-! # Uniform exponential extinction for the ancestral degree semigroup -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Rhone.MarkovChain

variable (b a : ℝ) (hb : 0 < b) (ha : 0 < a)

local notation "V" => wfDegreeExtinctionWeight b a
local notation "δ" => wfDegreeExtinctionIncrement b a
local notation "c" => wfDegreeExtinctionRate b a
local notation "P" => wfUnboundedTransition b a hb.le ha.le
local notation "cap" => wfCapExpectation b a 0 hb.le ha.le le_rfl

def wfDegreeLive : ℕ → ℝ := fun n => if n = 0 then 0 else 1

include hb ha in
theorem wfTruncatedDualMatrix_extinction_drift (K : ℕ) (i : wfTruncatedDualState K) :
    (∑ j, wfTruncatedDualMatrix b a 0 K i j * wfCapPayoff K V j) ≤
      (-c) * wfCapPayoff K V i := by
  cases i with
  | none => simp [wfTruncatedDualMatrix, wfCapPayoff]
  | some i =>
    rw [wfTruncatedDualMatrix_apply]
    simp only [wfCapPayoff, mul_zero, zero_div, zero_mul, add_zero]
    by_cases hi : i.val = 0
    · simp [hi, wfMomentRate]
    · let n := i.val - 1
      have hni : n + 1 = i.val := by dsimp [n]; omega
      have hDown : wfCapPayoff K V (wfTruncatedDualDown i) - V i.val = -δ n := by
        change V n - V i.val = _
        rw [← hni, wfDegreeExtinctionWeight_succ]
        ring
      have hUp : wfCapPayoff K V (wfTruncatedDualUp i) - V i.val ≤ δ (n + 1) := by
        unfold wfTruncatedDualUp
        split
        · change V (i.val + 1) - V i.val ≤ _
          rw [wfDegreeExtinctionWeight_succ, hni]
          linarith
        · change 0 - V i.val ≤ _
          exact (sub_nonpos.mpr (wfDegreeExtinctionWeight_nonneg b a hb ha _)).trans
            (wfDegreeExtinctionIncrement_nonneg b a hb ha _)
      have hDrift := wfDegreeExtinctionIncrement_drift b a hb ha n
      have hLower := wfDegreeExtinctionIncrement_death_lower b a hb ha n
      change wfDualDeathRate a i.val * (wfCapPayoff K V (wfTruncatedDualDown i) - V i.val) +
        b * (i.val : ℝ) * (wfCapPayoff K V (wfTruncatedDualUp i) - V i.val) ≤ _
      rw [hDown]
      calc
        _ ≤ wfDualDeathRate a i.val * (-δ n) + b * (i.val : ℝ) * δ (n + 1) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left hUp (mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) i.val))) _
        _ ≤ -c := by
          rw [← hni]
          linarith
        _ ≤ _ := by
          simpa only [mul_one] using mul_le_mul_of_nonpos_left
            (wfDegreeExtinctionWeight_le_one b a hb ha i.val)
            (neg_nonpos.mpr (wfDegreeExtinctionRate_pos b a hb ha).le)

theorem wfCapExpectation_extinctionWeight_le (K n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cap K V n t ≤ Real.exp (-c * t) * V n := by
  by_cases hn : n ≤ K
  · let i : Fin (K + 1) := ⟨n, by omega⟩
    let R := wfTruncatedDualChain b a 0 hb.le ha.le le_rfl K
    change cap K V i.val t ≤ _
    rw [wfCapExpectation_of_le]
    exact rateChain_semigroup_weight_le R (wfCapPayoff K V) (-c)
      (fun j => by cases j <;> simp [wfCapPayoff, wfDegreeExtinctionWeight_nonneg b a hb ha])
      (wfTruncatedDualMatrix_extinction_drift b a hb ha K) ht (some i)
  · rw [wfCapExpectation, dite_eq_right hn]
    exact mul_nonneg (Real.exp_pos _).le (wfDegreeExtinctionWeight_nonneg b a hb ha n)

theorem wfCapExpectation_degreeLive_le (K n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cap K wfDegreeLive n t ≤ 2 * (Real.exp (-c * t) * V n) := by
  have h : cap K wfDegreeLive n t ≤ 2 * cap K V n t := by
    by_cases hn : n ≤ K
    · let i : Fin (K + 1) := ⟨n, by omega⟩
      let R := wfTruncatedDualChain b a 0 hb.le ha.le le_rfl K
      change cap K wfDegreeLive i.val t ≤ 2 * cap K V i.val t
      rw [wfCapExpectation_of_le, wfCapExpectation_of_le]
      change (∑ j, R.semigroup t (some i) j * wfCapPayoff K wfDegreeLive j) ≤
        2 * ∑ j, R.semigroup t (some i) j * wfCapPayoff K V j
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (R.semigroup_nonneg ht _ _)
      cases j with
      | none => simp [wfCapPayoff]
      | some j =>
        by_cases hj : j.val = 0
        · simp [wfCapPayoff, wfDegreeLive, hj]
        · simp only [wfCapPayoff, wfDegreeLive, hj, ite_false]
          linarith [wfDegreeExtinctionWeight_lower b a hb ha j.val (Nat.pos_of_ne_zero hj)]
    · simp [wfCapExpectation, hn]
  exact h.trans (mul_le_mul_of_nonneg_left
    (wfCapExpectation_extinctionWeight_le b a hb ha K n ht) (by norm_num))

theorem wfUnboundedExpectation_degreeLive_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wfUnboundedExpectation b a 0 hb.le ha.le le_rfl wfDegreeLive n t ≤
      2 * (Real.exp (-c * t) * V n) := by
  exact le_of_tendsto (tendsto_wfCapExpectation b a 0 hb.le ha.le le_rfl
    wfDegreeLive zero_le_one (fun j => by unfold wfDegreeLive; split <;> norm_num) n ht)
    (Eventually.of_forall fun K => wfCapExpectation_degreeLive_le b a hb ha K n ht)

theorem wfUnboundedExpectation_degreeLive_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wfUnboundedExpectation b a 0 hb.le ha.le le_rfl wfDegreeLive n t = 1 - P t n 0 := by
  have h := (hasSum_wfUnboundedTransition b a hb.le ha.le n ht).sub
    (hasSum_ite_eq (0 : ℕ) (P t n 0))
  have hS : HasSum (fun j => P t n j * wfDegreeLive j) (1 - P t n 0) := by
    refine h.congr_fun fun j => ?_
    by_cases hj : j = 0 <;> simp [wfDegreeLive, hj]
  exact (hasSum_wfUnboundedTransition_mul b a hb.le ha.le wfDegreeLive zero_le_one
    (fun j => by unfold wfDegreeLive; split <;> norm_num) n ht).unique hS

theorem wfUnboundedTransition_degree_extinction_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 - P t n 0 ≤ 2 * Real.exp (-c * t) := by
  rw [← wfUnboundedExpectation_degreeLive_eq b a hb ha n ht]
  exact (wfUnboundedExpectation_degreeLive_le b a hb ha n ht).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (wfDegreeExtinctionWeight_le_one b a hb ha n) (Real.exp_pos _).le).trans_eq (mul_one _))
      (by norm_num))

end Rhone.Diffusion
