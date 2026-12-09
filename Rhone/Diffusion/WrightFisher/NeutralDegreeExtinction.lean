/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeExtinction
public import Rhone.MarkovChain.PerronFrobenius.SemigroupEigenpayoff

/-! # Sharp neutral ancestral degree extinction by an exact eigenpayoff -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Rhone.MarkovChain

noncomputable def wfNeutralDegreeExtinctionPayoff (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + a)

variable (a : ℝ) (ha : 0 < a)

local notation "V" => wfNeutralDegreeExtinctionPayoff a
local notation "P" => wfUnboundedTransition 0 a le_rfl ha.le

@[simp]
theorem wfNeutralDegreeExtinctionPayoff_zero : V 0 = 0 := by
  simp [wfNeutralDegreeExtinctionPayoff]

include ha in
theorem wfNeutralDegreeExtinctionPayoff_nonneg (n : ℕ) : 0 ≤ V n := by
  unfold wfNeutralDegreeExtinctionPayoff
  positivity

include ha in
theorem wfNeutralDegreeExtinctionPayoff_le_live (n : ℕ) : V n ≤ wfDegreeLive n := by
  by_cases hn : n = 0
  · simp [hn, wfDegreeLive]
  · rw [wfDegreeLive, ite_eq_right hn, wfNeutralDegreeExtinctionPayoff]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right ha.le)

include ha in
theorem wfDegreeLive_le_neutralPayoff (n : ℕ) : wfDegreeLive n ≤ (1 + a) * V n := by
  by_cases hn : n = 0
  · simp [hn, wfDegreeLive]
  · rw [wfDegreeLive, ite_eq_right hn, wfNeutralDegreeExtinctionPayoff, mul_div_assoc']
    apply (le_div_iff₀ (by positivity)).mpr
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') ha.le]

include ha in
theorem wfNeutralDegreeExtinctionPayoff_eigen (n : ℕ) :
    wfDualDeathRate a n * (V (n - 1) - V n) = (-a / 2) * V n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [wfDualDeathRate, wfMomentRate, wfNeutralDegreeExtinctionPayoff, Nat.succ_sub_one,
      Nat.cast_succ, add_sub_cancel_right]
    field_simp
    ring

include ha in
theorem wfTruncatedDualMatrix_neutral_extinction_eigen (K : ℕ) (i : wfTruncatedDualState K) :
    (∑ j, wfTruncatedDualMatrix 0 a 0 K i j * wfCapPayoff K V j) =
      (-a / 2) * wfCapPayoff K V i := by
  cases i with
  | none => simp [wfTruncatedDualMatrix, wfCapPayoff]
  | some i =>
    rw [wfTruncatedDualMatrix_apply]
    simpa only [wfCapPayoff, wfTruncatedDualDown, mul_zero, zero_mul, zero_div, add_zero,
      wfDualDeathRate] using wfNeutralDegreeExtinctionPayoff_eigen a ha i.val

theorem wfCapExpectation_neutral_extinction_eigen (K n : ℕ) (hn : n ≤ K) (t : ℝ) :
    wfCapExpectation 0 a 0 le_rfl ha.le le_rfl K V n t = Real.exp ((-a / 2) * t) * V n := by
  let R := wfTruncatedDualChain 0 a 0 le_rfl ha.le le_rfl K
  let i : Fin (K + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  exact (wfCapExpectation_of_le 0 a 0 le_rfl ha.le le_rfl K V i t).trans
    (R.semigroup_eigenpayoff (wfCapPayoff K V) (-a / 2)
      (wfTruncatedDualMatrix_neutral_extinction_eigen a ha K) t (some i))

theorem wfUnboundedExpectation_neutral_extinction_eigen (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wfUnboundedExpectation 0 a 0 le_rfl ha.le le_rfl V n t =
      Real.exp ((-a / 2) * t) * V n := by
  have hN (j : ℕ) : |V j| ≤ 1 := by
    rw [abs_of_nonneg (wfNeutralDegreeExtinctionPayoff_nonneg a ha j)]
    exact (wfNeutralDegreeExtinctionPayoff_le_live a ha j).trans
      (by unfold wfDegreeLive; split <;> norm_num)
  apply tendsto_nhds_unique
    (tendsto_wfCapExpectation 0 a 0 le_rfl ha.le le_rfl V zero_le_one hN n ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with K hK
  exact (wfCapExpectation_neutral_extinction_eigen a ha K n hK t).symm

theorem wfUnboundedTransition_neutral_extinction_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((-a / 2) * t) * V n ≤ 1 - P t n 0 ∧
      1 - P t n 0 ≤ (1 + a) * (Real.exp ((-a / 2) * t) * V n) := by
  have hN (j : ℕ) : |V j| ≤ 1 := by
    rw [abs_of_nonneg (wfNeutralDegreeExtinctionPayoff_nonneg a ha j)]
    exact (wfNeutralDegreeExtinctionPayoff_le_live a ha j).trans
      (by unfold wfDegreeLive; split <;> norm_num)
  have h := hasSum_wfUnboundedTransition_mul 0 a le_rfl ha.le V zero_le_one hN n ht
  rw [wfUnboundedExpectation_neutral_extinction_eigen a ha n ht] at h
  have hLive : HasSum (fun j => P t n j * wfDegreeLive j) (1 - P t n 0) := by
    have hRow := (hasSum_wfUnboundedTransition 0 a le_rfl ha.le n ht).sub
      (hasSum_ite_eq (0 : ℕ) (P t n 0))
    exact hRow.congr_fun fun j => by by_cases hj : j = 0 <;> simp [wfDegreeLive, hj]
  constructor
  · exact hasSum_le (fun j => mul_le_mul_of_nonneg_left
      (wfNeutralDegreeExtinctionPayoff_le_live a ha j)
      (wfUnboundedTransition_nonneg 0 a le_rfl ha.le ht n j)) h hLive
  · refine hasSum_le (fun j => ?_) hLive (h.mul_left (1 + a))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wfDegreeLive_le_neutralPayoff a ha j)
      (wfUnboundedTransition_nonneg 0 a le_rfl ha.le ht n j)

end Rhone.Diffusion
