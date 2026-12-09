/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualLimit
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The substochastic selected Wright–Fisher moment kernel -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Rhone.MarkovChain

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

local notation "cap" => wfCapExpectation b a d hb ha hd
local notation "limit" => wfUnboundedExpectation b a d hb ha hd

theorem abs_sub_wfKilledExpectation_cap_le (K : ℕ)
    (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ n, |v n| ≤ B)
    (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |limit v n.val t - cap K v n.val t| ≤
      B * b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2 * t) *
        (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  apply le_of_tendsto ((tendsto_wfCapExpectation b a d hb ha hd
    v hB hv n.val ht).sub_const (_)).abs
  filter_upwards [eventually_gt_atTop K] with L hL
  exact abs_sub_wfCapExpectation_le b a d hb ha hd K L hL v hB hv n ht

theorem abs_wfKilledExpectation_le (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ n, |v n| ≤ B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |limit v n t| ≤ B :=
  le_of_tendsto (tendsto_wfCapExpectation b a d hb ha hd v hB hv n ht).abs
    (Eventually.of_forall fun K => abs_wfCapExpectation_le b a d hb ha hd K v hB hv n ht)

noncomputable def wfKilledTransition (t : ℝ) (n m : ℕ) : ℝ :=
  limit (fun j => if j = m then 1 else 0) n t

theorem wfKilledTransition_nonneg {t : ℝ} (ht : 0 ≤ t) (n m : ℕ) :
    0 ≤ wfKilledTransition b a d hb ha hd t n m := by
  apply ge_of_tendsto (tendsto_wfCapExpectation b a d hb ha hd
    (fun i => if i = m then 1 else 0) zero_le_one
    (fun i => by split <;> norm_num) n ht)
  apply Eventually.of_forall
  intro K
  unfold wfCapExpectation
  split
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (RateChain.semigroup_nonneg _ ht _ _) (by
      cases j with
      | none => exact le_rfl
      | some j =>
        change 0 ≤ if j.val = m then (1 : ℝ) else 0
        split <;> norm_num)
  · exact le_rfl

private theorem wfCapExpectation_finset_killed (K : ℕ) (J : Finset ℕ) (v : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    cap K (fun m => if m ∈ J then v m else 0) n t =
      ∑ m ∈ J, cap K (fun i => if i = m then 1 else 0) n t * v m := by
  by_cases hn : n ≤ K
  · let i : Fin (K + 1) := ⟨n, by omega⟩
    let R := wfTruncatedDualChain b a d hb ha hd K
    simp_rw [wfCapExpectation, dite_eq_left hn, Finset.sum_mul]
    change ∑ j, R.semigroup t (some i) j * wfCapPayoff K (fun m =>
      if m ∈ J then v m else 0) j =
      ∑ m ∈ J, ∑ j, R.semigroup t (some i) j *
        wfCapPayoff K (fun k => if k = m then 1 else 0) j * v m
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | none => simp [wfCapPayoff]
    | some j =>
      simp only [wfCapPayoff, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_ite_eq J j.val v]
      exact Finset.sum_congr rfl (fun m _ => by split <;> simp_all)
  · simp [wfCapExpectation, hn]

private theorem wfKilledExpectation_finset (J : Finset ℕ) (v : ℕ → ℝ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ m, |v m| ≤ B) :
    limit (fun m => if m ∈ J then v m else 0) n t =
      ∑ m ∈ J, wfKilledTransition b a d hb ha hd t n m * v m := by
  have h := tendsto_wfCapExpectation b a d hb ha hd
    (fun m => if m ∈ J then v m else 0) hB
    (fun m => by split <;> simp_all) n ht
  have h' := tendsto_finsetSum J (fun m _ =>
    (tendsto_wfCapExpectation b a d hb ha hd
      (fun i => if i = m then 1 else 0) zero_le_one
      (fun i => by split <;> norm_num) n ht).mul_const (v m))
  exact tendsto_nhds_unique h (h'.congr
    (fun K => (wfCapExpectation_finset_killed b a d hb ha hd K J v n t).symm))

private theorem tendsto_wfKilledTransition_partials
    (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ n, |v n| ≤ B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => ∑ m ∈ Finset.range (K + 1), wfKilledTransition b a d hb ha hd t n m * v m)
      atTop (𝓝 (limit v n t)) := by
  let C : ℝ := 2 * B * b * t * Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n
  have hErr : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop n, hErr.eventually_lt_const hε] with K hK he
  let w (m : ℕ) := if m ∈ Finset.range (K + 1) then v m else 0
  have hw (m : ℕ) : |w m| ≤ B := by dsimp only [w]; split <;> simp_all
  have heq (j : ℕ) (hj : j ≤ K) : v j = w j := by
    have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    simp only [w, ite_eq_left hmem]
  let i : Fin (K + 1) := ⟨n, by omega⟩
  have h₁ := abs_sub_wfKilledExpectation_cap_le b a d hb ha hd K v hB hv i ht
  have h₂ := abs_sub_wfKilledExpectation_cap_le b a d hb ha hd K w hB hw i ht
  rw [← wfCapExpectation_congr b a d hb ha hd K heq] at h₂
  rw [Real.dist_eq, ← wfKilledExpectation_finset b a d hb ha hd _ v n ht hB hv]
  change |limit w n t - limit v n t| < ε
  have htri := abs_sub_le (limit w n t) (cap K v n t) (limit v n t)
  rw [abs_sub_comm (cap K v n t)] at htri
  refine htri.trans_lt ((add_le_add h₂ h₁).trans_lt ?_)
  convert he using 1
  dsimp only [C, i]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem hasSum_wfKilledTransition (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (wfKilledTransition b a d hb ha hd t n) (limit (fun _ => 1) n t) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (wfKilledTransition_nonneg b a d hb ha hd ht n) _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [mul_one] using
    tendsto_wfKilledTransition_partials b a d hb ha hd (fun _ => 1)
      zero_le_one (fun _ => by norm_num) n ht

theorem hasSum_wfKilledTransition_mul (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ n, |v n| ≤ B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m => wfKilledTransition b a d hb ha hd t n m * v m) (limit v n t) := by
  have hS : Summable (fun m => ‖wfKilledTransition b a d hb ha hd t n m * v m‖) :=
    ((hasSum_wfKilledTransition b a d hb ha hd n ht).summable.mul_right B).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun m => by
        have hP := wfKilledTransition_nonneg b a d hb ha hd ht n m
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
        exact mul_le_mul_of_nonneg_left (hv m) hP)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hS).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_wfKilledTransition_partials b a d hb ha hd v hB hv n ht

end Rhone.Diffusion
