/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualKernel

/-! # Chapman–Kolmogorov for the unbounded Wright–Fisher degree dual -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Rhone.MarkovChain

section Finite

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

theorem wfCapExpectation_add_time (K : ℕ) (v : ℕ → ℝ) (n : ℕ) (s t : ℝ) :
    wfCapExpectation b a d hb ha hd K v n (s + t) =
      wfCapExpectation b a d hb ha hd K
        (fun j => wfCapExpectation b a d hb ha hd K v j t) n s := by
  by_cases hn : n ≤ K
  · let R := wfTruncatedDualChain b a d hb ha hd K
    let i : Fin (K + 1) := ⟨n, by omega⟩
    change wfCapExpectation b a d hb ha hd K v i.val (s + t) =
      wfCapExpectation b a d hb ha hd K _ i.val s
    rw [wfCapExpectation_of_le, wfCapExpectation_of_le]
    change (∑ j, R.semigroup (s + t) (some i) j * wfCapPayoff K v j) = _
    rw [R.semigroup_add]
    have hs : (∑ j, (R.semigroup s * R.semigroup t) (some i) j * wfCapPayoff K v j) =
        ∑ j, R.semigroup s (some i) j * (∑ k, R.semigroup t j k * wfCapPayoff K v k) := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    cases j with
    | none =>
      simp [R, wfTruncatedDualChain_semigroup_absorbed, wfCapPayoff, ite_mul]
    | some j =>
      exact (wfCapExpectation_of_le b a d hb ha hd K v j t).symm
  · simp [wfCapExpectation, hn]

end Finite

variable (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)

local notation "cap" => wfCapExpectation b a 0 hb ha le_rfl
local notation "limit" => wfUnboundedExpectation b a 0 hb ha le_rfl

theorem wfUnboundedExpectation_zero_time (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ m, |v m| ≤ B) (n : ℕ) :
    limit v n 0 = v n := by
  apply tendsto_nhds_unique (tendsto_wfCapExpectation b a 0 hb ha le_rfl v hB hv n le_rfl)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with K hK
  exact (wfCapExpectation_zero_time b a 0 hb ha le_rfl K v hK).symm

theorem wfUnboundedExpectation_add_time (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ m, |v m| ≤ B) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    limit v n (s + t) = limit (fun m => limit v m t) n s := by
  let w (K m : ℕ) := cap K v m t
  let wInf (m : ℕ) := limit v m t
  have hw (K m : ℕ) : |w K m| ≤ B :=
    abs_wfCapExpectation_le b a 0 hb ha le_rfl K v hB hv m ht
  have hwInf (m : ℕ) : |wInf m| ≤ B := abs_wfUnboundedExpectation_le b a hb ha v hB hv m ht
  let P := wfUnboundedTransition b a hb ha s n
  have hP (m : ℕ) : 0 ≤ P m := wfUnboundedTransition_nonneg b a hb ha hs n m
  have hp := (hasSum_wfUnboundedTransition b a hb ha n hs).summable.mul_right B
  have hT := tendsto_tsum_of_dominated_convergence
    (f := fun K m => P m * w K m) (g := fun m => P m * wInf m) hp
    (fun m => (tendsto_wfCapExpectation b a 0 hb ha le_rfl v hB hv m ht).const_mul (P m))
    (Eventually.of_forall fun K m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP m)]
      exact mul_le_mul_of_nonneg_left (hw K m) (hP m))
  have hLin : Tendsto (fun K => limit (w K) n s) atTop (𝓝 (limit wInf n s)) := by
    rw [← (hasSum_wfUnboundedTransition_mul b a hb ha wInf hB hwInf n hs).tsum_eq]
    exact hT.congr fun K =>
      (hasSum_wfUnboundedTransition_mul b a hb ha (w K) hB (hw K) n hs).tsum_eq
  let C : ℝ := B * b * s * Real.exp ((b + 1 / 4) ^ 2 * s) * (2 : ℝ) ^ n
  have hErr : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  have hDist : Tendsto (fun K => dist (cap K (w K) n s) (limit (w K) n s)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErr
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_ge_atTop n] with K hK
    rw [Real.dist_eq, abs_sub_comm]
    refine (abs_sub_wfUnboundedExpectation_cap_le b a hb ha K (w K) hB (hw K)
      ⟨n, by omega⟩ hs).trans_eq ?_
    dsimp only [C]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have hGoal := hLin.add ((tendsto_iff_dist_tendsto_zero.mpr (by
    simpa only [Real.dist_eq, sub_zero] using hDist) :
      Tendsto (fun K => cap K (w K) n s - limit (w K) n s) atTop (𝓝 0)))
  have hGoal' : Tendsto (fun K => cap K v n (s + t)) atTop (𝓝 (limit wInf n s)) := by
    rw [add_zero] at hGoal
    refine hGoal.congr (fun K => ?_)
    rw [add_sub_cancel, wfCapExpectation_add_time]
  exact tendsto_nhds_unique (tendsto_wfCapExpectation b a 0 hb ha le_rfl v hB hv n
    (add_nonneg hs ht)) hGoal'

theorem wfUnboundedTransition_zero (n m : ℕ) :
    wfUnboundedTransition b a hb ha 0 n m = if n = m then 1 else 0 :=
  wfUnboundedExpectation_zero_time b a hb ha _ zero_le_one (fun j => by split <;> norm_num) n

theorem wfUnboundedTransition_add (n m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    wfUnboundedTransition b a hb ha (s + t) n m =
      ∑' j, wfUnboundedTransition b a hb ha s n j * wfUnboundedTransition b a hb ha t j m := by
  let v (j : ℕ) : ℝ := if j = m then 1 else 0
  have hv (j : ℕ) : |v j| ≤ 1 := by dsimp only [v]; split <;> norm_num
  rw [wfUnboundedTransition, wfUnboundedExpectation_add_time b a hb ha v zero_le_one hv n hs ht]
  exact (hasSum_wfUnboundedTransition_mul b a hb ha (fun j => limit v j t)
    zero_le_one (fun j => abs_wfUnboundedExpectation_le b a hb ha v zero_le_one hv j ht) n hs
    ).tsum_eq.symm

end Rhone.Diffusion
