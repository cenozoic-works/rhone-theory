/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualStop

/-! # Common-clock transitions with an absorbing cemetery -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

theorem cdfChoice_three_point {N : ℕ} {p q u : ℝ} {l m r : Fin (N + 1)}
    (hlm : l < m) (hmr : m < r) (h0 : 0 ≤ u) (h1 : u < 1) :
    cdfChoice (cumulativeMass (fun j => (if j = l then p else 0) +
        (if j = m then q else 0) + (if j = r then 1 - (p + q) else 0))) u =
      if u < p then l else if u < p + q then m else r := by
  let F := cumulativeMass (fun j => (if j = l then p else 0) +
    (if j = m then q else 0) + (if j = r then 1 - (p + q) else 0))
  have hF (i : Fin (N + 1)) : F i = (if l ≤ i then p else 0) +
      (if m ≤ i then q else 0) + (if r ≤ i then 1 - (p + q) else 0) := by
    simp [F, cumulativeMass, sum_add_distrib, sum_ite_eq']
  have hsum : p + q + (1 - (p + q)) = 1 := by ring
  have hM : u < F (Fin.last N) := by simpa only [hF, Fin.le_last, ite_true, hsum] using h1
  change cdfChoice F u = _
  split
  next hp =>
    apply (cdfChoice_eq_iff _ _ _ hM).2
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [hF, not_le_of_gt hlm, not_le_of_gt (hlm.trans hmr)] using hp
    · simpa [hF, not_le_of_gt hj, not_le_of_gt (hj.trans hlm),
        not_le_of_gt (hj.trans (hlm.trans hmr))] using h0
  next hp =>
    split
    next hq =>
      apply (cdfChoice_eq_iff _ _ _ hM).2
      refine ⟨?_, fun j hj => ?_⟩
      · simpa [hF, hlm.le, not_le_of_gt hmr] using hq
      · rw [hF, ite_eq_right (not_le_of_gt hj), ite_eq_right (not_le_of_gt (hj.trans hmr))]
        simp only [add_zero]
        split
        · exact le_of_not_gt hp
        · exact h0
    next hq =>
      apply (cdfChoice_eq_iff _ _ _ hM).2
      refine ⟨?_, fun j hj => ?_⟩
      · simpa [hF, hlm.le.trans hmr.le, hmr.le, hsum] using h1
      · rw [hF, ite_eq_right (not_le_of_gt hj), add_zero]
        by_cases hjm : m ≤ j
        · simpa only [ite_eq_left hjm, ite_eq_left (hlm.le.trans hjm)] using le_of_not_gt hq
        · simp only [ite_eq_right hjm, add_zero]
          split
          · exact le_of_not_gt hp
          · exact h0

end Rhone.MarkovChain

namespace Rhone.Diffusion

open Rhone.MarkovChain

noncomputable def wfKilledJumpRate (b a d : ℝ) (n : ℕ) : ℝ :=
  wfDualJumpRate b a n + (n : ℝ) * d / 2

noncomputable def wfKilledNext (b a d : ℝ) (x : Option ℕ) (u : ℝ) : Option ℕ :=
  match x with
  | none => none
  | some n =>
    let r := wfKilledJumpRate b a d n
    if r = 0 then some n else
      if u < wfDualDeathRate a n / r then some (n - 1)
      else if u < wfDualDeathRate a n / r + b * (n : ℝ) / r then some (n + 1) else none

def wfKilledCapLabel (K : ℕ) (i : Fin (K + 2)) : Option ℕ :=
  if i.val ≤ K then some i.val else none

@[simp]
theorem wfKilledCapLabel_last (K : ℕ) :
    wfKilledCapLabel K (Fin.last (K + 1)) = none := by simp [wfKilledCapLabel]

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

theorem wfKilledCapRateChain_Q_live {K : ℕ} (i j : Fin (K + 2)) (hi : i.val ≤ K) :
    (wfKilledCapRateChain b a d hb ha hd K).Q i j =
      (wfDualCapRateChain b a hb ha K).Q i j +
        (i.val : ℝ) * d / 2 * ((if j = Fin.last (K + 1) then 1 else 0) -
          (if j = i then 1 else 0)) := by
  let e := wfDualCapEquiv K
  have hLive := wfDualCapEquiv_apply_of_le i hi
  have hj : e j = none ↔ j = Fin.last (K + 1) := by
    rw [← wfDualCapEquiv_last, e.injective.eq_iff]
  have hEq := e.injective.eq_iff (a := j) (b := i)
  change e i = some _ at hLive
  rw [hLive] at hEq
  change wfTruncatedDualMatrix b a d K (e i) (e j) =
    wfTruncatedDualMatrix b a 0 K (e i) (e j) + _
  rw [hLive]
  simp only [wfTruncatedDualMatrix, hj, hEq, mul_zero, zero_div, zero_mul, add_zero]

theorem wfKilledCapRateChain_rate_live {K : ℕ} (i : Fin (K + 2)) (hi : i.val ≤ K) :
    (wfKilledCapRateChain b a d hb ha hd K).rate i = wfKilledJumpRate b a d i.val := by
  have h : i ≠ Fin.last (K + 1) := fun he => by
    rw [he, Fin.val_last] at hi
    omega
  rw [RateChain.rate, wfKilledCapRateChain_Q_live b a d hb ha hd i i hi]
  simp only [h, ite_false, ite_true, zero_sub, mul_neg, mul_one, neg_add_rev, neg_neg]
  rw [← RateChain.rate, wfDualCapRateChain_rate_live b a hb ha i hi, wfKilledJumpRate, add_comm]

theorem wfKilledCapRateChain_rate_last (K : ℕ) :
    (wfKilledCapRateChain b a d hb ha hd K).rate (Fin.last (K + 1)) = 0 := by
  change -wfTruncatedDualMatrix b a d K (wfDualCapEquiv K (Fin.last (K + 1)))
    (wfDualCapEquiv K (Fin.last (K + 1))) = 0
  simp [wfTruncatedDualMatrix]

theorem cdfChoice_rate_zero {K : ℕ} (R : RateChain (Fin (K + 2)))
    (i : Fin (K + 2)) (hr : R.rate i = 0) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    cdfChoice (cumulativeMass (R.jumpChain.P i)) u = i := by
  have hP : R.jumpChain.P i = fun j => if j = i then 1 else 0 := by
    funext j
    simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hr, eq_comm]
  rw [hP, cdfChoice_single_point _ h0 h1]

theorem cdfChoice_wfKilledCapRateChain_live {K : ℕ} (i : Fin (K + 2)) (hi : i.val < K)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    wfKilledCapLabel K
      (cdfChoice (cumulativeMass ((wfKilledCapRateChain b a d hb ha hd K).jumpChain.P i)) u) =
      wfKilledNext b a d (some i.val) u := by
  let R := wfKilledCapRateChain b a d hb ha hd K
  let r := wfKilledJumpRate b a d i.val
  let l : Fin (K + 2) := ⟨i.val - 1, by omega⟩
  let m : Fin (K + 2) := ⟨i.val + 1, by omega⟩
  let z : Fin (K + 2) := Fin.last (K + 1)
  let p := wfDualDeathRate a i.val / r
  let q := b * (i.val : ℝ) / r
  have hr : R.rate i = r := wfKilledCapRateChain_rate_live b a d hb ha hd i hi.le
  by_cases hz : r = 0
  · rw [cdfChoice_rate_zero R i (hr.trans hz) h0 h1]
    have hZero : wfKilledJumpRate b a d i.val = 0 := hz
    simp only [wfKilledCapLabel, hi.le, ite_true, wfKilledNext, hZero]
  · have hi0 : i.val ≠ 0 := by
      intro h
      exact hz (by simp [r, h, wfKilledJumpRate, wfDualJumpRate, wfDualDeathRate, wfMomentRate])
    have hli : l < i := Fin.lt_def.mpr (by dsimp [l]; omega)
    have him : i < m := Fin.lt_def.mpr (by dsimp [m]; omega)
    have hmz : m < z := Fin.lt_def.mpr (by simp [m, z]; omega)
    have hq : 1 - (p + q) = (i.val : ℝ) * d / 2 / r := by
      dsimp only [p, q]
      field_simp [hz]
      unfold r wfKilledJumpRate wfDualJumpRate
      ring
    have hP : R.jumpChain.P i = fun j => (if j = l then p else 0) +
        (if j = m then q else 0) + (if j = z then 1 - (p + q) else 0) := by
      funext j
      have hL : j.val = i.val - 1 ↔ j = l := by rw [Fin.ext_iff]
      have hM : j.val = i.val + 1 ↔ j = m := by rw [Fin.ext_iff]
      by_cases hj : j = i
      · subst j
        simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hr, hz, hli.ne.symm,
          him.ne, (him.trans hmz).ne]
      · have hr₀ : R.rate i ≠ 0 := hr.trans_ne hz
        rw [R.jumpChain_P_of_ne hr₀ (Ne.symm hj), hr]
        rw [wfKilledCapRateChain_Q_live b a d hb ha hd i j hi.le,
          wfDualCapRateChain_Q_live b a hb ha i j hi.le]
        simp only [hj, ite_false, sub_zero, hL, hM, hq, mul_ite, mul_one, mul_zero, add_div,
          p, q, z]
        split <;> split <;> split <;> simp
    change wfKilledCapLabel K (cdfChoice (cumulativeMass (R.jumpChain.P i)) u) = _
    rw [hP, cdfChoice_three_point (hli.trans him) hmz h0 h1]
    change wfKilledCapLabel K (if u < p then l else if u < p + q then m else z) =
      (if r = 0 then some i.val else
        if u < p then some (i.val - 1) else if u < p + q then some (i.val + 1) else none)
    rw [ite_eq_right hz]
    split
    · simp [wfKilledCapLabel, l, (Nat.sub_le i.val 1).trans hi.le]
    · split
      · simp [wfKilledCapLabel, m, Nat.succ_le_of_lt hi]
      · exact wfKilledCapLabel_last K

end Rhone.Diffusion
