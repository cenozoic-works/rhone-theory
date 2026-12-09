/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathClock

/-! # Exact coupling of every stopped clock with the unbounded birth/death clock -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain

variable (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a)

theorem cdfChoice_wfDualCapRateChain_live {K : ℕ} (i : Fin (K + 2)) (hi : i.val ≤ K)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    (cdfChoice (cumulativeMass ((wfDualCapRateChain b a hb.le ha K).jumpChain.P i)) u).val =
      wfDualNext b a i.val u := by
  let R := wfDualCapRateChain b a hb.le ha K
  by_cases hz : i.val = 0
  · have hr : R.rate i = 0 := by
      rw [wfDualCapRateChain_rate_live b a hb.le ha i hi, hz]
      simp [wfDualJumpRate, wfDualDeathRate, wfMomentRate]
    have hp : R.jumpChain.P i = fun j => if j = i then 1 else 0 := by
      funext j
      simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hr, eq_comm]
    change (cdfChoice (cumulativeMass (R.jumpChain.P i)) u).val = _
    rw [hp, cdfChoice_single_point i h0 h1]
    simp [wfDualNext, hz]
  · let l : Fin (K + 2) := ⟨i.val - 1, by omega⟩
    let r : Fin (K + 2) := ⟨i.val + 1, by omega⟩
    let p := wfDualDeathRate a i.val / wfDualJumpRate b a i.val
    have hli : l < i := Fin.lt_def.mpr (by dsimp [l]; omega)
    have hir : i < r := Fin.lt_def.mpr (by dsimp [r]; omega)
    have hR : 0 < wfDualJumpRate b a i.val := wfDualJumpRate_pos hb ha (by omega)
    have hr : R.rate i = wfDualJumpRate b a i.val :=
      wfDualCapRateChain_rate_live b a hb.le ha i hi
    have hp1 : 1 - p = b * (i.val : ℝ) / wfDualJumpRate b a i.val := by
      dsimp only [p]
      field_simp [hR.ne']
      unfold wfDualJumpRate
      ring
    have hp : R.jumpChain.P i = fun j => (if j = l then p else 0) + if j = r then 1 - p else 0 := by
      funext j
      have hl : j.val = i.val - 1 ↔ j = l := by rw [Fin.ext_iff]
      have hh : j.val = i.val + 1 ↔ j = r := by rw [Fin.ext_iff]
      by_cases hj : j = i
      · subst j
        simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hr, hR.ne', hli.ne.symm, hir.ne]
      · have hr₀ : R.rate i ≠ 0 := by rw [hr]; exact hR.ne'
        rw [R.jumpChain_P_of_ne hr₀ (Ne.symm hj), hr]
        rw [wfDualCapRateChain_Q_live b a hb.le ha i j hi]
        simp only [hl, hh, hp1, hj, ite_false, sub_zero, mul_ite, mul_one, mul_zero, add_div, p]
        by_cases h : j = l <;> by_cases h' : j = r <;>
          simp [h, h', (hli.trans hir).ne, (hli.trans hir).ne.symm]
    change (cdfChoice (cumulativeMass (R.jumpChain.P i)) u).val = _
    rw [hp, cdfChoice_two_point (hli.trans hir) h0 h1]
    unfold wfDualNext
    rw [ite_eq_right hz]
    change (if u < p then l else r).val = _
    split <;> rfl

theorem cdfChoice_wfDualCapRateChain_last (K : ℕ)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    cdfChoice (cumulativeMass ((wfDualCapRateChain b a hb.le ha K).jumpChain.P
      (Fin.last (K + 1)))) u = Fin.last (K + 1) := by
  let R := wfDualCapRateChain b a hb.le ha K
  have hp : R.jumpChain.P (Fin.last (K + 1)) = fun j => if j = Fin.last (K + 1) then 1 else 0 := by
    funext j
    simp [RateChain.jumpChain_P, RateChain.jumpMatrix, R, wfDualCapRateChain_rate_last, eq_comm]
  change cdfChoice (cumulativeMass (R.jumpChain.P (Fin.last (K + 1)))) u = _
  rw [hp, cdfChoice_single_point _ h0 h1]

theorem measurable_wfDualSkeleton (x : ℕ) :
    Measurable (fun u : ℕ → ℝ => wfDualSkeleton b a x u) := by
  apply Measurable.of_eval
  intro j
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    rw [show (fun u : ℕ → ℝ => wfDualSkeleton b a x u (j + 1)) =
      (fun u => wfDualNext b a (wfDualSkeleton b a x u j) (u j)) from rfl]
    unfold wfDualNext
    apply Measurable.ite (measurableSet_eq_fun ih measurable_const) ih
    apply Measurable.ite
    · exact measurableSet_lt (measurable_pi_apply j)
        ((Measurable.of_discrete (f := fun n : ℕ => wfDualDeathRate a n /
          wfDualJumpRate b a n)).comp ih)
    · exact (Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp ih
    · exact (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp ih

theorem wfDualCap_categoricalPath_eq_before_exit {K : ℕ} {x : ℕ} (hx : x ≤ K)
    (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j < 1) (j : ℕ)
    (hLive : ∀ i < j, wfDualSkeleton b a x u i ≤ K) :
    ((wfDualCapRateChain b a hb.le ha K).jumpChain.categoricalPath u
      ⟨x, by omega⟩ j).val = wfDualSkeleton b a x u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let R := wfDualCapRateChain b a hb.le ha K
    let i := R.jumpChain.categoricalPath u ⟨x, by omega⟩ j
    have he : i.val = wfDualSkeleton b a x u j :=
      ih (fun i hi => hLive i (hi.trans (Nat.lt_succ_self j)))
    have hi : i.val ≤ K := he.symm ▸ hLive j (Nat.lt_succ_self j)
    change (cdfChoice (cumulativeMass (R.jumpChain.P i)) (u j)).val = _
    rw [cdfChoice_wfDualCapRateChain_live b a hb ha i hi (hu j).1 (hu j).2, he]
    rfl

theorem wfDualCap_arrival_eq_before_exit {K : ℕ} {x : ℕ} (hx : x ≤ K)
    (w : (ℕ → ℝ) × (ℕ → ℝ)) (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1) (j : ℕ)
    (hLive : ∀ i < j, wfDualSkeleton b a x w.1 i ≤ K) :
    (wfDualCapRateChain b a hb.le ha K).holdArrival
      ((wfDualCapRateChain b a hb.le ha K).jumpChain.categoricalPath w.1 ⟨x, by omega⟩, w.2) j =
      wfDualArrival b a x w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let R := wfDualCapRateChain b a hb.le ha K
    let i := R.jumpChain.categoricalPath w.1 ⟨x, by omega⟩ j
    have he : i.val = wfDualSkeleton b a x w.1 j :=
      wfDualCap_categoricalPath_eq_before_exit b a hb ha hx w.1 hu j
        (fun i hi => hLive i (hi.trans (Nat.lt_succ_self j)))
    have hi : i.val ≤ K := he.symm ▸ hLive j (Nat.lt_succ_self j)
    change R.holdArrival (R.jumpChain.categoricalPath w.1 ⟨x, by omega⟩, w.2) j +
        exponentialHold (R.rate i) (w.2 j) =
      wfDualArrival b a x w j + exponentialHold (wfDualJumpRate b a
        (wfDualSkeleton b a x w.1 j)) (w.2 j)
    rw [ih (fun i hi => hLive i (hi.trans (Nat.lt_succ_self j))),
      wfDualCapRateChain_rate_live b a hb.le ha i hi, he]

end Rhone.Diffusion
