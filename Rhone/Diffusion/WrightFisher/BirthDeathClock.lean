/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualGenerator
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpClockLaw
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # A common clock for Wright–Fisher's conservative degree dual and its finite stops -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

theorem cumulativeMass_two_point {N : ℕ}
    (p : ℝ) (l r i : Fin (N + 1)) :
    cumulativeMass (fun j => (if j = l then p else 0) + if j = r then 1 - p else 0) i =
      (if l ≤ i then p else 0) + if r ≤ i then 1 - p else 0 := by
  simp [cumulativeMass, sum_add_distrib, sum_ite_eq']

theorem cdfChoice_two_point {N : ℕ} {p u : ℝ} {l r : Fin (N + 1)}
    (hlr : l < r) (h0 : 0 ≤ u) (h1 : u < 1) :
    cdfChoice (cumulativeMass (fun j => (if j = l then p else 0) +
      if j = r then 1 - p else 0)) u = if u < p then l else r := by
  have hlast : p + (1 - p) = 1 := by ring
  have hC : u < cumulativeMass (fun j => (if j = l then p else 0) +
      if j = r then 1 - p else 0) (Fin.last N) := by
    simpa only [cumulativeMass_two_point, Fin.le_last, ite_true, hlast] using h1
  split
  next hp =>
    apply (cdfChoice_eq_iff _ _ _ hC).2
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [cumulativeMass_two_point, not_le_of_gt hlr] using hp
    · simpa [cumulativeMass_two_point, not_le_of_gt hj, not_le_of_gt (hj.trans hlr)] using h0
  next hp =>
    apply (cdfChoice_eq_iff _ _ _ hC).2
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [cumulativeMass_two_point, hlr.le, hlast] using h1
    · rw [cumulativeMass_two_point, ite_eq_right (not_le_of_gt hj), add_zero]
      split
      · exact le_of_not_gt hp
      · exact h0

theorem cdfChoice_single_point {N : ℕ} (i : Fin (N + 1)) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u < 1) :
    cdfChoice (cumulativeMass (fun j => if j = i then 1 else 0)) u = i := by
  have hC (j : Fin (N + 1)) :
      cumulativeMass (fun k => if k = i then 1 else 0) j = if i ≤ j then 1 else 0 := by
    simp [cumulativeMass, sum_ite_eq']
  apply (cdfChoice_eq_iff _ _ _ (by simpa only [hC, Fin.le_last, ite_true] using h1)).2
  exact ⟨by simpa only [hC, le_refl, ite_true] using h1,
    fun j hj => by simpa only [hC, ite_eq_right (not_le_of_gt hj)] using h0⟩

end Rhone.MarkovChain

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain

noncomputable def wfDualDeathRate (a : ℝ) (n : ℕ) : ℝ :=
  wfMomentRate n + (n : ℝ) * a / 2

noncomputable def wfDualJumpRate (b a : ℝ) (n : ℕ) : ℝ :=
  wfDualDeathRate a n + b * (n : ℝ)

theorem wfDualDeathRate_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ wfDualDeathRate a n := by
  cases n with
  | zero => simp [wfDualDeathRate, wfMomentRate]
  | succ n =>
    simp only [wfDualDeathRate, wfMomentRate, Nat.cast_succ, add_sub_cancel_right]
    positivity

theorem wfDualJumpRate_pos {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    0 < wfDualJumpRate b a n :=
  add_pos_of_nonneg_of_pos (wfDualDeathRate_nonneg ha n) (mul_pos hb (Nat.cast_pos.mpr hn))

theorem wfDualJumpRate_nonneg {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ wfDualJumpRate b a n :=
  add_nonneg (wfDualDeathRate_nonneg ha n) (mul_nonneg hb (Nat.cast_nonneg n))

noncomputable def wfDualNext (b a : ℝ) (n : ℕ) (u : ℝ) : ℕ :=
  if n = 0 then n else if u < wfDualDeathRate a n / wfDualJumpRate b a n then n - 1 else n + 1

noncomputable def wfDualSkeleton (b a : ℝ) (x : ℕ) (u : ℕ → ℝ) : ℕ → ℕ
  | 0 => x
  | j + 1 => wfDualNext b a (wfDualSkeleton b a x u j) (u j)

noncomputable def wfDualArrival (b a : ℝ) (x : ℕ) (w : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ → WithTop ℝ :=
  clockArrival (fun j => exponentialHold (wfDualJumpRate b a (wfDualSkeleton b a x w.1 j)) (w.2 j))

def wfDualCapEquiv (K : ℕ) : Fin (K + 2) ≃ wfTruncatedDualState K :=
  finSuccEquiv' (Fin.last (K + 1))

theorem wfDualCapEquiv_apply_of_le {K : ℕ} (i : Fin (K + 2)) (hi : i.val ≤ K) :
    wfDualCapEquiv K i = some ⟨i.val, by omega⟩ := by
  let j : Fin (K + 1) := ⟨i.val, by omega⟩
  have hj : j.castSucc < Fin.last (K + 1) := by
    apply Fin.lt_def.mpr
    simpa [j] using Nat.lt_succ_of_le hi
  have he : j.castSucc = i := Fin.ext rfl
  simpa only [wfDualCapEquiv, he, j] using finSuccEquiv'_below hj

@[simp]
theorem wfDualCapEquiv_last (K : ℕ) :
    wfDualCapEquiv K (Fin.last (K + 1)) = none :=
  finSuccEquiv'_at _

noncomputable def wfDualCapRateChain (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (K : ℕ) :
    RateChain (Fin (K + 2)) :=
  (wfTruncatedDualChain b a 0 hb ha le_rfl K).relabel (wfDualCapEquiv K)

theorem wfDualCapRateChain_Q_live (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    {K : ℕ} (i j : Fin (K + 2)) (hi : i.val ≤ K) :
    (wfDualCapRateChain b a hb ha K).Q i j =
      wfDualDeathRate a i.val * ((if j.val = i.val - 1 then 1 else 0) -
        (if j = i then 1 else 0)) + b * (i.val : ℝ) *
        ((if j.val = i.val + 1 then 1 else 0) - (if j = i then 1 else 0)) := by
  let z : Fin (K + 1) := ⟨i.val, by omega⟩
  have hei : wfDualCapEquiv K i = some z := wfDualCapEquiv_apply_of_le i hi
  have hd : wfDualCapEquiv K j = wfTruncatedDualDown z ↔ j.val = i.val - 1 := by
    let k : Fin (K + 2) := ⟨i.val - 1, by omega⟩
    have hk : wfDualCapEquiv K k = wfTruncatedDualDown z :=
      wfDualCapEquiv_apply_of_le k (by dsimp [k]; omega)
    rw [← hk, (wfDualCapEquiv K).injective.eq_iff, Fin.ext_iff]
  have hu : wfDualCapEquiv K j = wfTruncatedDualUp z ↔ j.val = i.val + 1 := by
    let k : Fin (K + 2) := ⟨i.val + 1, by omega⟩
    have hk : wfDualCapEquiv K k = wfTruncatedDualUp z := by
      by_cases h : i.val < K
      · rw [wfDualCapEquiv_apply_of_le k (by dsimp [k]; omega), wfTruncatedDualUp]
        have h' : z.val < K := h
        rw [dite_eq_left h']
      · have hkTop : k = Fin.last (K + 1) := Fin.ext (by dsimp [k]; omega)
        rw [hkTop, wfDualCapEquiv_last, wfTruncatedDualUp, dite_eq_right h]
    rw [← hk, (wfDualCapEquiv K).injective.eq_iff, Fin.ext_iff]
  have hz : wfDualCapEquiv K j = some z ↔ j = i := by
    rw [← hei, (wfDualCapEquiv K).injective.eq_iff]
  change wfTruncatedDualMatrix b a 0 K (wfDualCapEquiv K i) (wfDualCapEquiv K j) = _
  rw [hei]
  simp only [wfTruncatedDualMatrix, hd, hu, hz, mul_zero, zero_div, zero_mul, add_zero,
    wfDualDeathRate, z]

theorem wfDualCapRateChain_rate_live (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    {K : ℕ} (i : Fin (K + 2)) (hi : i.val ≤ K) :
    (wfDualCapRateChain b a hb ha K).rate i = wfDualJumpRate b a i.val := by
  rw [RateChain.rate, wfDualCapRateChain_Q_live b a hb ha i i hi]
  by_cases h : i.val = 0
  · simp [h, wfDualJumpRate, wfDualDeathRate, wfMomentRate]
  · have h' : i.val ≠ i.val - 1 := by omega
    simp [h', wfDualJumpRate]
    ring

theorem wfDualCapRateChain_rate_last (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (K : ℕ) :
    (wfDualCapRateChain b a hb ha K).rate (Fin.last (K + 1)) = 0 := by
  change -wfTruncatedDualMatrix b a 0 K (wfDualCapEquiv K (Fin.last (K + 1)))
    (wfDualCapEquiv K (Fin.last (K + 1))) = 0
  rw [wfDualCapEquiv_last]
  simp [wfTruncatedDualMatrix]

end Rhone.Diffusion
