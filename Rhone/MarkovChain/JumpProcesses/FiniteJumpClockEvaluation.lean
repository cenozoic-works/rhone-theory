/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.GeometricTickClock
public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalEvaluation
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpPathLimit

/-! # Values of scaled geometric jump paths at the original clock -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem scaledGeometricHold_pos {c : ℝ} (hc : 0 < c) (p e : ℝ) :
    0 < scaledGeometricHold c p e := by
  unfold scaledGeometricHold
  split
  · exact WithTop.coe_lt_top 0
  · apply WithTop.coe_lt_coe.mpr
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hc

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def FinChain.jumpTickHold {n : ℕ} (C : FinChain (Fin (n + 1)))
    (u e : ℕ → ℝ) (x : Fin (n + 1)) (j : ℕ) : WithTop ℕ :=
  let y := C.discreteGenerator.jumpChain.categoricalPath u x j
  geometricTickHold (1 - C.P y y) (e j)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.scaledJumpHold_eq_scaleJumpTicks {n : ℕ} (C : FinChain (Fin (n + 1)))
    (c : ℝ) (u e : ℕ → ℝ) (x : Fin (n + 1)) :
    C.scaledJumpHold c u e x = fun j => scaleJumpTicks c (C.jumpTickHold u e x j) := by
  funext j
  exact scaledGeometricHold_eq_scaleJumpTicks _ _ _

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.finiteJumpClockPath_apply_of_tick {n k : ℕ} {T : ℝ} {S : Type*}
    [TopologicalSpace S] (C : FinChain (Fin (n + 1))) {c : ℝ} (hc : 0 < c) (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) (w : (ℕ → ℝ) × (ℕ → ℝ))
    (t : Set.Icc (0 : ℝ) T) (p : Fin (k + 1))
    (hp : ∀ i : Fin k, tickArrival (C.jumpTickHold w.1 w.2 x) (i.val + 1) ≤
      (⌊(t : ℝ) / c⌋₊ : WithTop ℕ) ↔ i.val < p.val) :
    C.finiteJumpClockPath (k := k) c hT x label w t =
      label (C.discreteGenerator.jumpChain.categoricalPath w.1 x p.val) := by
  let h := C.scaledJumpHold c w.1 w.2 x
  have hpos (j : ℕ) : 0 < h j := scaledGeometricHold_pos hc _ _
  have hmono := clockArrival_mono (fun j => (hpos j).le)
  apply finiteArrivalPath_apply_of_latest hT _ (fun i j hij => hmono (Nat.succ_le_succ hij))
    (fun i => clockArrival_succ_pos hpos i.val)
    (fun i j hij hj => clockArrival_strict_before_top hpos (Nat.succ_lt_succ hij) hj) t p
  intro i
  change clockArrival h (i.val + 1) ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < p.val
  rw [show h = fun j => scaleJumpTicks c (C.jumpTickHold w.1 w.2 x j) from
      C.scaledJumpHold_eq_scaleJumpTicks c w.1 w.2 x,
    clockArrival_eq_scaleJumpTicks, scaleJumpTicks_le_iff hc t.property.1]
  exact hp i

end Rhone.MarkovChain
