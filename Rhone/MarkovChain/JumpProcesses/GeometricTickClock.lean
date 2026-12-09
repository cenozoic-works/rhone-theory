/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpClockCoupling

/-! # Generation ticks of geometric holds -/

@[expose] public section

namespace Rhone.MarkovChain

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def geometricTickHold (p e : ℝ) : WithTop ℕ :=
  if p = 0 then ⊤ else (↑(⌊e / -Real.log (1 - p)⌋₊ + 1) : WithTop ℕ)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
def scaleJumpTicks (c : ℝ) : WithTop ℕ → WithTop ℝ :=
  WithTop.map fun n : ℕ => (n : ℝ) * c

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem scaleJumpTicks_add (c : ℝ) (a b : WithTop ℕ) :
    scaleJumpTicks c (a + b) = scaleJumpTicks c a + scaleJumpTicks c b := by
  by_cases ha : a = ⊤
  · simp [ha, scaleJumpTicks]
  by_cases hb : b = ⊤
  · simp [hb, scaleJumpTicks]
  lift a to ℕ using ha
  lift b to ℕ using hb
  simp only [← WithTop.coe_add, scaleJumpTicks, WithTop.map_coe, Nat.cast_add, add_mul]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem scaledGeometricHold_eq_scaleJumpTicks (c p e : ℝ) :
    scaledGeometricHold c p e = scaleJumpTicks c (geometricTickHold p e) := by
  unfold scaledGeometricHold geometricTickHold
  split <;> rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
def tickArrival (hold : ℕ → WithTop ℕ) : ℕ → WithTop ℕ
  | 0 => 0
  | k + 1 => tickArrival hold k + hold k

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem clockArrival_eq_scaleJumpTicks (c : ℝ) (hold : ℕ → WithTop ℕ) (n : ℕ) :
    clockArrival (fun i => scaleJumpTicks c (hold i)) n =
      scaleJumpTicks c (tickArrival hold n) := by
  induction n with
  | zero =>
    change (0 : WithTop ℝ) = ((↑((0 : ℕ) : ℝ) * c : ℝ) : WithTop ℝ)
    simp
  | succ n ih => rw [clockArrival, tickArrival, scaleJumpTicks_add, ih]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem scaleJumpTicks_le_iff {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (a : WithTop ℕ) :
    scaleJumpTicks c a ≤ (t : WithTop ℝ) ↔ a ≤ (⌊t / c⌋₊ : WithTop ℕ) := by
  by_cases ha : a = ⊤
  · simp [ha, scaleJumpTicks]
  · lift a to ℕ using ha
    change (↑((a : ℝ) * c) : WithTop ℝ) ≤ (t : WithTop ℝ) ↔
      (a : WithTop ℕ) ≤ (⌊t / c⌋₊ : WithTop ℕ)
    rw [WithTop.coe_le_coe, ← WithTop.coe_natCast (α := ℕ) a,
      ← WithTop.coe_natCast (α := ℕ) ⌊t / c⌋₊, WithTop.coe_le_coe, Nat.cast_id, Nat.cast_id,
      Nat.le_floor_iff (div_nonneg ht hc.le), le_div_iff₀ hc]

end Rhone.MarkovChain
