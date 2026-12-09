/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockOccupancy
public import Rhone.MarkovChain.JumpProcesses.CommonClockResidual

/-! # Restart of common-clock occupation indicators at a deterministic observation time -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

def residualJumpClock (a : ℝ) (w : Ω) : Ω :=
  (w.1, fun j => if j = 0 then w.2 0 - a else w.2 j)

theorem measurable_residualJumpClock (a : ℝ) : Measurable (residualJumpClock a) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  have hEval (k : ℕ) : Measurable (fun w : Ω => w.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  by_cases hj : j = 0
  · subst j
    exact (hEval 0).sub_const a
  · simp only [ite_eq_right hj]
    exact hEval j

namespace RateChain

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

theorem clockOccupation_add_afterJump {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (w : Ω) (he : ∀ j, 0 < w.2 j) (x y : Fin (n + 1))
    (hWait : exponentialHold (R.rate x) (w.2 0) ≤ (s : WithTop ℝ)) :
    R.clockOccupation (s + t) w x y =
      R.clockOccupation (s - w.2 0 / R.rate x + t)
        (fun j => w.1 (j + 1), fun j => w.2 (j + 1))
        (R.jumpChain.categoricalPath w.1 x 1) y := by
  have hNo : ¬ ((s + t : ℝ) : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) :=
    not_lt_of_ge (hWait.trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right ht)))
  rw [R.clockOccupation_firstStep (add_nonneg hs ht) w he x y, ite_eq_right hNo]
  congr 1
  ring

theorem clockOccupation_add_residual {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (w : Ω) (he : ∀ j, 0 < w.2 j) (x y : Fin (n + 1))
    (hWait : (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0)) :
    R.clockOccupation (s + t) w x y =
      R.clockOccupation t (residualJumpClock (R.rate x * s) w) x y := by
  let r := R.rate x
  let v := residualJumpClock (r * s) w
  have hpos : ∀ j, 0 < v.2 j := by
    intro j
    cases j with
    | zero =>
      change 0 < w.2 0 - r * s
      by_cases hr : r = 0
      · simpa [hr] using he 0
      · have hr' := lt_of_le_of_ne (R.rate_nonneg x) (Ne.symm hr)
        change (s : WithTop ℝ) < exponentialHold r (w.2 0) at hWait
        rw [exponentialHold, ite_eq_right hr, WithTop.coe_lt_coe] at hWait
        apply sub_pos.mpr
        simpa only [r, mul_comm] using (lt_div_iff₀ hr').mp hWait
    | succ j => simpa [v, residualJumpClock] using he (j + 1)
  rw [R.clockOccupation_firstStep (add_nonneg hs ht) w he,
    R.clockOccupation_firstStep ht v hpos]
  by_cases hr : r = 0
  · change (if ((s + t : ℝ) : WithTop ℝ) < exponentialHold r (w.2 0) then _ else _) =
      (if (t : WithTop ℝ) < exponentialHold r (v.2 0) then _ else _)
    simp [exponentialHold, hr]
  · have hdiff : v.2 0 / r = w.2 0 / r - s := by
      change (w.2 0 - r * s) / r = _
      rw [sub_div, mul_comm r s, mul_div_cancel_right₀ _ hr]
    have hIff : ((s + t : ℝ) : WithTop ℝ) < exponentialHold r (w.2 0) ↔
        (t : WithTop ℝ) < exponentialHold r (v.2 0) := by
      rw [exponentialHold, ite_eq_right hr, exponentialHold, ite_eq_right hr,
        WithTop.coe_lt_coe, WithTop.coe_lt_coe, hdiff]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have htail : (fun j : ℕ => v.2 (j + 1)) = fun j : ℕ => w.2 (j + 1) := by
      funext j
      simp [v, residualJumpClock]
    have hT : t - v.2 0 / r = s + t - w.2 0 / r := by rw [hdiff]; ring
    change (if ((s + t : ℝ) : WithTop ℝ) < exponentialHold r (w.2 0) then _ else _) =
      (if (t : WithTop ℝ) < exponentialHold r (v.2 0) then _ else _)
    by_cases hL : ((s + t : ℝ) : WithTop ℝ) < exponentialHold r (w.2 0)
    · rw [ite_eq_left hL, ite_eq_left (hIff.mp hL)]
    · rw [ite_eq_right hL, ite_eq_right (fun h => hL (hIff.mpr h))]
      change R.clockOccupation (s + t - w.2 0 / r)
        (fun j => w.1 (j + 1), fun j => w.2 (j + 1))
        (R.jumpChain.categoricalPath w.1 x 1) y =
        R.clockOccupation (t - v.2 0 / r)
          (fun j => w.1 (j + 1), fun j => v.2 (j + 1))
          (R.jumpChain.categoricalPath w.1 x 1) y
      rw [hT, htail]

end RateChain

end Rhone.MarkovChain
