/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Export
public import Rhone.Computation.Ball.Proof

/-! # Soundness of the executable relative-error export checker -/

@[expose] public section
namespace Rhone.Computation.BallExport
open Rhone.Computation.Ball

theorem absRat_eq (x : Rat) : absRat x = |x| := by
  unfold absRat
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (le_of_not_gt h)).symm

theorem endpointError_bounds {ball : Ball.Dyadic} {x : Real} (value : Rat)
    (hx : (ball.lower : Real) ≤ x ∧ x ≤ (ball.upper : Real)) :
    |(value : Real)-x| ≤ (endpointError ball value : Real) := by
  have hl : |(value : Real)-(ball.lower : Real)| ≤ (endpointError ball value : Real) := by
    have h : |value-ball.lower| ≤ endpointError ball value := by
      simp only [endpointError, absRat_eq]
      exact le_max_left _ _
    exact_mod_cast h
  have hh : |(value : Real)-(ball.upper : Real)| ≤ (endpointError ball value : Real) := by
    have h : |value-ball.upper| ≤ endpointError ball value := by
      simp only [endpointError, absRat_eq]
      exact le_max_right _ _
    exact_mod_cast h
  rw [abs_le] at hl hh ⊢
  constructor <;> linarith [hx.1, hx.2]

theorem minMagnitude_bounds {ball : Ball.Dyadic} {x : Real}
    (hx : (ball.lower : Real) ≤ x ∧ x ≤ (ball.upper : Real)) :
    (minMagnitude ball : Real) ≤ |x| := by
  by_cases h : ball.lower ≤ 0 ∧ 0 ≤ ball.upper
  · simpa only [minMagnitude, ite_eq_left h, Rat.cast_zero] using abs_nonneg x
  · have hc : 0 < ball.lower ∨ ball.upper < 0 := by
      push Not at h
      by_cases hl : ball.lower ≤ 0
      · exact Or.inr (h hl)
      · exact Or.inl (lt_of_not_ge hl)
    rcases hc with hl | hh
    · have hpos : 0 ≤ x := le_trans (by exact_mod_cast hl.le) hx.1
      have hm : minMagnitude ball ≤ ball.lower := by
        simp only [minMagnitude, ite_eq_right h, absRat_eq]
        exact (min_le_left _ _).trans_eq (abs_of_pos hl)
      have hmreal : (minMagnitude ball : Real) ≤ (ball.lower : Real) := by exact_mod_cast hm
      simpa only [abs_of_nonneg hpos] using hmreal.trans hx.1
    · have hneg : x ≤ 0 := le_trans hx.2 (by exact_mod_cast hh.le)
      have hm : minMagnitude ball ≤ -ball.upper := by
        simp only [minMagnitude, ite_eq_right h, absRat_eq]
        exact (min_le_right _ _).trans_eq (abs_of_neg hh)
      have hmreal : (minMagnitude ball : Real) ≤ -(ball.upper : Real) := by exact_mod_cast hm
      rw [abs_of_nonpos hneg]
      linarith [hx.2]

theorem checkRelative_sound {ball : Ball.Dyadic} {word : Nat} {x : Real}
    (accepted : checkRelative ball word = true)
    (hx : (ball.lower : Real) ≤ x ∧ x ≤ (ball.upper : Real)) :
    ∃ value : Rat, decode word = some value ∧
      |(value : Real)-x| ≤ (2 : Real)^(-53 : Int) * |x| := by
  unfold checkRelative at accepted
  cases hdecode : decode word with
  | none => simp [hdecode] at accepted
  | some value =>
    simp only [hdecode, decide_eq_true_eq] at accepted
    have he : (endpointError ball value : Real) ≤
        (unit (-53) : Real) * (minMagnitude ball : Real) := by exact_mod_cast accepted.2
    have hunit : 0 ≤ (unit (-53) : Real) := by exact_mod_cast (unit_pos (-53)).le
    have hb := mul_le_mul_of_nonneg_left (minMagnitude_bounds hx) hunit
    refine ⟨value, rfl, ?_⟩
    have h := (endpointError_bounds value hx).trans (he.trans hb)
    have hu : (unit (-53) : Real) = (2 : Real)^(-53 : Int) := by
      rw [unit_eq]
      norm_num
    simpa only [hu] using h

end Rhone.Computation.BallExport
