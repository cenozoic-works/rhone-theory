/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.FixedProof
public import Rhone.Computation.Ball.LogProof

/-! # Directed integer logarithm recurrence refinement -/

@[expose] public section
namespace Rhone.Computation.BallFixed

theorem absInt_eq (x : Int) : absInt x = |x| := by
  unfold absInt
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (le_of_not_gt h)).symm

theorem absBound_contains {a : Bounds} {x : Real} (hx : Includes a x) :
    |x| ≤ (absBound a : Real) := by
  have hl : -(absBound a) ≤ a.lo := by
    have h : |a.lo| ≤ absBound a := by
      simp only [absBound,absInt_eq]
      exact le_max_left _ _
    exact (neg_le_neg h).trans (neg_abs_le _)
  have hh : a.hi ≤ absBound a := by
    have h : |a.hi| ≤ absBound a := by
      simp only [absBound,absInt_eq]
      exact le_max_right _ _
    exact (le_abs_self _).trans h
  rw [abs_le]
  have hlr : -(absBound a : Real) ≤ (a.lo : Real) := by exact_mod_cast hl
  have hhr : (a.hi : Real) ≤ (absBound a : Real) := by exact_mod_cast hh
  exact ⟨hlr.trans hx.1,hx.2.trans hhr⟩

theorem logState_contains {z : Rat} {input square : Bounds} (bits n : Nat)
    (hz : Includes input ((z : Real) * ((2 ^ bits : Nat) : Real)))
    (hsquare : Includes square (((z * z : Rat) : Real) * ((2 ^ bits : Nat) : Real))) :
    Includes (logState input square bits n).1
      (((BallLog.terms z n).1 : Real) * ((2 ^ bits : Nat) : Real)) ∧
    Includes (logState input square bits n).2
      (((BallLog.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real)) := by
  induction n with
  | zero => simpa [logState,BallLog.terms,Includes,point] using hz
  | succ n ih =>
    have hodd : 0 < 2 * n + 1 := by omega
    have hterm := divide_contains hodd (add_contains ih.2 ih.2)
    have hsum := add_contains ih.1 hterm
    have hpower := mul_contains bits ih.2 hsquare
    have hp : (0 : Real) < ((2 ^ bits : Nat) : Real) := by positivity
    have hoddr : (0 : Real) < (2 * n + 1 : Nat) := by positivity
    have hs : (((BallLog.terms z (n + 1)).1 : Real) * ((2 ^ bits : Nat) : Real)) =
        (((BallLog.terms z n).1 : Real) * ((2 ^ bits : Nat) : Real)) +
        ((((BallLog.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real)) +
          (((BallLog.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real))) / (2 * n + 1 : Nat) := by
      simp only [BallLog.terms,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
        Rat.cast_ofNat]
      field_simp
      ring
    have ht : (((BallLog.terms z (n + 1)).2 : Real) * ((2 ^ bits : Nat) : Real)) =
        ((((BallLog.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real)) *
          (((z * z : Rat) : Real) * ((2 ^ bits : Nat) : Real))) / ((2 ^ bits : Nat) : Real) := by
      simp only [BallLog.terms,Rat.cast_mul]
      field_simp
    constructor
    · simpa only [logState,hs] using hsum
    · simpa only [logState,ht] using hpower

theorem encloseLog_sound {y : Rat} {bits n : Nat} {e : Int} {result : Ball.Dyadic}
    (success : encloseLog y bits n e = some result) :
    (result.lower : Real) ≤ Real.log y ∧ Real.log y ≤ (result.upper : Real) := by
  unfold encloseLog at success
  split_ifs at success with h
  have heq := Option.some.inj success
  subst result
  have invariant := logState_contains bits n (fromRat_contains (BallLog.argument y) bits)
    (fromRat_contains ((BallLog.argument y) * (BallLog.argument y)) bits)
  have analytic := BallLog.endpoints_sound h.1 h.2.1 n
  simp only [BallLog.lower,BallLog.upper,BallExport.absRat_eq] at analytic
  push_cast at analytic
  have hp : (0 : Real) < (2 : Real) ^ bits := by positivity
  have habs := absBound_contains invariant.2
  push_cast at habs
  rw [abs_mul,abs_of_pos hp] at habs
  apply Ball.roundBounds_contains_real e
  constructor
  · push_cast
    apply le_trans _ analytic.1
    apply (div_le_iff₀ hp).mpr
    have hs := invariant.1.1
    push_cast at hs
    linarith
  · push_cast
    apply analytic.2.trans
    apply (le_div_iff₀ hp).mpr
    have hs := invariant.1.2
    push_cast at hs
    linarith

end Rhone.Computation.BallFixed
