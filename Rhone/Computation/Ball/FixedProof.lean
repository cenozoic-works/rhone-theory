/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Fixed
public import Rhone.Computation.Ball.ExpProof

/-! # Directed integer recurrence refinement -/

@[expose] public section
namespace Rhone.Computation.BallFixed

def Includes (a : Bounds) (x : Real) : Prop := (a.lo : Real) ≤ x ∧ x ≤ (a.hi : Real)

theorem floor_div_le (a : Int) (d : Nat) :
    ((a/(d : Int) : Int) : Real) ≤ (a : Real)/(d : Real) := by
  have h := Int.floor_le ((a : Real)/(d : Real))
  simpa only [Int.floor_div_natCast, Int.floor_intCast] using h

theorem le_ceil_div (a : Int) (d : Nat) :
    (a : Real)/(d : Real) ≤ ((-((-a)/(d : Int)) : Int) : Real) := by
  have h := neg_le_neg (floor_div_le (-a) d)
  simpa only [Int.cast_neg, neg_div, neg_neg] using h

theorem divide_contains {a : Bounds} {x : Real} {d : Nat} (hd : 0 < d)
    (hx : Includes a x) : Includes (divide a d) (x/(d : Real)) := by
  have hdreal : (0 : Real) < d := by exact_mod_cast hd
  constructor
  · exact (floor_div_le a.lo d).trans ((div_le_div_iff_of_pos_right hdreal).mpr hx.1)
  · exact ((div_le_div_iff_of_pos_right hdreal).mpr hx.2).trans (le_ceil_div a.hi d)

theorem add_contains {a b : Bounds} {x y : Real} (hx : Includes a x)
    (hy : Includes b y) : Includes (add a b) (x+y) := by
  constructor <;> dsimp [Includes,add] at * <;> push_cast <;> linarith

theorem product_contains {a b : Bounds} {x y : Real} (hx : Includes a x)
    (hy : Includes b y) : Includes ⟨productLower a b,productUpper a b⟩ (x*y) := by
  have h := Ball.endpoint_product_contains_real
    (a.lo : Rat) (a.hi : Rat) (b.lo : Rat) (b.hi : Rat) x y
    (by simpa [Includes] using hx) (by simpa [Includes] using hy)
  constructor
  · have hl := h.1
    change ((productLower a b : Int) : Real) ≤ x*y
    simpa [productLower,Ball.endpointProductLower,or_assoc] using hl
  · have hh := h.2
    change x*y ≤ ((productUpper a b : Int) : Real)
    simpa [productUpper,Ball.endpointProductUpper,or_assoc] using hh

theorem mul_contains {a b : Bounds} {x y : Real} (bits : Nat)
    (hx : Includes a x) (hy : Includes b y) :
    Includes (mul a b bits) (x*y/((2 ^ bits : Nat) : Real)) := by
  exact divide_contains (by positivity) (product_contains hx hy)

theorem fromRat_contains (z : Rat) (bits : Nat) :
    Includes (fromRat z bits) ((z : Real) * ((2 ^ bits : Nat) : Real)) := by
  have hl := Int.floor_le (z* (2 ^ bits : Nat))
  have hh := neg_le_neg (Int.floor_le (-(z* (2 ^ bits : Nat))))
  rw [← Ball.floor_eq] at hl hh
  simp only [neg_neg] at hh
  constructor
  · dsimp [Includes,fromRat]
    exact_mod_cast hl
  · dsimp [Includes,fromRat]
    exact_mod_cast hh

theorem expState_contains {z : Rat} {input : Bounds} (bits n : Nat)
    (hz : Includes input ((z : Real) * ((2 ^ bits : Nat) : Real))) :
    Includes (expState input bits n).1
      (((BallExp.terms z n).1 : Real) * ((2 ^ bits : Nat) : Real)) ∧
    Includes (expState input bits n).2
      (((BallExp.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real)) := by
  induction n with
  | zero => simp [expState,BallExp.terms,Includes,point]
  | succ n ih =>
    have hsum := add_contains ih.1 ih.2
    have hterm := divide_contains (Nat.succ_pos n) (mul_contains bits ih.2 hz)
    have hp : (0 : Real) < ((2 ^ bits : Nat) : Real) := by positivity
    have hn : (0 : Real) < (n+1 : Nat) := by positivity
    have hs : (((BallExp.terms z (n+1)).1 : Real) * ((2 ^ bits : Nat) : Real)) =
        (((BallExp.terms z n).1 : Real) * ((2 ^ bits : Nat) : Real)) +
        (((BallExp.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real)) := by
      simp only [BallExp.terms,Rat.cast_add]
      ring
    have ht : (((BallExp.terms z (n+1)).2 : Real) * ((2 ^ bits : Nat) : Real)) =
        ((((BallExp.terms z n).2 : Real) * ((2 ^ bits : Nat) : Real))*
          ((z : Real) * ((2 ^ bits : Nat) : Real))/((2 ^ bits : Nat) : Real))/(n+1 : Nat) := by
      simp only [BallExp.terms,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
      field_simp
    constructor
    · simpa only [expState,hs] using hsum
    · simpa only [expState,ht] using hterm

theorem encloseExp_sound {z : Rat} {bits n : Nat} {e : Int} {result : Ball.Dyadic}
    (success : encloseExp z bits n e = some result) :
    (result.lower : Real) ≤ Real.exp z ∧ Real.exp z ≤ (result.upper : Real) := by
  unfold encloseExp at success
  split_ifs at success with h
  have heq := Option.some.inj success
  subst result
  have invariant := expState_contains bits n (fromRat_contains z bits)
  have analytic := BallExp.endpoints_sound h.1 h.2.1 h.2.2
  have hp : (0 : Real) < (2 : Real)^bits := by positivity
  apply Ball.roundBounds_contains_real e
  constructor
  · push_cast
    have hl := invariant.1.1
    push_cast at hl
    have hb := (div_le_iff₀ hp).mpr hl
    exact hb.trans analytic.1
  · push_cast
    apply analytic.2.trans
    simp only [BallExp.upper,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
    change ((BallExp.terms z n).1 : Real)+2* ((BallExp.terms z n).2 : Real) ≤
      (((expState (fromRat z bits) bits n).1.hi : Real)+
        2* ((expState (fromRat z bits) bits n).2.hi : Real))/(2 : Real)^bits
    apply (le_div_iff₀ hp).mpr
    have hs := invariant.1.2
    have ht := invariant.2.2
    push_cast at hs ht
    linarith

end Rhone.Computation.BallFixed
