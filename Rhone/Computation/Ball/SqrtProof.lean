/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Sqrt
public import Rhone.Computation.Ball.Proof
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # Analytic soundness of outward dyadic ball square root -/

@[expose] public section
namespace Rhone.Computation.BallSqrt
open Rhone.Computation.Ball

theorem sqrtLowerInt_nonneg (q : Rat) (e : Int) : 0 ≤ sqrtLowerInt q e := by
  unfold sqrtLowerInt
  exact Int.natCast_nonneg _

theorem sqrtLowerInt_sq_le {q : Rat} (hq : 0 ≤ q) (e : Int) :
    (((sqrtLowerInt q e : Int) : Rat) * Ball.unit e) ^ 2 ≤ q := by
  have hu : 0 < Ball.unit e := Ball.unit_pos e
  have hu2 : 0 < Ball.unit e * Ball.unit e := mul_pos hu hu
  have ht : 0 ≤ q / (Ball.unit e * Ball.unit e) := div_nonneg hq hu2.le
  set s := (q / (Ball.unit e * Ball.unit e)).floor
  have hs0 : 0 ≤ s := by
    rw [show s = ⌊q / (Ball.unit e * Ball.unit e)⌋ from Ball.floor_eq _]
    exact Int.floor_nonneg.mpr ht
  have hn : (s.toNat : Int) = s := Int.toNat_of_nonneg hs0
  have hsq_nat : Nat.sqrt s.toNat * Nat.sqrt s.toNat ≤ s.toNat := Nat.sqrt_le s.toNat
  have hsq_int : (Nat.sqrt s.toNat : Int) * (Nat.sqrt s.toNat : Int) ≤ s := by
    rw [← hn]
    exact_mod_cast hsq_nat
  have hsq_rat :
      ((Nat.sqrt s.toNat : Int) : Rat) * ((Nat.sqrt s.toNat : Int) : Rat) ≤
        q / (Ball.unit e * Ball.unit e) := by
    have h1 :
        ((Nat.sqrt s.toNat : Int) : Rat) * ((Nat.sqrt s.toNat : Int) : Rat) ≤ (s : Rat) := by
      exact_mod_cast hsq_int
    have h2 : (s : Rat) ≤ q / (Ball.unit e * Ball.unit e) := by
      rw [show s = ⌊q / (Ball.unit e * Ball.unit e)⌋ from Ball.floor_eq _]
      exact Int.floor_le _
    exact h1.trans h2
  have hm := mul_le_mul_of_nonneg_right hsq_rat hu2.le
  rw [div_mul_cancel₀ _ (ne_of_gt hu2)] at hm
  unfold sqrtLowerInt
  dsimp only
  calc
    (((Nat.sqrt s.toNat : Int) : Rat) * Ball.unit e) ^ 2
        = ((Nat.sqrt s.toNat : Int) : Rat) * ((Nat.sqrt s.toNat : Int) : Rat) *
            (Ball.unit e * Ball.unit e) := by ring
    _ ≤ q := hm

theorem sqrtUpperInt_nonneg (q : Rat) (e : Int) : 0 ≤ sqrtUpperInt q e := by
  unfold sqrtUpperInt
  dsimp only
  split_ifs
  · exact le_refl 0
  · exact Int.natCast_nonneg _

theorem le_sqrtUpperInt_sq (q : Rat) (e : Int) :
    q ≤ (((sqrtUpperInt q e : Int) : Rat) * Ball.unit e) ^ 2 := by
  have hu : 0 < Ball.unit e := Ball.unit_pos e
  have hu2 : 0 < Ball.unit e * Ball.unit e := mul_pos hu hu
  have ht_le_s :
      q / (Ball.unit e * Ball.unit e) ≤
        ((-(-(q / (Ball.unit e * Ball.unit e))).floor : Int) : Rat) := by
    have hf := Int.floor_le (-(q / (Ball.unit e * Ball.unit e)))
    rw [← Ball.floor_eq] at hf
    have hn := neg_le_neg hf
    simpa only [neg_neg, Int.cast_neg] using hn
  unfold sqrtUpperInt
  dsimp only
  generalize -(-(q / (Ball.unit e * Ball.unit e))).floor = s at ht_le_s ⊢
  split_ifs with hs
  · have hsr : (s : Rat) ≤ 0 := by exact_mod_cast hs
    have ht0 : q / (Ball.unit e * Ball.unit e) ≤ 0 := ht_le_s.trans hsr
    have hm := mul_le_mul_of_nonneg_right ht0 hu2.le
    rw [div_mul_cancel₀ _ (ne_of_gt hu2), zero_mul] at hm
    simpa using hm
  · have hs_pos : 0 < s := Int.lt_of_not_ge hs
    have hn : (s.toNat : Int) = s := Int.toNat_of_nonneg hs_pos.le
    have hpos : 0 < s.toNat := by omega
    have hlt :
        s.toNat - 1 < (Nat.sqrt (s.toNat - 1) + 1) * (Nat.sqrt (s.toNat - 1) + 1) :=
      Nat.lt_succ_sqrt (s.toNat - 1)
    have hle_nat :
        s.toNat ≤ (Nat.sqrt (s.toNat - 1) + 1) * (Nat.sqrt (s.toNat - 1) + 1) := by
      omega
    have hle_int :
        s ≤ ((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) *
          ((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) := by
      rw [← hn]
      exact_mod_cast hle_nat
    have hle_rat :
        q / (Ball.unit e * Ball.unit e) ≤
          (((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) : Rat) *
            (((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) : Rat) :=
      ht_le_s.trans (by exact_mod_cast hle_int)
    have hm := mul_le_mul_of_nonneg_right hle_rat hu2.le
    rw [div_mul_cancel₀ _ (ne_of_gt hu2)] at hm
    calc
      q ≤ (((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) : Rat) *
            (((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) : Rat) *
            (Ball.unit e * Ball.unit e) := hm
      _ = ((((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int) : Rat) * Ball.unit e) ^ 2 := by ring

theorem encloseIntegers_sqrt {lo hi e : Int} {x : Real}
    (hhi0 : 0 ≤ hi)
    (hlo : ((((lo : Int) : Rat) * Ball.unit e : Rat) : Real) ^ 2 ≤ x)
    (hhi : x ≤ ((((hi : Int) : Rat) * Ball.unit e : Rat) : Real) ^ 2) :
    ((Ball.encloseIntegers lo hi e).lower : Real) ≤ Real.sqrt x ∧
      Real.sqrt x ≤ ((Ball.encloseIntegers lo hi e).upper : Real) := by
  have hu : 0 < Ball.unit e := Ball.unit_pos e
  have hb := Ball.encloseIntegers_bounds lo hi e
  have hlow_rat : (Ball.encloseIntegers lo hi e).lower ≤ ((lo : Int) : Rat) * Ball.unit e := by
    unfold Ball.Dyadic.lower
    have he : (Ball.encloseIntegers lo hi e).exponent = e := rfl
    rw [he]
    apply mul_le_mul_of_nonneg_right _ hu.le
    exact_mod_cast hb.1
  have hup_rat : ((hi : Int) : Rat) * Ball.unit e ≤ (Ball.encloseIntegers lo hi e).upper := by
    unfold Ball.Dyadic.upper
    have he : (Ball.encloseIntegers lo hi e).exponent = e := rfl
    rw [he]
    apply mul_le_mul_of_nonneg_right _ hu.le
    exact_mod_cast hb.2
  have hlow_real :
      ((Ball.encloseIntegers lo hi e).lower : Real) ≤
        ((((lo : Int) : Rat) * Ball.unit e : Rat) : Real) := by
    exact_mod_cast hlow_rat
  have hup_real :
      ((((hi : Int) : Rat) * Ball.unit e : Rat) : Real) ≤
        ((Ball.encloseIntegers lo hi e).upper : Real) := by
    exact_mod_cast hup_rat
  have hhi_nonneg : (0 : Real) ≤ ((((hi : Int) : Rat) * Ball.unit e : Rat) : Real) := by
    have h1 : (0 : Rat) ≤ ((hi : Int) : Rat) * Ball.unit e :=
      mul_nonneg (by exact_mod_cast hhi0) hu.le
    exact_mod_cast h1
  exact ⟨hlow_real.trans (Real.le_sqrt_of_sq_le hlo),
    (Real.sqrt_le_iff.mpr ⟨hhi_nonneg, hhi⟩).trans hup_real⟩

theorem mem_sqrtPoint {q : Rat} {e : Int} {r : Ball.Dyadic}
    (h : sqrtPoint q e = some r) :
    (r.lower : Real) ≤ Real.sqrt (q : Real) ∧ Real.sqrt (q : Real) ≤ (r.upper : Real) := by
  unfold sqrtPoint at h
  split_ifs at h with hq
  have hr := (Option.some.inj h).symm
  subst r
  exact encloseIntegers_sqrt (sqrtUpperInt_nonneg q e)
    (by exact_mod_cast sqrtLowerInt_sq_le hq e)
    (by exact_mod_cast le_sqrtUpperInt_sq q e)

theorem mem_sqrt {e : Int} {b r : Ball.Dyadic} {x : Real}
    (h : sqrt e b = some r)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (r.lower : Real) ≤ Real.sqrt x ∧ Real.sqrt x ≤ (r.upper : Real) := by
  unfold sqrt at h
  split_ifs at h with hbl
  have hr := (Option.some.inj h).symm
  subst r
  have hlo :
      ((((sqrtLowerInt b.lower e : Int) : Rat) * Ball.unit e : Rat) : Real) ^ 2 ≤
        (b.lower : Real) := by
    exact_mod_cast sqrtLowerInt_sq_le hbl e
  have hhi :
      (b.upper : Real) ≤
        ((((sqrtUpperInt b.upper e : Int) : Rat) * Ball.unit e : Rat) : Real) ^ 2 := by
    exact_mod_cast le_sqrtUpperInt_sq b.upper e
  exact encloseIntegers_sqrt (sqrtUpperInt_nonneg b.upper e) (hlo.trans hx.1) (hx.2.trans hhi)

theorem mem_sqrtClamped {e : Int} {b r : Ball.Dyadic} {x : Real}
    (h : sqrtClamped e b = some r) (hx0 : 0 ≤ x)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (r.lower : Real) ≤ Real.sqrt x ∧ Real.sqrt x ≤ (r.upper : Real) := by
  unfold sqrtClamped at h
  split_ifs at h with hbu
  have hr := (Option.some.inj h).symm
  subst r
  have hm0 : (0 : Rat) ≤ max 0 b.lower := le_max_left 0 b.lower
  have hmx : ((max 0 b.lower : Rat) : Real) ≤ x := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hx0 hx.1
  have hlo :
      ((((sqrtLowerInt (max 0 b.lower) e : Int) : Rat) * Ball.unit e : Rat) : Real) ^ 2 ≤
        ((max 0 b.lower : Rat) : Real) := by
    exact_mod_cast sqrtLowerInt_sq_le hm0 e
  have hhi :
      (b.upper : Real) ≤
        ((((sqrtUpperInt b.upper e : Int) : Rat) * Ball.unit e : Rat) : Real) ^ 2 := by
    exact_mod_cast le_sqrtUpperInt_sq b.upper e
  exact encloseIntegers_sqrt (sqrtUpperInt_nonneg b.upper e) (hlo.trans hmx) (hx.2.trans hhi)

theorem check_sound {b r : Ball.Dyadic} {x : Real}
    (h : check b r = true)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (r.lower : Real) ≤ Real.sqrt x ∧ Real.sqrt x ≤ (r.upper : Real) := by
  simp only [check, decide_eq_true_eq] at h
  have hlo : (r.lower : Real) ^ 2 ≤ (b.lower : Real) := by
    rw [sq]
    exact_mod_cast h.2.2.1
  have hhi : (b.upper : Real) ≤ (r.upper : Real) ^ 2 := by
    rw [sq]
    exact_mod_cast h.2.2.2
  have hru0 : (0 : Real) ≤ (r.upper : Real) := by
    exact_mod_cast (h.2.1.trans (Ball.lower_le_upper r))
  exact ⟨Real.le_sqrt_of_sq_le (hlo.trans hx.1),
    Real.sqrt_le_iff.mpr ⟨hru0, hx.2.trans hhi⟩⟩

theorem witness_sqrt_two :
    (match sqrt (-10) ⟨2, 0, 0⟩ with
      | some r => check ⟨2, 0, 0⟩ r
      | none => false) = true := by
  decide +kernel

theorem witness_sqrt_nine :
    (match sqrt (-4) ⟨9, 0, 0⟩ with
      | some r => decide (r.lower = 3 ∧ r.upper = 3)
      | none => false) = true := by
  decide +kernel

end Rhone.Computation.BallSqrt
