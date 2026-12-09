/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Log
public import Rhone.Computation.Ball.ExportProof
public import Rhone.Computation.RationalLogBounds

/-! # Analytic logarithm certificate -/

@[expose] public section
namespace Rhone.Computation.BallLog

theorem terms_power (z : Rat) (n : Nat) : (terms z n).2 = z ^ (2 * n + 1) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    change (terms z n).2 * z * z = z ^ (2 * (n + 1) + 1)
    rw [ih]
    have he : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [he]
    simp only [pow_add,pow_one]

theorem terms_sum (z : Rat) (n : Nat) :
    (terms z n).1 = 2 * ∑ k ∈ Finset.range n, z ^ (2 * k + 1) / (2 * k + 1 : Rat) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    simp only [terms,ih,terms_power,Finset.sum_range_succ]
    push_cast
    ring

theorem argument_bound {y : Rat} (half : 1 / 2 ≤ y) (two : y ≤ 2) :
    |argument y| ≤ 1 / 3 := by
  have hd : 0 < y + 1 := by linarith
  rw [abs_le]
  unfold argument
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    linarith

theorem remainder_bound {y : Rat} (half : 1 / 2 ≤ y) (two : y ≤ 2) (n : Nat) :
    RationalLogBounds.errorBound y n ≤ 3 * BallExport.absRat (terms (argument y) n).2 := by
  have ha := argument_bound half two
  have hparts := abs_le.mp ha
  have hsquare : (argument y) ^ 2 ≤ 1 / 9 := by nlinarith
  have hd : 0 < 1-(argument y) ^ 2 := by linarith
  have hc : 2 ≤ 3 * (1-(argument y) ^ 2) := by linarith
  have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg (argument y)) (2 * n + 1))
  simp only [BallExport.absRat_eq,terms_power,abs_pow]
  change 2 * |argument y| ^ (2 * n + 1) / (1-(argument y) ^ 2) ≤ 3 * |argument y| ^ (2 * n + 1)
  apply (div_le_iff₀ hd).mpr
  nlinarith [hm]

theorem endpoints_sound {y : Rat} (half : 1 / 2 ≤ y) (two : y ≤ 2) (n : Nat) :
    (lower y n : Real) ≤ Real.log y ∧ Real.log y ≤ (upper y n : Real) := by
  have hy : 0 < y := by linarith
  have h := RationalLogBounds.log_error hy n
  have hb : (RationalLogBounds.errorBound y n : Real) ≤
      ((3 * BallExport.absRat (terms (argument y) n).2 : Rat) : Real) := by
    exact_mod_cast remainder_bound half two n
  have he := h.trans hb
  have hs : ((terms (argument y) n).1 : Real) = (RationalLogBounds.series y n : Real) := by
    simp only [terms_sum,RationalLogBounds.series,argument,RationalLogBounds.argument]
  rw [← hs] at he
  push_cast at he
  have hh := abs_le.mp he
  constructor
  · simp only [lower,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
    linarith [hh.1]
  · simp only [upper,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
    linarith [hh.2]

theorem encloseReduced_sound {y : Rat} {n : Nat} {e : Int} {result : Ball.Dyadic}
    (success : encloseReduced y n e = some result) :
    (result.lower : Real) ≤ Real.log y ∧ Real.log y ≤ (result.upper : Real) := by
  unfold encloseReduced at success
  split_ifs at success with h
  have heq := Option.some.inj success
  subst result
  exact Ball.roundBounds_contains_real e (endpoints_sound h.1 h.2.1 n)

theorem log_binary_identity {x : Rat} (hx : 0 < x) (k : Int) :
    Real.log x = Real.log ((x / Ball.unit k : Rat) : Real) + (k : Real) * Real.log 2 := by
  have hxreal : (x : Real) ≠ 0 := ne_of_gt (by exact_mod_cast hx)
  have hureal : ((Ball.unit k : Rat) : Real) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Ball.unit_pos k)
  have hu : ((Ball.unit k : Rat) : Real) = (2 : Real) ^ k := by
    rw [Ball.unit_eq,Rat.cast_zpow]
    norm_num
  rw [Rat.cast_div,Real.log_div hxreal hureal,hu,Real.log_zpow]
  ring

theorem enclosePoint_positive {x : Rat} {k : Int} {n : Nat} {e : Int}
    {result : Ball.Dyadic} (success : enclosePoint x k n e = some result) : 0 < x := by
  unfold enclosePoint at success
  split_ifs at success with hx
  exact hx

theorem enclosePoint_sound {x : Rat} {k : Int} {n : Nat} {e : Int}
    {result : Ball.Dyadic} (success : enclosePoint x k n e = some result) :
    (result.lower : Real) ≤ Real.log x ∧ Real.log x ≤ (result.upper : Real) := by
  unfold enclosePoint at success
  split_ifs at success with hx
  cases hy : encloseReduced (x / Ball.unit k) n e with
  | none => simp [hy] at success
  | some normalized =>
    cases hln : encloseReduced 2 n e with
    | none => simp [hy,hln] at success
    | some ln2 =>
      simp only [hy,hln,Option.bind_some,Option.map_some,Option.some.injEq] at success
      subst result
      have hleft := encloseReduced_sound hy
      have hright := encloseReduced_sound hln
      have hc : (((⟨k,0,0⟩ : Ball.Dyadic).lower : Rat) : Real) ≤ (k : Real) ∧
          (k : Real) ≤ (((⟨k,0,0⟩ : Ball.Dyadic).upper : Rat) : Real) := by
        simp [Ball.Dyadic.lower,Ball.Dyadic.upper,Ball.unit]
      have hm := Ball.mul_contains_real e hc hright
      have ha := Ball.add_contains_real e hleft hm
      norm_num only [Rat.cast_ofNat] at ha
      rw [← log_binary_identity hx k] at ha
      exact ha

theorem encloseEndpoints_sound {lo hi : Rat} {result : Ball.Dyadic} {kl kh : Int}
    {n : Nat} {e : Int} {x : Real}
    (success : encloseEndpoints lo hi kl kh n e = some result)
    (hx : (lo : Real) ≤ x ∧ x ≤ (hi : Real)) :
    (result.lower : Real) ≤ Real.log x ∧ Real.log x ≤ (result.upper : Real) := by
  unfold encloseEndpoints at success
  cases hl : enclosePoint lo kl n e with
  | none => simp [hl] at success
  | some left =>
    cases hr : enclosePoint hi kh n e with
    | none => simp [hl,hr] at success
    | some right =>
      simp only [hl,hr,Option.bind_some,Option.map_some,Option.some.injEq] at success
      subst result
      have hlo : (0 : Real) < lo := by exact_mod_cast enclosePoint_positive hl
      have hxpos : 0 < x := hlo.trans_le hx.1
      have hleft := enclosePoint_sound hl
      have hright := enclosePoint_sound hr
      apply Ball.roundBounds_contains_real e
      exact ⟨hleft.1.trans (Real.log_le_log hlo hx.1),
        (Real.log_le_log hxpos hx.2).trans hright.2⟩

theorem encloseBall_sound {input result : Ball.Dyadic} {kl kh : Int} {n : Nat} {e : Int}
    {x : Real} (success : encloseBall input kl kh n e = some result)
    (hx : (input.lower : Real) ≤ x ∧ x ≤ (input.upper : Real)) :
    (result.lower : Real) ≤ Real.log x ∧ Real.log x ≤ (result.upper : Real) := by
  exact encloseEndpoints_sound success hx

theorem encloseLog1p_sound {input result : Ball.Dyadic} {kl kh : Int} {n : Nat} {e : Int}
    {x : Real} (success : encloseLog1p input kl kh n e = some result)
    (hx : (input.lower : Real) ≤ x ∧ x ≤ (input.upper : Real)) :
    (result.lower : Real) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ (result.upper : Real) := by
  have h := encloseEndpoints_sound (x := x + 1) success
    (by push_cast; constructor <;> linarith [hx.1,hx.2])
  simpa only [add_comm 1 x] using h

end Rhone.Computation.BallLog
