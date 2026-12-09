/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FinChain
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # A variance bound for a bounded reciprocal test -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

def reciprocalCutoff (L x : ℝ) : ℝ := L * x / (L + x)

theorem reciprocalCutoff_monoOn {L : ℝ} (hL : 0 < L) :
    MonotoneOn (reciprocalCutoff L) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hxp : 0 < L + x := hL.trans_le (le_add_of_nonneg_right hx)
  have hyp : 0 < L + y := hL.trans_le (le_add_of_nonneg_right (hx.trans hxy))
  unfold reciprocalCutoff
  apply (div_le_div_iff₀ hxp hyp).2
  nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hxy)]

theorem reciprocalCutoff_zero (L : ℝ) : reciprocalCutoff L 0 = 0 := by
  simp [reciprocalCutoff]

theorem reciprocalCutoff_pos {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    0 < reciprocalCutoff L x := div_pos (mul_pos hL hx) (add_pos hL hx)

theorem reciprocalCutoff_expansion {L a x : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    reciprocalCutoff L x = reciprocalCutoff L a +
      (L ^ 2 / (L + a) ^ 2) * (x - a) -
      (L ^ 2 * (x - a) ^ 2) / ((L + a) ^ 2 * (L + x)) := by
  unfold reciprocalCutoff
  have hLa : L + a ≠ 0 := (add_pos_of_pos_of_nonneg hL ha).ne'
  have hLx : L + x ≠ 0 := (add_pos_of_pos_of_nonneg hL hx).ne'
  field_simp [hLa, hLx]
  ring

namespace FinChain

variable {S : Type*} [Fintype S]

theorem reciprocalCutoff_mean_sub_expect_le (C : FinChain S) (L : ℝ) (hL : 0 < L)
    (f : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S) :
    let a := C.expect f x
    reciprocalCutoff L a - C.expect (fun y => reciprocalCutoff L (f y)) x ≤
      (L / (L + a) ^ 2) * C.expect (fun y => (f y - a) ^ 2) x := by
  let a := C.expect f x
  have ha : 0 ≤ a := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hf y)
  have hpos : 0 < (L + a) ^ 2 := pow_pos (add_pos_of_pos_of_nonneg hL ha) _
  let D := L ^ 2 / (L + a) ^ 2
  let B := L / (L + a) ^ 2
  have hpoint (y : S) : reciprocalCutoff L a + D * (f y - a) - B * (f y - a) ^ 2 ≤
      reciprocalCutoff L (f y) := by
    rw [reciprocalCutoff_expansion hL ha (hf y)]
    apply sub_le_sub_left
    calc
      _ ≤ (L ^ 2 * (f y - a) ^ 2) / ((L + a) ^ 2 * L) :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_pos hpos hL) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf y)) hpos.le)
      _ = _ := by
        unfold B
        field_simp [hL.ne', hpos.ne']
  have htrack : (∑ y, C.P x y *
      (reciprocalCutoff L a + D * (f y - a) - B * (f y - a) ^ 2)) ≤
        C.expect (fun y => reciprocalCutoff L (f y)) x :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpoint y) (C.nonneg _ _)
  have hzero : (∑ y, C.P x y * (f y - a)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, C.row_sum, one_mul]
    exact sub_self a
  have hrw : (∑ y, C.P x y *
      (reciprocalCutoff L a + D * (f y - a) - B * (f y - a) ^ 2)) =
      reciprocalCutoff L a - B * C.expect (fun y => (f y - a) ^ 2) x := by
    have hh (y : S) :
        C.P x y * (reciprocalCutoff L a + D * (f y - a) - B * (f y - a) ^ 2) =
          C.P x y * reciprocalCutoff L a + D * (C.P x y * (f y - a)) -
            B * (C.P x y * (f y - a) ^ 2) := by ring
    have hconst : (∑ y, C.P x y * reciprocalCutoff L a) = reciprocalCutoff L a := by
      rw [← sum_mul, C.row_sum, one_mul]
    simp_rw [hh, sum_sub_distrib, sum_add_distrib, hconst, ← mul_sum, hzero, mul_zero, add_zero]
    rfl
  rw [hrw] at htrack
  change reciprocalCutoff L a - C.expect (fun y => reciprocalCutoff L (f y)) x ≤ _
  linarith [htrack]

theorem reciprocalCutoff_expect_ge_of_variance (C : FinChain S) (L R : ℝ) (hL : 0 < L)
    (f : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S)
    (hvar : C.expect (fun y => (f y - C.expect f x) ^ 2) x ≤ R * C.expect f x) :
    (1 - R / L) * reciprocalCutoff L (C.expect f x) ≤
      C.expect (fun y => reciprocalCutoff L (f y)) x := by
  let a := C.expect f x
  have ha : 0 ≤ a := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hf y)
  have hLa : 0 < L + a := add_pos_of_pos_of_nonneg hL ha
  have hR : 0 ≤ R * a := (sum_nonneg fun y _ =>
    mul_nonneg (C.nonneg _ _) (sq_nonneg _)).trans hvar
  have h := (reciprocalCutoff_mean_sub_expect_le C L hL f hf x).trans
    (mul_le_mul_of_nonneg_left hvar (div_nonneg hL.le (sq_nonneg _)))
  have hstep : L / (L + a) ^ 2 * (R * a) ≤ (R / L) * reciprocalCutoff L a := by
    calc
      _ ≤ (1 / (L + a)) * (R * a) := by
        apply mul_le_mul_of_nonneg_right _ hR
        apply (div_le_div_iff₀ (pow_pos hLa 2) hLa).2
        nlinarith [mul_nonneg ha hLa.le]
      _ = _ := by
        unfold reciprocalCutoff
        field_simp [hL.ne', hLa.ne']
  change (1 - R / L) * reciprocalCutoff L a ≤ _
  change reciprocalCutoff L a - _ ≤ L / (L + a) ^ 2 * (R * a) at h
  linarith [h.trans hstep]

end FinChain

end Rhone.MarkovChain
