/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.SteppingStoneFourier
public import Rhone.MarkovChain.Semigroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Two-dimensional discrete torus Fourier eigenvalues, Green sum, and mixing -/

@[expose] public section

namespace Rhone.Coalescent.Torus2DFourierGreen

open Finset Filter Topology MeasureTheory Rhone.Coalescent.SteppingStoneIBD
open Rhone.MarkovChain

noncomputable section

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
def torusDist (L : ℕ) (a : ZMod L) : ℕ := min a.val (L - a.val)

theorem torusDist_zero (L : ℕ) [NeZero L] : torusDist L 0 = 0 := by
  simp [torusDist]

theorem torusDist_neg (L : ℕ) [NeZero L] (a : ZMod L) : torusDist L (-a) = torusDist L a := by
  by_cases ha : a = 0
  · subst ha
    simp [torusDist]
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha (by
      rw [← ZMod.natCast_zmod_val a, h]
      simp)
    have hlt : a.val < L := ZMod.val_lt a
    have hneg : (-a).val = L - a.val := by
      rw [ZMod.neg_val]
      simp [ha]
    rw [torusDist, torusDist, hneg, Nat.sub_sub_self hlt.le, min_comm]

theorem torusDist_le_half (L : ℕ) [NeZero L] (a : ZMod L) : 2 * torusDist L a ≤ L := by
  have hlt : a.val < L := ZMod.val_lt a
  unfold torusDist
  omega

theorem torusDist_eq_zero_iff (L : ℕ) [NeZero L] (a : ZMod L) :
    torusDist L a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hlt : a.val < L := ZMod.val_lt a
    unfold torusDist at h
    have hv : a.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val a, hv]
    simp
  · rintro rfl
    exact torusDist_zero L

theorem torusDist_pos_of_ne_zero {L : ℕ} [NeZero L] {a : ZMod L} (ha : a ≠ 0) :
    0 < torusDist L a :=
  Nat.pos_of_ne_zero fun h => ha ((torusDist_eq_zero_iff L a).1 h)

theorem sin_pi_val_div_eq_sin_torusDist (L : ℕ) [NeZero L] (a : ZMod L) :
    Real.sin (Real.pi * (a.val : ℝ) / L) = Real.sin (Real.pi * (torusDist L a : ℝ) / L) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hlt : a.val ≤ L := (ZMod.val_lt a).le
  unfold torusDist
  rcases le_total a.val (L - a.val) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.cast_sub hlt]
    have heq : Real.pi * ((L : ℝ) - (a.val : ℝ)) / L =
        Real.pi - Real.pi * (a.val : ℝ) / L := by
      field_simp [hL.ne']
    rw [heq, Real.sin_pi_sub]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
def torus2Eig (L : ℕ) (k : FiniteTorus 2 L) : ℝ :=
  Real.sin (Real.pi * ((k 0).val : ℝ) / L) ^ 2 + Real.sin (Real.pi * ((k 1).val : ℝ) / L) ^ 2

theorem torus2Eig_nonneg (L : ℕ) (k : FiniteTorus 2 L) : 0 ≤ torus2Eig L k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem torus2Eig_le_two (L : ℕ) (k : FiniteTorus 2 L) : torus2Eig L k ≤ 2 := by
  have h0 : Real.sin (Real.pi * ((k 0).val : ℝ) / L) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h1 : Real.sin (Real.pi * ((k 1).val : ℝ) / L) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  unfold torus2Eig
  linarith

theorem torus2Eig_zero (L : ℕ) [NeZero L] : torus2Eig L 0 = 0 := by
  simp [torus2Eig]

theorem torus2Eig_eq_torusDist (L : ℕ) [NeZero L] (k : FiniteTorus 2 L) :
    torus2Eig L k =
      Real.sin (Real.pi * (torusDist L (k 0) : ℝ) / L) ^ 2 +
        Real.sin (Real.pi * (torusDist L (k 1) : ℝ) / L) ^ 2 := by
  unfold torus2Eig
  rw [sin_pi_val_div_eq_sin_torusDist, sin_pi_val_div_eq_sin_torusDist]

theorem torus2Eig_lower_bound (L : ℕ) [NeZero L] (k : FiniteTorus 2 L) :
    (4 : ℝ) * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) / (L : ℝ) ^ 2) ≤
      torus2Eig L k := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hcoord (i : Fin 2) :
      (2 : ℝ) * (torusDist L (k i) : ℝ) / L ≤ Real.sin (Real.pi * (torusDist L (k i) : ℝ) / L) := by
    have h0 : 0 ≤ Real.pi * (torusDist L (k i) : ℝ) / L := by positivity
    have hle : Real.pi * (torusDist L (k i) : ℝ) / L ≤ Real.pi / 2 := by
      have hd : (2 : ℝ) * (torusDist L (k i) : ℝ) ≤ L := by exact_mod_cast torusDist_le_half L (k i)
      rw [div_le_div_iff₀ hL two_pos]
      nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin h0 hle
    have heq : 2 / Real.pi * (Real.pi * (torusDist L (k i) : ℝ) / L) =
        2 * (torusDist L (k i) : ℝ) / L := by
      field_simp [Real.pi_pos.ne', hL.ne']
    rwa [heq] at hj
  have hsq (i : Fin 2) :
      (4 : ℝ) * ((torusDist L (k i) : ℝ) ^ 2 / (L : ℝ) ^ 2) ≤
        Real.sin (Real.pi * (torusDist L (k i) : ℝ) / L) ^ 2 := by
    have hnn : 0 ≤ (2 : ℝ) * (torusDist L (k i) : ℝ) / L := by positivity
    have := pow_le_pow_left₀ hnn (hcoord i) 2
    calc
      (4 : ℝ) * ((torusDist L (k i) : ℝ) ^ 2 / (L : ℝ) ^ 2) =
          ((2 : ℝ) * (torusDist L (k i) : ℝ) / L) ^ 2 := by ring
      _ ≤ _ := this
  rw [torus2Eig_eq_torusDist]
  have h0 := hsq 0
  have h1 := hsq 1
  linarith [show (4 : ℝ) * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) /
      (L : ℝ) ^ 2) = (4 : ℝ) * ((torusDist L (k 0) : ℝ) ^ 2 / (L : ℝ) ^ 2) +
      (4 : ℝ) * ((torusDist L (k 1) : ℝ) ^ 2 / (L : ℝ) ^ 2) by ring]

theorem torus2Eig_upper_bound (L : ℕ) [NeZero L] (k : FiniteTorus 2 L) :
    torus2Eig L k ≤
      Real.pi ^ 2 *
        (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) / (L : ℝ) ^ 2) := by
  have hsq (i : Fin 2) :
      Real.sin (Real.pi * (torusDist L (k i) : ℝ) / L) ^ 2 ≤
        (Real.pi * (torusDist L (k i) : ℝ) / L) ^ 2 := by
    have ha := Real.abs_sin_le_abs (x := Real.pi * (torusDist L (k i) : ℝ) / L)
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * _ / L)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [torus2Eig_eq_torusDist]
  have h0 := hsq 0
  have h1 := hsq 1
  calc
    _ ≤ (Real.pi * (torusDist L (k 0) : ℝ) / L) ^ 2 +
          (Real.pi * (torusDist L (k 1) : ℝ) / L) ^ 2 := add_le_add h0 h1
    _ = _ := by ring

theorem torus2Eig_pos_of_ne_zero {L : ℕ} [NeZero L] {k : FiniteTorus 2 L} (hk : k ≠ 0) :
    0 < torus2Eig L k := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hex : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
  have hpos : (0 : ℝ) < (torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2 := by
    rcases hex with h0 | h1
    · have hp : (0 : ℝ) < torusDist L (k 0) := Nat.cast_pos.2 (torusDist_pos_of_ne_zero h0)
      positivity
    · have hp : (0 : ℝ) < torusDist L (k 1) := Nat.cast_pos.2 (torusDist_pos_of_ne_zero h1)
      positivity
  exact lt_of_lt_of_le (by positivity) (torus2Eig_lower_bound L k)

theorem torus2Eig_ge_four_div_sq {L : ℕ} [NeZero L] {k : FiniteTorus 2 L} (hk : k ≠ 0) :
    (4 : ℝ) / (L : ℝ) ^ 2 ≤ torus2Eig L k := by
  have hex : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
  have hge : (1 : ℝ) ≤ (torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2 := by
    rcases hex with h0 | h1
    · have h1' : (1 : ℝ) ≤ torusDist L (k 0) := by exact_mod_cast torusDist_pos_of_ne_zero h0
      nlinarith [sq_nonneg (torusDist L (k 1) : ℝ)]
    · have h1' : (1 : ℝ) ≤ torusDist L (k 1) := by exact_mod_cast torusDist_pos_of_ne_zero h1
      nlinarith [sq_nonneg (torusDist L (k 0) : ℝ)]
  calc
    (4 : ℝ) / (L : ℝ) ^ 2 = (4 : ℝ) * (1 / (L : ℝ) ^ 2) := by ring
    _ ≤ (4 : ℝ) * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) / (L : ℝ) ^ 2) := by
      gcongr
    _ ≤ torus2Eig L k := torus2Eig_lower_bound L k

section Characters

def torus1Char (L : ℕ) [NeZero L] (k x : ZMod L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val * x.val : ℕ) : ℂ) / (L : ℂ))

private theorem cexp_two_pi_I_nat_div_eq_of_modEq {L : ℕ} [NeZero L] {a b : ℕ}
    (h : a ≡ b [MOD L]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (L : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (L : ℂ)) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (a : ℤ) - (b : ℤ) = q * (L : ℤ) := by
    have hdvd : (L : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
      Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 h.symm)
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by linarith⟩
  have hqC : (a : ℂ) - (b : ℂ) = (q : ℂ) * (L : ℂ) := by exact_mod_cast hq
  have hexp : 2 * Real.pi * Complex.I * (a : ℂ) / (L : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) / (L : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hL' : (L : ℂ) ≠ 0 := hL
    field_simp [hL']
    have hmul : (a : ℂ) = (b : ℂ) + (q : ℂ) * (L : ℂ) := by linear_combination hqC
    rw [hmul]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem torus1Char_add (L : ℕ) [NeZero L] (k x y : ZMod L) :
    torus1Char L k (x + y) = torus1Char L k x * torus1Char L k y := by
  unfold torus1Char
  rw [← Complex.exp_add]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have harg : 2 * Real.pi * Complex.I * ((k.val * x.val : ℕ) : ℂ) / (L : ℂ) +
      2 * Real.pi * Complex.I * ((k.val * y.val : ℕ) : ℂ) / (L : ℂ) =
      2 * Real.pi * Complex.I * ((k.val * x.val + k.val * y.val : ℕ) : ℂ) / (L : ℂ) := by
    push_cast
    field_simp [hL]
  rw [harg]
  apply cexp_two_pi_I_nat_div_eq_of_modEq
  have hxy : (x + y).val ≡ x.val + y.val [MOD L] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ L
  simpa only [mul_add] using hxy.mul_left k.val

theorem torus1Char_zero_right (L : ℕ) [NeZero L] (k : ZMod L) : torus1Char L k 0 = 1 := by
  simp [torus1Char]

theorem torus1Char_zero_left (L : ℕ) [NeZero L] (x : ZMod L) : torus1Char L 0 x = 1 := by
  simp [torus1Char]

theorem torus1Char_symm (L : ℕ) [NeZero L] (k x : ZMod L) :
    torus1Char L k x = torus1Char L x k := by
  simp [torus1Char, mul_comm]

theorem torus1Char_norm (L : ℕ) [NeZero L] (k x : ZMod L) : ‖torus1Char L k x‖ = 1 := by
  unfold torus1Char
  have harg : 2 * Real.pi * Complex.I * ((k.val * x.val : ℕ) : ℂ) / (L : ℂ) =
      ((2 * Real.pi * ((k.val * x.val : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem torus1Char_neg_eq_conj (L : ℕ) [NeZero L] (k x : ZMod L) :
    torus1Char L k (-x) = star (torus1Char L k x) := by
  have hmul : torus1Char L k x * torus1Char L k (-x) = 1 := by
    rw [← torus1Char_add, add_neg_cancel, torus1Char_zero_right]
  have hnorm : torus1Char L k x * star (torus1Char L k x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, torus1Char_norm, one_pow,
      Complex.ofReal_one]
  have hne : torus1Char L k x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hnorm.symm)

theorem torus1Char_add_neg_one (L : ℕ) [NeZero L] (k : ZMod L) :
    torus1Char L k 1 + torus1Char L k (-1) =
      ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / L) : ℝ) : ℂ) := by
  have h1 : torus1Char L k 1 =
      Complex.exp (((2 * Real.pi * (k.val : ℝ) / L : ℝ) : ℂ) * Complex.I) := by
    unfold torus1Char
    by_cases hL1 : L = 1
    · subst hL1
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp
    · have : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
      have h1v : (1 : ZMod L).val = 1 := ZMod.val_one L
      rw [h1v, mul_one]
      congr 1
      push_cast
      ring
  have h2 : torus1Char L k (-1) =
      Complex.exp (-(((2 * Real.pi * (k.val : ℝ) / L : ℝ) : ℂ) * Complex.I)) := by
    rw [torus1Char_neg_eq_conj, h1, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  ring

theorem torus1Char_one_ne_one {L : ℕ} [NeZero L] {k : ZMod L} (hk : k ≠ 0) :
    torus1Char L k 1 ≠ 1 := by
  intro h
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : L ≠ 1 := by
    intro h1
    subst h1
    exact hk (Subsingleton.elim _ _)
  have : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
  have h1v : (1 : ZMod L).val = 1 := ZMod.val_one L
  have hpos : 0 < k.val := Nat.pos_of_ne_zero fun hv => hk (by
    rw [← ZMod.natCast_zmod_val k, hv]
    simp)
  have hlt : k.val < L := ZMod.val_lt k
  unfold torus1Char at h
  rw [h1v, mul_one] at h
  have harg : 2 * Real.pi * Complex.I * (k.val : ℂ) / (L : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
  have hmR : 2 * Real.pi * (k.val : ℝ) / (L : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hC : ((2 * Real.pi * (k.val : ℝ) / (L : ℝ) : ℝ) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, mul_assoc]
        using hm
    exact Complex.ofReal_injective hC
  have hdiv : (k.val : ℝ) / (L : ℝ) = (m : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2pi
    calc
      2 * Real.pi * ((k.val : ℝ) / (L : ℝ)) = 2 * Real.pi * (k.val : ℝ) / (L : ℝ) := by ring
      _ = (m : ℝ) * (2 * Real.pi) := hmR
      _ = 2 * Real.pi * (m : ℝ) := by ring
  have hgt0 : (0 : ℝ) < (m : ℝ) := by rw [← hdiv]; positivity
  have hlt1 : (m : ℝ) < 1 := by
    rw [← hdiv, div_lt_one hL]
    exact_mod_cast hlt
  have hm1 : (0 : ℤ) < m := by exact_mod_cast hgt0
  have hm2 : m < 1 := by exact_mod_cast hlt1
  omega

theorem sum_torus1Char (L : ℕ) [NeZero L] (k : ZMod L) :
    ∑ x : ZMod L, torus1Char L k x = if k = 0 then (L : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [torus1Char_zero_left]
  · rw [ite_eq_right hk]
    have hshift : torus1Char L k 1 * ∑ x : ZMod L, torus1Char L k x =
        ∑ x : ZMod L, torus1Char L k x := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod L, torus1Char L k 1 * torus1Char L k x =
            ∑ x : ZMod L, torus1Char L k (x + 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [torus1Char_add, mul_comm]
        _ = ∑ x : ZMod L, torus1Char L k x :=
          Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (torus1Char L k)
    have hne : torus1Char L k 1 - 1 ≠ 0 := sub_ne_zero.2 (torus1Char_one_ne_one hk)
    apply mul_left_cancel₀ hne
    linear_combination hshift

theorem norm_one_sub_torus1Char_one (L : ℕ) [NeZero L] (z : ZMod L) :
    ‖(1 : ℂ) - torus1Char L z 1‖ = 2 * Real.sin (Real.pi * (torusDist L z : ℝ) / L) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (torusDist L z : ℝ) / L) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hd : (2 : ℝ) * (torusDist L z : ℝ) ≤ L := by exact_mod_cast torusDist_le_half L z
      rw [div_le_iff₀ hL]
      nlinarith [Real.pi_pos]
  have hsq : ‖(1 : ℂ) - torus1Char L z 1‖ ^ 2 =
      (2 * Real.sin (Real.pi * (torusDist L z : ℝ) / L)) ^ 2 := by
    have hc : ((‖(1 : ℂ) - torus1Char L z 1‖ ^ 2 : ℝ) : ℂ) =
        ((1 : ℂ) - torus1Char L z 1) * star ((1 : ℂ) - torus1Char L z 1) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmul : ((1 : ℂ) - torus1Char L z 1) * star ((1 : ℂ) - torus1Char L z 1) =
        2 - (torus1Char L z 1 + torus1Char L z (-1)) := by
      rw [star_sub, star_one, ← torus1Char_neg_eq_conj]
      have h1 : torus1Char L z 1 * torus1Char L z (-1) = 1 := by
        rw [← torus1Char_add, add_neg_cancel, torus1Char_zero_right]
      linear_combination h1
    rw [hmul, torus1Char_add_neg_one] at hc
    have hR : ‖(1 : ℂ) - torus1Char L z 1‖ ^ 2 =
        2 - 2 * Real.cos (2 * Real.pi * (z.val : ℝ) / L) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_sub, Complex.ofReal_ofNat] using hc
    rw [hR, ← sin_pi_val_div_eq_sin_torusDist]
    have h2 : 2 * Real.pi * (z.val : ℝ) / L = 2 * (Real.pi * (z.val : ℝ) / L) := by ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (z.val : ℝ) / L)]
  have hnn1 : 0 ≤ ‖(1 : ℂ) - torus1Char L z 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * Real.sin (Real.pi * (torusDist L z : ℝ) / L) := by positivity
  nlinarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
def torus2Char (L : ℕ) [NeZero L] (k : FiniteTorus 2 L) : AddChar (FiniteTorus 2 L) ℂ where
  toFun x := torus1Char L (k 0) (x 0) * torus1Char L (k 1) (x 1)
  map_zero_eq_one' := by simp [torus1Char_zero_right]
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, torus1Char_add]
    ring

theorem torus2Char_apply (L : ℕ) [NeZero L] (k x : FiniteTorus 2 L) :
    torus2Char L k x = torus1Char L (k 0) (x 0) * torus1Char L (k 1) (x 1) := rfl

theorem torus2Char_norm (L : ℕ) [NeZero L] (k x : FiniteTorus 2 L) : ‖torus2Char L k x‖ = 1 := by
  rw [torus2Char_apply, norm_mul, torus1Char_norm, torus1Char_norm, mul_one]

theorem torus2Char_symm (L : ℕ) [NeZero L] (k x : FiniteTorus 2 L) :
    torus2Char L k x = torus2Char L x k := by
  simp [torus2Char_apply, torus1Char_symm]

theorem torus2Char_zero_left (L : ℕ) [NeZero L] (x : FiniteTorus 2 L) :
    torus2Char L 0 x = 1 := by
  simp [torus2Char_apply, torus1Char_zero_left]

theorem torus2Char_add_left (L : ℕ) [NeZero L] (k l x : FiniteTorus 2 L) :
    torus2Char L (k + l) x = torus2Char L k x * torus2Char L l x := by
  rw [torus2Char_symm L (k + l) x, (torus2Char L x).map_add_eq_mul, torus2Char_symm L x k,
    torus2Char_symm L x l]

theorem torus2Char_neg_right (L : ℕ) [NeZero L] (k x : FiniteTorus 2 L) :
    torus2Char L k (-x) = star (torus2Char L k x) := by
  simp [torus2Char_apply, torus1Char_neg_eq_conj]

theorem sum_torus2Char (L : ℕ) [NeZero L] (k : FiniteTorus 2 L) :
    ∑ x : FiniteTorus 2 L, torus2Char L k x = if k = 0 then (L : ℂ) ^ 2 else 0 := by
  let e : FiniteTorus 2 L ≃ ZMod L × ZMod L :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun x => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hsum : ∑ x : FiniteTorus 2 L, torus2Char L k x =
      (∑ x0 : ZMod L, torus1Char L (k 0) x0) * (∑ x1 : ZMod L, torus1Char L (k 1) x1) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hsum, sum_torus1Char, sum_torus1Char]
  by_cases h0 : k 0 = 0
  · by_cases h1 : k 1 = 0
    · have hk : k = 0 := funext fun i => by fin_cases i <;> [exact h0; exact h1]
      simp [hk, pow_two]
    · have hk : k ≠ 0 := fun h => h1 (congrFun h 1)
      simp [h0, h1, hk]
  · have hk : k ≠ 0 := fun h => h0 (congrFun h 0)
    simp [h0, hk]

theorem torus2_fourier_inversion (L : ℕ) [NeZero L] (f : FiniteTorus 2 L → ℂ)
    (x : FiniteTorus 2 L) :
    ((L : ℂ) ^ 2) * f x = ∑ k : FiniteTorus 2 L,
      (∑ y : FiniteTorus 2 L, f y * torus2Char L k (-y)) * torus2Char L k x := by
  have h1 : ∑ k : FiniteTorus 2 L,
      (∑ y : FiniteTorus 2 L, f y * torus2Char L k (-y)) * torus2Char L k x =
      ∑ y : FiniteTorus 2 L, f y * ∑ k : FiniteTorus 2 L, torus2Char L k (x - y) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [sub_eq_add_neg, (torus2Char L k).map_add_eq_mul, mul_comm]
  rw [h1]
  have h2 (y : FiniteTorus 2 L) : ∑ k : FiniteTorus 2 L, torus2Char L k (x - y) =
      if x = y then (L : ℂ) ^ 2 else 0 := by
    have hs : ∑ k : FiniteTorus 2 L, torus2Char L k (x - y) =
        ∑ k : FiniteTorus 2 L, torus2Char L (x - y) k :=
      Finset.sum_congr rfl fun k _ => torus2Char_symm L k (x - y)
    rw [hs, sum_torus2Char]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
      simp [hxy, hne]
  simp_rw [h2]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem torus2_parseval (L : ℕ) [NeZero L] (c : FiniteTorus 2 L → ℂ) :
    ((L : ℝ) ^ 2) * ∑ x : FiniteTorus 2 L,
        ‖((L : ℂ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, c k * torus2Char L k x‖ ^ 2 =
      ∑ k : FiniteTorus 2 L, ‖c k‖ ^ 2 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hL
  have hC : (((L : ℝ) ^ 2 * ∑ x : FiniteTorus 2 L,
      ‖((L : ℂ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, c k * torus2Char L k x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k : FiniteTorus 2 L, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hnormsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    simp_rw [hnormsq]
    have hterm (x : FiniteTorus 2 L) :
        (((L : ℂ) ^ 2)⁻¹ * ∑ k, c k * torus2Char L k x) *
          star (((L : ℂ) ^ 2)⁻¹ * ∑ k, c k * torus2Char L k x) =
        (((L : ℂ) ^ 2)⁻¹ * ((L : ℂ) ^ 2)⁻¹) *
          ∑ k, ∑ l, (c k * star (c l)) * torus2Char L (k - l) x := by
      have hLstar : star (((L : ℂ) ^ 2)⁻¹) = ((L : ℂ) ^ 2)⁻¹ := by simp
      rw [star_mul', hLstar, star_sum]
      calc
        (((L : ℂ) ^ 2)⁻¹ * ∑ k, c k * torus2Char L k x) *
            (((L : ℂ) ^ 2)⁻¹ * ∑ l, star (c l * torus2Char L l x)) =
            (((L : ℂ) ^ 2)⁻¹ * ((L : ℂ) ^ 2)⁻¹) *
              ((∑ k, c k * torus2Char L k x) * ∑ l, star (c l) * star (torus2Char L l x)) := by
          simp_rw [star_mul']
          ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hsub : torus2Char L (k - l) x =
              torus2Char L k x * star (torus2Char L l x) := by
            rw [sub_eq_add_neg, torus2Char_add_left, torus2Char_symm L (-l) x,
              torus2Char_neg_right, torus2Char_symm L x l]
          rw [hsub]
          ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (k : FiniteTorus 2 L) :
        ∑ x : FiniteTorus 2 L, ∑ l : FiniteTorus 2 L,
          (c k * star (c l)) * torus2Char L (k - l) x = (L : ℂ) ^ 2 * (c k * star (c k)) := by
      rw [Finset.sum_comm]
      have hkl (l : FiniteTorus 2 L) :
          ∑ x : FiniteTorus 2 L, (c k * star (c l)) * torus2Char L (k - l) x =
            if k = l then (L : ℂ) ^ 2 * (c k * star (c l)) else 0 := by
        rw [← Finset.mul_sum, sum_torus2Char]
        by_cases hkl : k = l
        · subst hkl
          simp [mul_comm]
        · have hne : k - l ≠ 0 := sub_ne_zero.2 hkl
          simp [hkl, hne]
      simp_rw [hkl]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [Ne.symm hlk]
      · simp
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [hL2]
    simp
  exact Complex.ofReal_injective hC

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem nearestNeighborSymbol_torus2Char (L : ℕ) [NeZero L] (m : ℝ) (k : FiniteTorus 2 L) :
    nearestNeighborSymbol 2 L m (torus2Char L k) = ((1 - m * torus2Eig L k : ℝ) : ℂ) := by
  unfold nearestNeighborSymbol
  have hu0 : torus2Char L k (torusUnit 2 L 0) = torus1Char L (k 0) 1 := by
    simp [torus2Char_apply, torusUnit, torus1Char_zero_right]
  have hu0n : torus2Char L k (-torusUnit 2 L 0) = torus1Char L (k 0) (-1) := by
    simp [torus2Char_apply, torusUnit, torus1Char_zero_right]
  have hu1 : torus2Char L k (torusUnit 2 L 1) = torus1Char L (k 1) 1 := by
    simp [torus2Char_apply, torusUnit, torus1Char_zero_right]
  have hu1n : torus2Char L k (-torusUnit 2 L 1) = torus1Char L (k 1) (-1) := by
    simp [torus2Char_apply, torusUnit, torus1Char_zero_right]
  rw [Fin.sum_univ_two, hu0, hu0n, hu1, hu1n, torus1Char_add_neg_one, torus1Char_add_neg_one]
  have hcos (a : ZMod L) :
      Real.cos (2 * Real.pi * (a.val : ℝ) / L) =
        1 - 2 * Real.sin (Real.pi * (a.val : ℝ) / L) ^ 2 := by
    have h2 : 2 * Real.pi * (a.val : ℝ) / L = 2 * (Real.pi * (a.val : ℝ) / L) := by ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (a.val : ℝ) / L)]
  rw [hcos (k 0), hcos (k 1)]
  unfold torus2Eig
  push_cast
  ring

theorem torus2Char_injective (L : ℕ) [NeZero L] : Function.Injective (torus2Char L) := by
  intro k l h
  ext i
  have hi : torus2Char L (k - l) (torusUnit 2 L i) = 1 := by
    have h1 := congrArg (fun χ : AddChar (FiniteTorus 2 L) ℂ => χ (torusUnit 2 L i)) h
    have h2 : torus2Char L (k - l) (torusUnit 2 L i) * torus2Char L l (torusUnit 2 L i) =
        torus2Char L l (torusUnit 2 L i) := by
      rw [← torus2Char_add_left, sub_add_cancel, h1]
    have hne : torus2Char L l (torusUnit 2 L i) ≠ 0 := by
      intro hz
      have := torus2Char_norm L l (torusUnit 2 L i)
      rw [hz, norm_zero] at this
      exact zero_ne_one this
    exact mul_right_cancel₀ hne (by simpa using h2)
  have hval : torus1Char L (k i - l i) 1 = 1 := by
    fin_cases i
    · simpa [torus2Char_apply, torusUnit, torus1Char_zero_right] using hi
    · simpa [torus2Char_apply, torusUnit, torus1Char_zero_right] using hi
  by_contra hne
  exact torus1Char_one_ne_one (sub_ne_zero.2 hne) hval

end Characters

section GreenSumAsymptotic

private theorem sin_sq_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := by
  rcases hx0.eq_or_lt with rfl | hpos
  · simp
  · have hcube : x - x ^ 3 / 6 ≤ Real.sin x := (Real.sin_gt_sub_cube hpos).le
    have hnn : 0 ≤ x - x ^ 3 / 6 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hx2 : x ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have hsq : (x - x ^ 3 / 6) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ hnn hcube 2
    nlinarith [sq_nonneg (x ^ 3)]

theorem inv_torus2Eig_sub_le (L : ℕ) [NeZero L] {k : FiniteTorus 2 L} (hk : k ≠ 0) :
    0 ≤ (torus2Eig L k)⁻¹ -
        (L : ℝ) ^ 2 / (Real.pi ^ 2 * ((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2)) ∧
      (torus2Eig L k)⁻¹ -
        (L : ℝ) ^ 2 / (Real.pi ^ 2 * ((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2)) ≤
        Real.pi ^ 2 / 12 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set x0 : ℝ := Real.pi * (torusDist L (k 0) : ℝ) / L
  set x1 : ℝ := Real.pi * (torusDist L (k 1) : ℝ) / L
  set u : ℝ := x0 ^ 2 + x1 ^ 2
  set v : ℝ := torus2Eig L k
  have hx0_nn : 0 ≤ x0 := by positivity
  have hx1_nn : 0 ≤ x1 := by positivity
  have hx0_le : x0 ≤ Real.pi / 2 := by
    have hd : (2 : ℝ) * (torusDist L (k 0) : ℝ) ≤ L := by exact_mod_cast torusDist_le_half L (k 0)
    rw [div_le_div_iff₀ hL two_pos]
    nlinarith [Real.pi_pos]
  have hx1_le : x1 ≤ Real.pi / 2 := by
    have hd : (2 : ℝ) * (torusDist L (k 1) : ℝ) ≤ L := by exact_mod_cast torusDist_le_half L (k 1)
    rw [div_le_div_iff₀ hL two_pos]
    nlinarith [Real.pi_pos]
  have hv_pos : 0 < v := torus2Eig_pos_of_ne_zero hk
  have hu_eq : u = Real.pi ^ 2 * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) /
      (L : ℝ) ^ 2) := by
    dsimp [u, x0, x1]
    ring
  have hv_le_u : v ≤ u := hu_eq ▸ torus2Eig_upper_bound L k
  have hu_pos : 0 < u := hv_pos.trans_le hv_le_u
  have hv_ge : (4 / Real.pi ^ 2) * u ≤ v := by
    have hlow := torus2Eig_lower_bound L k
    calc
      (4 / Real.pi ^ 2) * u =
          4 * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) / (L : ℝ) ^ 2) := by
        rw [hu_eq]
        field_simp [Real.pi_pos.ne']
      _ ≤ v := hlow
  have hinv_u : u⁻¹ = (L : ℝ) ^ 2 / (Real.pi ^ 2 *
      ((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2)) := by
    rw [hu_eq]
    field_simp [Real.pi_pos.ne', hL.ne']
  rw [← hinv_u]
  constructor
  · exact sub_nonneg.2 (inv_anti₀ hv_pos hv_le_u)
  · have hdiff : u - v ≤ u ^ 2 / 3 := by
      have hv_eq : v = Real.sin x0 ^ 2 + Real.sin x1 ^ 2 := torus2Eig_eq_torusDist L k
      have h0 := sin_sq_sub_le hx0_nn hx0_le
      have h1 := sin_sq_sub_le hx1_nn hx1_le
      have h4 : x0 ^ 4 + x1 ^ 4 ≤ (x0 ^ 2 + x1 ^ 2) ^ 2 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
      dsimp [u]
      rw [hv_eq]
      linarith
    have hsub : v⁻¹ - u⁻¹ = (u - v) / (u * v) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hsub, div_le_iff₀ (mul_pos hu_pos hv_pos)]
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have hmul : (4 / Real.pi ^ 2) * u ^ 2 ≤ u * v := by nlinarith
    have hconst : Real.pi ^ 2 / 12 * ((4 / Real.pi ^ 2) * u ^ 2) = u ^ 2 / 3 := by
      field_simp [Real.pi_pos.ne']
      ring
    nlinarith

private theorem integral_sqrt_sub_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.sqrt (n : ℝ), Real.sqrt ((n : ℝ) - x ^ 2) = Real.pi / 4 * (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    set r : ℝ := Real.sqrt (n : ℝ)
    have hr_pos : 0 < r := Real.sqrt_pos.2 hn_pos
    have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    let u : ℝ → ℝ := fun θ => r * Real.sin θ
    let u' : ℝ → ℝ := fun θ => r * Real.cos θ
    have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := fun θ _ =>
      (Real.hasDerivAt_sin θ).const_mul r
    have hu' : ContinuousOn u' (Set.uIcc (0 : ℝ) (Real.pi / 2)) :=
      (continuous_const.mul Real.continuous_cos).continuousOn
    have hf : Continuous (fun x : ℝ => Real.sqrt ((n : ℝ) - x ^ 2)) := by fun_prop
    have hcomp := intervalIntegral.integral_comp_mul_deriv hu hu' hf
    have hu0 : u 0 = 0 := by simp [u]
    have hupi : u (Real.pi / 2) = r := by simp [u]
    rw [hu0, hupi] at hcomp
    rw [← hcomp]
    have heq : Set.EqOn (fun θ => ((fun x : ℝ => Real.sqrt ((n : ℝ) - x ^ 2)) ∘ u) θ * u' θ)
        (fun θ => (n : ℝ) * Real.cos θ ^ 2) (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hsub : (n : ℝ) - (u θ) ^ 2 = (r * Real.cos θ) ^ 2 := by
        dsimp [u]
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith [hr_sq]
      simp only [Function.comp_apply]
      rw [hsub, Real.sqrt_sq (mul_nonneg hr_pos.le hcos)]
      dsimp only [u']
      nlinarith [hr_sq]
    have hint : ∫ θ in (0 : ℝ)..Real.pi / 2,
          ((fun x : ℝ => Real.sqrt ((n : ℝ) - x ^ 2)) ∘ u) θ * u' θ =
        ∫ θ in (0 : ℝ)..Real.pi / 2, (n : ℝ) * Real.cos θ ^ 2 :=
      intervalIntegral.integral_congr heq
    rw [hint, intervalIntegral.integral_const_mul, integral_cos_sq]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    ring

def gaussCircleCount (n : ℕ) : ℕ :=
  1 + 4 * Nat.sqrt n + 4 * ∑ j ∈ Finset.Icc 1 (Nat.sqrt n), Nat.sqrt (n - j ^ 2)

theorem abs_gaussCircleCount_sub_pi_mul_le (n : ℕ) :
    |(gaussCircleCount n : ℝ) - Real.pi * (n : ℝ)| ≤ 4 * Real.sqrt (n : ℝ) + 1 := by
  set m : ℕ := Nat.sqrt n
  set g : ℝ → ℝ := fun x => Real.sqrt ((n : ℝ) - x ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int (a b : ℝ) : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable a b
  have hg_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → g y ≤ g x := fun x y hx hxy => by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hmlt : (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by
    exact_mod_cast Nat.sqrt_le' n)
  have hstep_le (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      g (j : ℝ) ≤ ∫ x in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g x := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    have hlen : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hj1]
      simp
    calc
      g (j : ℝ) = ∫ _ in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g (j : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
      _ ≤ ∫ x in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g x := by
        apply intervalIntegral.integral_mono_on hle (intervalIntegrable_const) (hg_int _ _)
        intro x hx
        exact hg_anti x j (le_trans (Nat.cast_nonneg _) hx.1) hx.2
  have hstep_ge (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      ∫ x in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g x ≤ g ((j - 1 : ℕ) : ℝ) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    have hlen : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hj1]
      simp
    calc
      ∫ x in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g x ≤
          ∫ _ in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g ((j - 1 : ℕ) : ℝ) := by
        apply intervalIntegral.integral_mono_on hle (hg_int _ _) (intervalIntegrable_const)
        intro x hx
        exact hg_anti ((j - 1 : ℕ) : ℝ) x (Nat.cast_nonneg _) hx.1
      _ = g ((j - 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  have hsum_int : ∑ j ∈ Finset.Icc 1 m, ∫ x in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g x =
      ∫ x in (0 : ℝ)..(m : ℝ), g x := by
    clear hstep_le hstep_ge hmlt
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
      simp only [Nat.add_sub_cancel]
      exact intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)
  have hsum_upper : ∑ j ∈ Finset.Icc 1 m, g (j : ℝ) ≤ Real.pi / 4 * (n : ℝ) := by
    have htail : 0 ≤ ∫ x in (m : ℝ)..Real.sqrt (n : ℝ), g x :=
      intervalIntegral.integral_nonneg hmlt fun _ _ => Real.sqrt_nonneg _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 m) (hg_int m (Real.sqrt (n : ℝ)))
    calc
      ∑ j ∈ Finset.Icc 1 m, g (j : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 m, ∫ x in ((j - 1 : ℕ) : ℝ)..(j : ℝ), g x :=
        Finset.sum_le_sum hstep_le
      _ = ∫ x in (0 : ℝ)..(m : ℝ), g x := hsum_int
      _ ≤ ∫ x in (0 : ℝ)..Real.sqrt (n : ℝ), g x := by linarith
      _ = Real.pi / 4 * (n : ℝ) := integral_sqrt_sub_sq n
  have hsum_lower : Real.pi / 4 * (n : ℝ) - Real.sqrt (n : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 m, g (j : ℝ) := by
    have htail : ∫ x in (m : ℝ)..Real.sqrt (n : ℝ), g x ≤ g (m : ℝ) := by
      have hm1 : Real.sqrt (n : ℝ) - (m : ℝ) ≤ 1 := by
        have hlt : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' n
        have hltR : Real.sqrt (n : ℝ) < (m : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]
          exact_mod_cast hlt
        linarith
      calc
        ∫ x in (m : ℝ)..Real.sqrt (n : ℝ), g x ≤
            ∫ _ in (m : ℝ)..Real.sqrt (n : ℝ), g (m : ℝ) := by
          apply intervalIntegral.integral_mono_on hmlt (hg_int _ _) (intervalIntegrable_const)
          intro x hx
          exact hg_anti m x (Nat.cast_nonneg _) hx.1
        _ = (Real.sqrt (n : ℝ) - (m : ℝ)) * g (m : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * g (m : ℝ) := mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg _)
        _ = g (m : ℝ) := one_mul _
    have hshift : ∑ j ∈ Finset.Icc 1 m, g ((j - 1 : ℕ) : ℝ) + g (m : ℝ) =
        g 0 + ∑ j ∈ Finset.Icc 1 m, g (j : ℝ) := by
      clear hstep_le hstep_ge hmlt hsum_int hsum_upper htail
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_Icc_succ_top (Nat.succ_pos k)]
        simp only [Nat.add_sub_cancel]
        linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 m) (hg_int m (Real.sqrt (n : ℝ)))
    have hg0 : g 0 = Real.sqrt (n : ℝ) := by simp [g]
    have h1 : ∫ x in (0 : ℝ)..(m : ℝ), g x ≤ ∑ j ∈ Finset.Icc 1 m, g ((j - 1 : ℕ) : ℝ) :=
      hsum_int ▸ Finset.sum_le_sum hstep_ge
    linarith [integral_sqrt_sub_sq n]
  have hfloor_le (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      (Nat.sqrt (n - j ^ 2) : ℝ) ≤ g (j : ℝ) := by
    have hj2 : j ^ 2 ≤ n := by
      have hjm : j ≤ m := (Finset.mem_Icc.1 hj).2
      exact (Nat.pow_le_pow_left hjm 2).trans (Nat.sqrt_le' n)
    apply Real.le_sqrt_of_sq_le
    have hsub : ((n - j ^ 2 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) ^ 2 := by
      rw [Nat.cast_sub hj2, Nat.cast_pow]
    rw [← hsub]
    exact_mod_cast Nat.sqrt_le' (n - j ^ 2)
  have hfloor_ge (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      g (j : ℝ) - 1 ≤ (Nat.sqrt (n - j ^ 2) : ℝ) := by
    have hj2 : j ^ 2 ≤ n := by
      have hjm : j ≤ m := (Finset.mem_Icc.1 hj).2
      exact (Nat.pow_le_pow_left hjm 2).trans (Nat.sqrt_le' n)
    have hlt : n - j ^ 2 < (Nat.sqrt (n - j ^ 2) + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have hltR : g (j : ℝ) < (Nat.sqrt (n - j ^ 2) : ℝ) + 1 := by
      dsimp [g]
      have hsub : ((n - j ^ 2 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) ^ 2 := by
        rw [Nat.cast_sub hj2, Nat.cast_pow]
      rw [← hsub, Real.sqrt_lt' (by positivity)]
      exact_mod_cast hlt
    linarith
  have hcard_Icc : (Finset.Icc 1 m).card = m := by simp
  have hA_cast : (gaussCircleCount n : ℝ) =
      1 + 4 * (m : ℝ) + 4 * ∑ j ∈ Finset.Icc 1 m, (Nat.sqrt (n - j ^ 2) : ℝ) := by
    unfold gaussCircleCount
    push_cast
    rfl
  have hA_upper : (gaussCircleCount n : ℝ) ≤ Real.pi * (n : ℝ) + 4 * Real.sqrt (n : ℝ) + 1 := by
    rw [hA_cast]
    have hs := Finset.sum_le_sum hfloor_le
    linarith
  have hA_lower : Real.pi * (n : ℝ) - 4 * Real.sqrt (n : ℝ) + 1 ≤ (gaussCircleCount n : ℝ) := by
    rw [hA_cast]
    have hs : ∑ j ∈ Finset.Icc 1 m, g (j : ℝ) - (m : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 m, (Nat.sqrt (n - j ^ 2) : ℝ) := by
      calc
        ∑ j ∈ Finset.Icc 1 m, g (j : ℝ) - (m : ℝ) =
            ∑ j ∈ Finset.Icc 1 m, (g (j : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_Icc, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum hfloor_ge
    linarith
  rw [abs_le]
  constructor <;> linarith

private def diskFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ)

private theorem mem_diskFinset {n : ℕ} {p : ℤ × ℤ} :
    p ∈ diskFinset n ↔ p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ) := by
  simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have h1 : p.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1]
  have habs (a : ℤ) (ha : a ^ 2 ≤ (n : ℤ)) : -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) := by
    constructor <;> nlinarith
  exact ⟨habs p.1 h1, habs p.2 h2⟩

private theorem card_diskFinset_eq (n : ℕ) : (diskFinset n).card = gaussCircleCount n := by
  set m : ℕ := Nat.sqrt n
  have hslice (a : ℤ) (ha : a ^ 2 ≤ (n : ℤ)) :
      ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun b => a ^ 2 + b ^ 2 ≤ (n : ℤ)).card =
        2 * Nat.sqrt (n - a.natAbs ^ 2) + 1 := by
    set k : ℕ := Nat.sqrt (n - a.natAbs ^ 2)
    have ha_nat : a.natAbs ^ 2 ≤ n := by
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by simpa [sq_abs] using ha
      exact_mod_cast this
    have heq : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun b => a ^ 2 + b ^ 2 ≤ (n : ℤ)) =
        Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, hle⟩
        have hb_nat : b.natAbs ^ 2 ≤ n - a.natAbs ^ 2 := by
          have : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by
            simpa [sq_abs] using hle
          have h' : a.natAbs ^ 2 + b.natAbs ^ 2 ≤ n := by exact_mod_cast this
          omega
        have hbk : b.natAbs ≤ k := Nat.le_sqrt'.2 hb_nat
        have habs : |b| ≤ (k : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hbk
        exact abs_le.1 habs
      · intro hbk
        have hbk_abs : b.natAbs ≤ k := by
          have h1 : |b| ≤ (k : ℤ) := abs_le.2 hbk
          rw [← Int.natCast_natAbs] at h1
          exact_mod_cast h1
        have hb2 : b.natAbs ^ 2 ≤ n - a.natAbs ^ 2 :=
          (Nat.pow_le_pow_left hbk_abs 2).trans (Nat.sqrt_le' _)
        have hsum : a.natAbs ^ 2 + b.natAbs ^ 2 ≤ n := by omega
        have hsumZ : a ^ 2 + b ^ 2 ≤ (n : ℤ) := by
          have : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hsum
          simpa [sq_abs] using this
        refine ⟨⟨?_, ?_⟩, hsumZ⟩ <;> nlinarith [sq_nonneg a]
    rw [heq, Int.card_Icc]
    omega
  have hfiber : (diskFinset n).card =
      ∑ a ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (2 * Nat.sqrt (n - a.natAbs ^ 2) + 1) := by
    have hsub : diskFinset n =
        (Finset.Icc (-(m : ℤ)) (m : ℤ)).biUnion fun a =>
          ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun b => a ^ 2 + b ^ 2 ≤ (n : ℤ)).map
            ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [mem_diskFinset, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · intro h
        have ha2 : a.natAbs ^ 2 ≤ n := by
          have : ((a.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by
            have : a ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg b]
            simpa [sq_abs] using this
          exact_mod_cast this
        have ham : a.natAbs ≤ m := Nat.le_sqrt'.2 ha2
        have habs : |a| ≤ (m : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast ham
        have hbm : -(n : ℤ) ≤ b ∧ b ≤ (n : ℤ) := by
          have : b ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg a]
          constructor <;> nlinarith
        exact ⟨a, abs_le.1 habs, b, ⟨hbm, h⟩, rfl⟩
      · rintro ⟨a', _, b', ⟨_, h⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact h
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_map]
      have ham : a.natAbs ≤ m := by
        have h1 : |a| ≤ (m : ℤ) := abs_le.2 (Finset.mem_Icc.1 ha)
        rw [← Int.natCast_natAbs] at h1
        exact_mod_cast h1
      have ha2 : a ^ 2 ≤ (n : ℤ) := by
        have : a.natAbs ^ 2 ≤ n := (Nat.pow_le_pow_left ham 2).trans (Nat.sqrt_le' n)
        have hZ : ((a.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast this
        simpa [sq_abs] using hZ
      exact hslice a ha2
    · intro a1 _ a2 _ hne
      refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hfiber]
  have hsplit : ∑ a ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (2 * Nat.sqrt (n - a.natAbs ^ 2) + 1) =
      (2 * m + 1) + 2 * ∑ j ∈ Finset.Icc 1 m, (2 * Nat.sqrt (n - j ^ 2) + 1) := by
    have hgen (k : ℕ) :
        ∑ a ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (2 * Nat.sqrt (n - a.natAbs ^ 2) + 1) =
          (2 * m + 1) + 2 * ∑ j ∈ Finset.Icc 1 k, (2 * Nat.sqrt (n - j ^ 2) + 1) := by
      induction k with
      | zero => simp [m]
      | succ k ih =>
        have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
            insert ((k + 1 : ℕ) : ℤ)
              (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
          ext a
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
          Finset.sum_Icc_succ_top (Nat.succ_pos k)]
        have ha1 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
        have ha2 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by
          rw [Int.natAbs_neg, Int.natAbs_natCast]
        rw [ha1, ha2]
        ring
    exact hgen m
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  simp only [gaussCircleCount, Nat.add_sub_cancel, smul_eq_mul, mul_one, ← Finset.mul_sum]
  ring

private theorem sum_inv_nat_sub_log_bound (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹) ∧
      ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹) ≤ Real.log (M : ℝ) + 1 := by
  have h1 (k : ℕ) (hk : 1 ≤ k) :
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (k : ℝ)⁻¹ := by
      push_cast
      field_simp [hk_pos.ne']
    rw [← Real.log_div (by positivity) hk_pos.ne', hdiv]
    exact Real.log_le_sub_one_of_pos (by positivity) |>.trans (by linarith)
  have h2 (k : ℕ) (hk : 2 ≤ k) :
      (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hsub : Real.log ((k - 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ -(k : ℝ)⁻¹ := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have hdiv : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (k : ℝ)⁻¹ := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast
        field_simp [hk_pos.ne']
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by rw [← hdiv]; positivity)).trans (by linarith)
    linarith
  constructor
  · have htel : Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹) := by
      induction M with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk
        · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one]
          have := h1 1 le_rfl
          simpa using this
        · rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
          have ih' := ih (Nat.pos_of_ne_zero hk)
          have hs := h1 (k + 1) (Nat.succ_pos k)
          linarith
    have hle : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.2 hM) (by exact_mod_cast Nat.le_succ M)
    exact hle.trans htel
  · induction M with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
        have ih' := ih (Nat.pos_of_ne_zero hk)
        have hs := h2 (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        linarith

private theorem sum_sqrt_div_mul_succ_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 := by
  have hstep (n : ℕ) (hn : 1 ≤ n) :
      Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
        2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hs1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hs2 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hsq1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsq2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
      nlinarith [hsq1, hsq2]
    have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hprod : 2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) =
        2 / (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))) := by
      field_simp [hs1.ne', hs2.ne']
      linarith
    rw [hprod]
    have hlhs : Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
        1 / (Real.sqrt (n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp [hs1.ne', hn_pos.ne']
      nlinarith [hsq1]
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) ≤
        2 * ((n : ℝ) + 1) := by nlinarith [hsq2, hle, hs2]
    nlinarith [hs1]
  have htel : ∑ n ∈ Finset.Icc 1 M,
      (2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
    induction M with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one,
          div_one]
        have : 0 ≤ 2 / Real.sqrt ((2 : ℕ) : ℝ) := by positivity
        linarith
      · have htele (m : ℕ) (hm : 1 ≤ m) :
            ∑ n ∈ Finset.Icc 1 m, (2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ)) =
              2 - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          clear ih
          induction m with
          | zero => omega
          | succ j ihj =>
            rcases eq_or_ne j 0 with rfl | hj
            · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
                Real.sqrt_one, div_one]
            · rw [Finset.sum_Icc_succ_top (Nat.succ_pos j), ihj (Nat.pos_of_ne_zero hj)]
              ring
        rw [htele (k + 1) (Nat.succ_pos k)]
        have : 0 ≤ 2 / Real.sqrt (((k + 1) + 1 : ℕ) : ℝ) := by positivity
        linarith
  exact (Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.1 hn).1).trans htel

private theorem disk_inv_sq_sum_asymp (R : ℕ) (hR : 1 ≤ R) :
    |∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0),
        ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ - 2 * Real.pi * Real.log (R : ℝ)| ≤ 20 + 2 * Real.pi := by
  set M : ℕ := R ^ 2
  have hM : 1 ≤ M := Nat.one_le_pow 2 R hR
  have hshell (n : ℕ) (hn : 1 ≤ n) :
      ((diskFinset n).filter fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).card =
        gaussCircleCount n - gaussCircleCount (n - 1) := by
    have hsub : diskFinset (n - 1) ⊆ diskFinset n := by
      intro p hp
      rw [mem_diskFinset] at hp ⊢
      have : ((n - 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.sub_le n 1
      omega
    have heq : (diskFinset n).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)) =
        diskFinset n \ diskFinset (n - 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_diskFinset]
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      omega
    rw [heq, Finset.card_sdiff_of_subset hsub, card_diskFinset_eq, card_diskFinset_eq]
  have hdecomp : ∑ p ∈ (diskFinset M).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ =
      ∑ n ∈ Finset.Icc 1 M,
        (((gaussCircleCount n : ℝ) - (gaussCircleCount (n - 1) : ℝ)) / (n : ℝ)) := by
    have hpart : (diskFinset M).erase (0, 0) =
        (Finset.Icc 1 M).biUnion fun n =>
          (diskFinset n).filter fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) := by
      ext p
      simp only [Finset.mem_erase, mem_diskFinset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_filter]
      constructor
      · rintro ⟨hne, hle⟩
        have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
          rcases eq_or_ne p.1 0 with h1 | h1
          · rcases eq_or_ne p.2 0 with h2 | h2
            · exact absurd (Prod.ext h1 h2) hne
            · positivity
          · positivity
        refine ⟨(p.1 ^ 2 + p.2 ^ 2).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨n, ⟨hn1, hnM⟩, _, heq⟩
        exact ⟨fun h0 => by subst h0; norm_num at heq; omega, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hconst : ∑ p ∈ (diskFinset n).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)),
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ =
          (((diskFinset n).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))).card : ℝ) / (n : ℝ) := by
        rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun p hp => ?_
        have heq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = (n : ℝ) := by
          exact_mod_cast (Finset.mem_filter.1 hp).2
        rw [heq]
      rw [hconst, hshell n hn1]
      have hmono : gaussCircleCount (n - 1) ≤ gaussCircleCount n := by
        rw [← card_diskFinset_eq, ← card_diskFinset_eq]
        apply Finset.card_le_card
        intro p hp
        rw [mem_diskFinset] at hp ⊢
        have : ((n - 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.sub_le n 1
        omega
      rw [Nat.cast_sub hmono]
    · intro n1 _ n2 _ hne
      refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
      have h1 := (Finset.mem_filter.1 hp1).2
      have h2 := (Finset.mem_filter.1 hp2).2
      exact hne (by exact_mod_cast h1.symm.trans h2)
  have habel (K : ℕ) (hK : 1 ≤ K) :
      ∑ n ∈ Finset.Icc 1 K,
          (((gaussCircleCount n : ℝ) - (gaussCircleCount (n - 1) : ℝ)) / (n : ℝ)) =
        (gaussCircleCount K : ℝ) / (K : ℝ) - 1 +
          ∑ n ∈ Finset.Icc 1 (K - 1),
            (gaussCircleCount n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    induction K with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp [gaussCircleCount]
        norm_num
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih hk1]
        simp only [Nat.add_sub_cancel]
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp; omega)]
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
        have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        push_cast
        field_simp [hkpos.ne', hk1pos.ne']
        ring
  rw [hdecomp, habel M hM]
  set E : ℕ → ℝ := fun n => (gaussCircleCount n : ℝ) - Real.pi * (n : ℝ)
  have hE (n : ℕ) (hn : 1 ≤ n) : |E n| ≤ 5 * Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    exact (abs_gaussCircleCount_sub_pi_mul_le n).trans (by linarith)
  have hsum_split :
      ∑ n ∈ Finset.Icc 1 (M - 1), (gaussCircleCount n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
        Real.pi * ∑ n ∈ Finset.Icc 1 (M - 1), ((n : ℝ) + 1)⁻¹ +
          ∑ n ∈ Finset.Icc 1 (M - 1), E n / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Finset.mem_Icc.1 hn).1
    dsimp [E]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  have hE_sum : |∑ n ∈ Finset.Icc 1 (M - 1), E n / ((n : ℝ) * ((n : ℝ) + 1))| ≤ 10 := by
    calc
      |∑ n ∈ Finset.Icc 1 (M - 1), E n / ((n : ℝ) * ((n : ℝ) + 1))| ≤
          ∑ n ∈ Finset.Icc 1 (M - 1), |E n / ((n : ℝ) * ((n : ℝ) + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 (M - 1), 5 * (Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have hden : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
        rw [abs_div, abs_of_pos hden, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hE n hn1) hden.le
      _ = 5 * ∑ n ∈ Finset.Icc 1 (M - 1), Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 5 * 2 := mul_le_mul_of_nonneg_left (sum_sqrt_div_mul_succ_le (M - 1)) (by norm_num)
      _ = 10 := by norm_num
  have hharm : ∑ n ∈ Finset.Icc 1 (M - 1), ((n : ℝ) + 1)⁻¹ =
      (∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) - 1 := by
    have hshift : ∑ n ∈ Finset.Icc 1 (M - 1), ((n : ℝ) + 1)⁻¹ =
        ∑ k ∈ Finset.Icc 2 M, ((k : ℝ)⁻¹) := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro _ _ _ _ h; exact Nat.add_right_cancel h
      · intro k hk
        have hk' := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
        have hk2 : 2 ≤ k := hk'.1
        have hkM : k ≤ M := hk'.2
        exact ⟨k - 1, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
          Nat.sub_add_cancel (by omega)⟩
      · intro n _
        push_cast
        rfl
    rw [hshift]
    have h1M : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1M, Finset.sum_insert (by simp)]
    simp
  have hlogM : Real.log (M : ℝ) = 2 * Real.log (R : ℝ) := by
    dsimp [M]
    push_cast
    rw [Real.log_pow]
    ring
  have hlog_bnd := sum_inv_nat_sub_log_bound M hM
  rw [hlogM] at hlog_bnd
  have hterm0 : |(gaussCircleCount M : ℝ) / (M : ℝ) - Real.pi| ≤ 5 := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have hsq : Real.sqrt (M : ℝ) / (M : ℝ) ≤ 1 := by
      have : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
        have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      exact (div_le_one hMpos).2 this
    have heq : (gaussCircleCount M : ℝ) / (M : ℝ) - Real.pi = E M / (M : ℝ) := by
      dsimp [E]
      field_simp [hMpos.ne']
    rw [heq, abs_div, abs_of_pos hMpos]
    calc
      |E M| / (M : ℝ) ≤ (5 * Real.sqrt (M : ℝ)) / (M : ℝ) :=
        div_le_div_of_nonneg_right (hE M hM) hMpos.le
      _ = 5 * (Real.sqrt (M : ℝ) / (M : ℝ)) := by ring
      _ ≤ 5 * 1 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 5 := by ring
  rw [hsum_split, hharm]
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hdiff_eq :
      (gaussCircleCount M : ℝ) / (M : ℝ) - 1 +
          (Real.pi * ((∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) - 1) +
            ∑ n ∈ Finset.Icc 1 (M - 1), E n / ((n : ℝ) * ((n : ℝ) + 1))) -
        2 * Real.pi * Real.log (R : ℝ) =
      ((gaussCircleCount M : ℝ) / (M : ℝ) - Real.pi) + (-1) +
        Real.pi * ((∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) - 2 * Real.log (R : ℝ)) +
        ∑ n ∈ Finset.Icc 1 (M - 1), E n / ((n : ℝ) * ((n : ℝ) + 1)) := by
    ring
  rw [hdiff_eq]
  have habs_h : |Real.pi * ((∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) -
      2 * Real.log (R : ℝ))| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg hpi_nn]
    have : |(∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) - 2 * Real.log (R : ℝ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hlog_bnd.1], by linarith [hlog_bnd.2]⟩
    nlinarith
  have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    calc
      |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
      _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
  calc
    _ ≤ |(gaussCircleCount M : ℝ) / (M : ℝ) - Real.pi| + |-1| +
          |Real.pi * ((∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) - 2 * Real.log (R : ℝ))| +
          |∑ n ∈ Finset.Icc 1 (M - 1), E n / ((n : ℝ) * ((n : ℝ) + 1))| := htri _ _ _ _
    _ ≤ 5 + 1 + Real.pi + 10 := by
      have hm1 : |(-1 : ℝ)| = 1 := by norm_num
      linarith
    _ ≤ 20 + 2 * Real.pi := by linarith [Real.pi_pos]

private def centeredInt (L : ℕ) [NeZero L] (a : ZMod L) : ℤ :=
  if 2 * a.val ≤ L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

private theorem centeredInt_natAbs (L : ℕ) [NeZero L] (a : ZMod L) :
    (centeredInt L a).natAbs = torusDist L a := by
  have hlt : a.val < L := ZMod.val_lt a
  unfold centeredInt torusDist
  split_ifs with h <;> omega

private theorem centeredInt_injective (L : ℕ) [NeZero L] : Function.Injective (centeredInt L) := by
  intro a b h
  have ha : a.val < L := ZMod.val_lt a
  have hb : b.val < L := ZMod.val_lt b
  unfold centeredInt at h
  have hv : a.val = b.val := by
    split_ifs at h <;> omega
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hv]

private theorem centeredInt_zero (L : ℕ) [NeZero L] : centeredInt L 0 = 0 := by
  simp [centeredInt]

private theorem mem_range_centeredInt {L : ℕ} [NeZero L] {j : ℤ}
    (hlo : -(((L - 1) / 2 : ℕ) : ℤ) ≤ j) (hhi : j ≤ ((L / 2 : ℕ) : ℤ)) :
    ∃ a : ZMod L, centeredInt L a = j := by
  by_cases hj : 0 ≤ j
  · refine ⟨(j.toNat : ZMod L), ?_⟩
    have hLpos := NeZero.pos L
    have hlt : j.toNat < L := by omega
    have hv : ((j.toNat : ZMod L)).val = j.toNat := ZMod.val_natCast_of_lt hlt
    unfold centeredInt
    rw [hv, ite_eq_left (by omega)]
    omega
  · refine ⟨((L - j.natAbs : ℕ) : ZMod L), ?_⟩
    have hlt : L - j.natAbs < L := by omega
    have hv : (((L - j.natAbs : ℕ) : ZMod L)).val = L - j.natAbs := ZMod.val_natCast_of_lt hlt
    unfold centeredInt
    rw [hv, ite_eq_right (by omega)]
    omega

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2_greenSum_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 4 ≤ L →
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (torus2Eig L k)⁻¹ -
          (2 / Real.pi) * (L : ℝ) ^ 2 * Real.log (L : ℝ)| ≤ C * (L : ℝ) ^ 2 := by
  refine ⟨10, by norm_num, fun L _ hL4 => ?_⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  let R : ℕ := (L - 1) / 2
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.2 hR1
  have hL_le_4R : (L : ℝ) ≤ 4 * (R : ℝ) := by
    have : L ≤ 4 * R := by omega
    exact_mod_cast this
  have hR_le_L : (R : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : R ≤ L)
  let φ : FiniteTorus 2 L ↪ ℤ × ℤ :=
    ⟨fun k => (centeredInt L (k 0), centeredInt L (k 1)), fun k1 k2 h => by
      ext i
      fin_cases i
      · exact centeredInt_injective L (Prod.mk.inj h).1
      · exact centeredInt_injective L (Prod.mk.inj h).2⟩
  have hφ0 : φ 0 = (0, 0) := Prod.ext (centeredInt_zero L) (centeredInt_zero L)
  have hsq_eq (k : FiniteTorus 2 L) :
      ((φ k).1 : ℝ) ^ 2 + ((φ k).2 : ℝ) ^ 2 =
        (torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2 := by
    have h0 : ((centeredInt L (k 0) : ℝ) ^ 2) = (torusDist L (k 0) : ℝ) ^ 2 := by
      rw [← centeredInt_natAbs L (k 0)]
      have hZ := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq (centeredInt L (k 0))).symm
      simp at hZ ⊢
    have h1 : ((centeredInt L (k 1) : ℝ) ^ 2) = (torusDist L (k 1) : ℝ) ^ 2 := by
      rw [← centeredInt_natAbs L (k 1)]
      have hZ := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq (centeredInt L (k 1))).symm
      simp at hZ ⊢
    exact congrArg₂ (· + ·) h0 h1
  let S_torus : Finset (ℤ × ℤ) := ((Finset.univ : Finset (FiniteTorus 2 L)).erase 0).map φ
  have hdisk_sub : (diskFinset (R ^ 2)).erase (0, 0) ⊆ S_torus := by
    intro p hp
    obtain ⟨hp0, hpd⟩ := Finset.mem_erase.1 hp
    rw [mem_diskFinset] at hpd
    have h1 : p.1.natAbs ≤ R := by
      have : p.1.natAbs ^ 2 ≤ R ^ 2 := by
        have hZ : ((p.1.natAbs ^ 2 : ℕ) : ℤ) ≤ ((R ^ 2 : ℕ) : ℤ) := by
          have : p.1 ^ 2 ≤ ((R ^ 2 : ℕ) : ℤ) := by nlinarith [sq_nonneg p.2]
          simpa [sq_abs] using this
        exact_mod_cast hZ
      by_contra hlt
      push Not at hlt
      have := Nat.pow_lt_pow_left hlt two_ne_zero
      omega
    have h2 : p.2.natAbs ≤ R := by
      have : p.2.natAbs ^ 2 ≤ R ^ 2 := by
        have hZ : ((p.2.natAbs ^ 2 : ℕ) : ℤ) ≤ ((R ^ 2 : ℕ) : ℤ) := by
          have : p.2 ^ 2 ≤ ((R ^ 2 : ℕ) : ℤ) := by nlinarith [sq_nonneg p.1]
          simpa [sq_abs] using this
        exact_mod_cast hZ
      by_contra hlt
      push Not at hlt
      have := Nat.pow_lt_pow_left hlt two_ne_zero
      omega
    have hRle : R ≤ L / 2 := by omega
    have hReq : R = (L - 1) / 2 := rfl
    obtain ⟨a0, ha0⟩ := mem_range_centeredInt (L := L) (j := p.1) (by omega) (by omega)
    obtain ⟨a1, ha1⟩ := mem_range_centeredInt (L := L) (j := p.2) (by omega) (by omega)
    let k : FiniteTorus 2 L := fun i => if i = 0 then a0 else a1
    have hφk : φ k = p := Prod.ext ha0 ha1
    have hk0 : k ≠ 0 := fun h => hp0 (by rw [← hφk, h, hφ0])
    exact Finset.mem_map.2 ⟨k, Finset.mem_erase.2 ⟨hk0, Finset.mem_univ _⟩, hφk⟩
  have hsum_compare :
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (torus2Eig L k)⁻¹ -
          (L : ℝ) ^ 2 / Real.pi ^ 2 *
            ∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹| ≤
        Real.pi ^ 2 / 12 * (L : ℝ) ^ 2 := by
    have hmap_sum :
        (L : ℝ) ^ 2 / Real.pi ^ 2 * ∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ =
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
            (L : ℝ) ^ 2 / (Real.pi ^ 2 *
              ((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2)) := by
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsq_eq k, ← div_eq_mul_inv, div_div]
    rw [hmap_sum, ← Finset.sum_sub_distrib]
    have hnn : 0 ≤ ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        ((torus2Eig L k)⁻¹ - (L : ℝ) ^ 2 / (Real.pi ^ 2 *
          ((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2))) :=
      Finset.sum_nonneg fun k hk => (inv_torus2Eig_sub_le L (Finset.mem_erase.1 hk).1).1
    rw [abs_of_nonneg hnn]
    calc
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (Real.pi ^ 2 / 12) :=
        Finset.sum_le_sum fun k hk => (inv_torus2Eig_sub_le L (Finset.mem_erase.1 hk).1).2
      _ ≤ (L : ℝ) ^ 2 * (Real.pi ^ 2 / 12) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.univ : Finset (FiniteTorus 2 L)).erase 0).card : ℝ) ≤
            (L : ℝ) ^ 2 := by
          have hle : ((Finset.univ : Finset (FiniteTorus 2 L)).erase 0).card ≤
              Fintype.card (FiniteTorus 2 L) := Finset.card_le_univ _
          have hcf : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by
            simp [FiniteTorus, ZMod.card]
          exact_mod_cast hle.trans_eq hcf
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Real.pi ^ 2 / 12 * (L : ℝ) ^ 2 := by ring
  have hannulus :
      |∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
          ∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹| ≤ 16 := by
    rw [← Finset.sum_sdiff hdisk_sub, add_sub_cancel_right]
    have hnn : 0 ≤ ∑ p ∈ S_torus \ (diskFinset (R ^ 2)).erase (0, 0),
        ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ :=
      Finset.sum_nonneg fun p _ => by positivity
    rw [abs_of_nonneg hnn]
    calc
      _ ≤ ∑ _p ∈ S_torus \ (diskFinset (R ^ 2)).erase (0, 0), ((R : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpS, hpD⟩ := Finset.mem_sdiff.1 hp
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hpS
        have hp0 : φ k ≠ (0, 0) :=
          fun h => (Finset.mem_erase.1 hk).1 (φ.injective (h.trans hφ0.symm))
        have hnotd : ¬ (φ k).1 ^ 2 + (φ k).2 ^ 2 ≤ ((R ^ 2 : ℕ) : ℤ) := by
          intro hle
          exact hpD (Finset.mem_erase.2 ⟨hp0, mem_diskFinset.2 hle⟩)
        have hgt : ((R : ℝ) ^ 2) ≤ ((φ k).1 : ℝ) ^ 2 + ((φ k).2 : ℝ) ^ 2 := by
          have : ((R ^ 2 : ℕ) : ℤ) ≤ (φ k).1 ^ 2 + (φ k).2 ^ 2 := by omega
          exact_mod_cast this
        exact inv_anti₀ (by positivity) hgt
      _ ≤ (L : ℝ) ^ 2 * ((R : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((S_torus \ (diskFinset (R ^ 2)).erase (0, 0)).card : ℝ) ≤ (L : ℝ) ^ 2 := by
          have h1 : (S_torus \ (diskFinset (R ^ 2)).erase (0, 0)).card ≤ S_torus.card :=
            Finset.card_le_card Finset.sdiff_subset
          have h2 : S_torus.card ≤ Fintype.card (FiniteTorus 2 L) := by
            rw [Finset.card_map]
            exact Finset.card_le_univ _
          have h3 : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by
            simp [FiniteTorus, ZMod.card]
          exact_mod_cast (h1.trans h2).trans_eq h3
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 16 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [hL_le_4R]
  have hdisk := disk_inv_sq_sum_asymp R hR1
  have hlog_diff : |Real.log (L : ℝ) - Real.log (R : ℝ)| ≤ Real.log 4 := by
    have hnn : 0 ≤ Real.log (L : ℝ) - Real.log (R : ℝ) :=
      sub_nonneg.2 (Real.log_le_log hR_pos hR_le_L)
    rw [abs_of_nonneg hnn, ← Real.log_div hL_pos.ne' hR_pos.ne']
    exact Real.log_le_log (by positivity) ((div_le_iff₀ hR_pos).2 hL_le_4R)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h2]
      nlinarith
    calc
      Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
      _ = 2 := Real.log_exp 2
  have hsum_R : |∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
      2 * Real.pi * Real.log (L : ℝ)| ≤ 36 + 6 * Real.pi := by
    have hsplit :
        ∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ - 2 * Real.pi * Real.log (L : ℝ) =
        (∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
          ∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) +
        (∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
          2 * Real.pi * Real.log (R : ℝ)) -
        2 * Real.pi * (Real.log (L : ℝ) - Real.log (R : ℝ)) := by
      ring
    rw [hsplit]
    have h1 := abs_sub_le
      ((∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
          ∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) +
        (∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
          2 * Real.pi * Real.log (R : ℝ)))
      0 (2 * Real.pi * (Real.log (L : ℝ) - Real.log (R : ℝ)))
    have h2 : |2 * Real.pi * (Real.log (L : ℝ) - Real.log (R : ℝ))| ≤ 4 * Real.pi := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos, hlog_diff, hlog4]
    calc
      _ ≤ |∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
            ∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹| +
          |∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
            2 * Real.pi * Real.log (R : ℝ)| +
          |2 * Real.pi * (Real.log (L : ℝ) - Real.log (R : ℝ))| := by
        have ha := abs_add_le
          (∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
            ∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹)
          (∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
            2 * Real.pi * Real.log (R : ℝ))
        have hb := abs_sub
          ((∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
              ∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) +
            (∑ p ∈ (diskFinset (R ^ 2)).erase (0, 0), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
              2 * Real.pi * Real.log (R : ℝ)))
          (2 * Real.pi * (Real.log (L : ℝ) - Real.log (R : ℝ)))
        linarith
      _ ≤ 16 + (20 + 2 * Real.pi) + 4 * Real.pi := by linarith
      _ = 36 + 6 * Real.pi := by ring
  have hlead_eq : (2 / Real.pi) * (L : ℝ) ^ 2 * Real.log (L : ℝ) =
      (L : ℝ) ^ 2 / Real.pi ^ 2 * (2 * Real.pi * Real.log (L : ℝ)) := by
    field_simp [Real.pi_pos.ne']
  have hconst : Real.pi ^ 2 / 12 + (36 + 6 * Real.pi) / Real.pi ^ 2 ≤ 10 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hdiv : (36 + 6 * Real.pi) / Real.pi ^ 2 ≤ (36 + 6 * 4) / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have hfinal :
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (torus2Eig L k)⁻¹ -
          (2 / Real.pi) * (L : ℝ) ^ 2 * Real.log (L : ℝ)| ≤
        (Real.pi ^ 2 / 12 + (36 + 6 * Real.pi) / Real.pi ^ 2) * (L : ℝ) ^ 2 := by
    rw [hlead_eq]
    have htri := abs_add_le
      (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (torus2Eig L k)⁻¹ -
        (L : ℝ) ^ 2 / Real.pi ^ 2 * ∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹)
      ((L : ℝ) ^ 2 / Real.pi ^ 2 * (∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
        2 * Real.pi * Real.log (L : ℝ)))
    have hrew :
        (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (torus2Eig L k)⁻¹ -
          (L : ℝ) ^ 2 / Real.pi ^ 2 * ∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) +
        (L : ℝ) ^ 2 / Real.pi ^ 2 * (∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
          2 * Real.pi * Real.log (L : ℝ)) =
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (torus2Eig L k)⁻¹ -
          (L : ℝ) ^ 2 / Real.pi ^ 2 * (2 * Real.pi * Real.log (L : ℝ)) := by
      ring
    rw [hrew] at htri
    have hmul : |(L : ℝ) ^ 2 / Real.pi ^ 2 * (∑ p ∈ S_torus, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ -
        2 * Real.pi * Real.log (L : ℝ))| ≤ (36 + 6 * Real.pi) / Real.pi ^ 2 * (L : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) ^ 2 / Real.pi ^ 2)]
      calc
        _ ≤ (L : ℝ) ^ 2 / Real.pi ^ 2 * (36 + 6 * Real.pi) :=
          mul_le_mul_of_nonneg_left hsum_R (by positivity)
        _ = (36 + 6 * Real.pi) / Real.pi ^ 2 * (L : ℝ) ^ 2 := by ring
    linarith
  exact hfinal.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

end GreenSumAsymptotic

section UniformResolvent

private theorem card_torusDist_eq_le (L : ℕ) [NeZero L] (r : ℕ) :
    ((Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = r).card ≤ 2 := by
  have hsub : ((Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = r) ⊆
      ({(r : ZMod L), -(r : ZMod L)} : Finset (ZMod L)) := by
    intro a ha
    have hr : torusDist L a = r := (Finset.mem_filter.1 ha).2
    have hlt : a.val < L := ZMod.val_lt a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold torusDist at hr
    rcases le_total a.val (L - a.val) with h | h
    · left
      rw [min_eq_left h] at hr
      rw [← ZMod.natCast_zmod_val a, hr]
    · right
      rw [min_eq_right h] at hr
      have hsum : a + (r : ZMod L) = 0 := by
        rw [← ZMod.natCast_zmod_val a, ← Nat.cast_add, show a.val + r = L by omega]
        simp
      exact eq_neg_of_add_eq_zero_left hsum
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private theorem card_torusDist_le_le (L : ℕ) [NeZero L] (r : ℕ) :
    ((Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a ≤ r).card ≤ 2 * r + 1 := by
  have hsub : ((Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a ≤ r) ⊆
      insert 0 ((Finset.Icc 1 r).biUnion fun j =>
        (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = j) := by
    intro a ha
    have hle : torusDist L a ≤ r := (Finset.mem_filter.1 ha).2
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h0 : torusDist L a = 0
    · left
      exact (torusDist_eq_zero_iff L a).1 h0
    · right
      exact ⟨torusDist L a, ⟨by omega, hle⟩, rfl⟩
  calc
    _ ≤ (insert 0 ((Finset.Icc 1 r).biUnion fun j =>
          (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = j)).card :=
      Finset.card_le_card hsub
    _ ≤ 1 + ((Finset.Icc 1 r).biUnion fun j =>
          (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = j).card := by
      rw [add_comm]
      exact Finset.card_insert_le (0 : ZMod L) _
    _ ≤ 1 + ∑ j ∈ Finset.Icc 1 r,
          ((Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = j).card :=
      Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ _j ∈ Finset.Icc 1 r, 2 :=
      Nat.add_le_add_left (Finset.sum_le_sum fun j _ => card_torusDist_eq_le L j) 1
    _ = 2 * r + 1 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      omega

private theorem card_shell_le (L : ℕ) [NeZero L] (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.univ : Finset (FiniteTorus 2 L)).filter
      fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r).card ≤ 12 * r := by
  let S0 : Finset (ZMod L) := (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = r
  let T0 : Finset (ZMod L) := (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a ≤ r
  let mkPair : ZMod L × ZMod L → FiniteTorus 2 L := fun p i => if i = 0 then p.1 else p.2
  have hsub : ((Finset.univ : Finset (FiniteTorus 2 L)).filter
      fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r) ⊆
      (S0 ×ˢ T0).image mkPair ∪ (T0 ×ˢ S0).image mkPair := by
    intro k hk
    have hmax : max (torusDist L (k 0)) (torusDist L (k 1)) = r := (Finset.mem_filter.1 hk).2
    have h0 : torusDist L (k 0) ≤ r := hmax ▸ le_max_left _ _
    have h1 : torusDist L (k 1) ≤ r := hmax ▸ le_max_right _ _
    have hmk : mkPair (k 0, k 1) = k := funext fun i => by fin_cases i <;> rfl
    rw [Finset.mem_union]
    rcases max_choice (torusDist L (k 0)) (torusDist L (k 1)) with h | h
    · left
      exact Finset.mem_image.2 ⟨(k 0, k 1), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm.trans hmax⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩, hmk⟩
    · right
      exact Finset.mem_image.2 ⟨(k 0, k 1), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm.trans hmax⟩⟩, hmk⟩
  have hS0 : S0.card ≤ 2 := card_torusDist_eq_le L r
  have hT0 : T0.card ≤ 2 * r + 1 := card_torusDist_le_le L r
  calc
    _ ≤ ((S0 ×ˢ T0).image mkPair ∪ (T0 ×ˢ S0).image mkPair).card := Finset.card_le_card hsub
    _ ≤ ((S0 ×ˢ T0).image mkPair).card + ((T0 ×ˢ S0).image mkPair).card := Finset.card_union_le _ _
    _ ≤ (S0 ×ˢ T0).card + (T0 ×ˢ S0).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (S0.card * T0.card) := by
      simp only [Finset.card_product]
      ring
    _ ≤ 2 * (2 * (2 * r + 1)) := by
      have hm : S0.card * T0.card ≤ 2 * (2 * r + 1) := Nat.mul_le_mul hS0 hT0
      omega
    _ ≤ 12 * r := by omega

private theorem sum_inv_sq_le_two (M : ℕ) : ∑ r ∈ Finset.Icc 1 M, ((r : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have htele (m : ℕ) (hm : 1 ≤ m) :
          ∑ r ∈ Finset.Icc 1 m, ((r : ℝ) ^ 2)⁻¹ ≤ 2 - (m : ℝ)⁻¹ := by
        clear ih
        induction m with
        | zero => omega
        | succ j ihj =>
          rcases eq_or_ne j 0 with rfl | hj
          · simp
            norm_num
          · rw [Finset.sum_Icc_succ_top (Nat.succ_pos j)]
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
            have hstep : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ := by
              have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
              have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
              push_cast
              rw [inv_sub_inv hjpos.ne' hj1pos.ne', inv_eq_one_div,
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith [ihj hj1]
      exact (htele (k + 1) (Nat.succ_pos k)).trans (by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith)

theorem torus2_inv_eig_sq_sum_le (L : ℕ) [NeZero L] :
    ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, ((torus2Eig L k) ^ 2)⁻¹ ≤
      (3 / 2 : ℝ) * (L : ℝ) ^ 4 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hpart : (Finset.univ : Finset (FiniteTorus 2 L)).erase 0 =
      (Finset.Icc 1 L).biUnion fun r =>
        (Finset.univ : Finset (FiniteTorus 2 L)).filter
          fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_filter, true_and]
    constructor
    · intro hk
      have hex : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hk (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
      have hpos : 1 ≤ max (torusDist L (k 0)) (torusDist L (k 1)) := by
        rcases hex with h0 | h1
        · exact (torusDist_pos_of_ne_zero h0).trans_le (le_max_left _ _)
        · exact (torusDist_pos_of_ne_zero h1).trans_le (le_max_right _ _)
      have hle : max (torusDist L (k 0)) (torusDist L (k 1)) ≤ L := max_le
        (by have := torusDist_le_half L (k 0); omega)
        (by have := torusDist_le_half L (k 1); omega)
      exact ⟨max (torusDist L (k 0)) (torusDist L (k 1)), ⟨hpos, hle⟩, rfl⟩
    · rintro ⟨r, ⟨hr1, _⟩, hmax⟩ h0
      subst h0
      simp only [Pi.zero_apply, torusDist_zero, max_self] at hmax
      omega
  rw [hpart, Finset.sum_biUnion]
  · calc
      _ ≤ ∑ r ∈ Finset.Icc 1 L, (12 * (r : ℝ)) * ((L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
        have hterm (k : FiniteTorus 2 L)
            (hk : k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).filter
              fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r) :
            ((torus2Eig L k) ^ 2)⁻¹ ≤ (L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4) := by
          have hmax : max (torusDist L (k 0)) (torusDist L (k 1)) = r := (Finset.mem_filter.1 hk).2
          have hge : (r : ℝ) ^ 2 ≤ (torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2 := by
            rcases max_choice (torusDist L (k 0)) (torusDist L (k 1)) with h | h
            · have h0 : torusDist L (k 0) = r := h.symm.trans hmax
              rw [h0]
              nlinarith [sq_nonneg (torusDist L (k 1) : ℝ)]
            · have h1 : torusDist L (k 1) = r := h.symm.trans hmax
              rw [h1]
              nlinarith [sq_nonneg (torusDist L (k 0) : ℝ)]
          have heig : (4 : ℝ) * (r : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ torus2Eig L k := by
            calc
              (4 : ℝ) * (r : ℝ) ^ 2 / (L : ℝ) ^ 2 = (4 : ℝ) * ((r : ℝ) ^ 2 / (L : ℝ) ^ 2) := by
                ring
              _ ≤ (4 : ℝ) * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) /
                    (L : ℝ) ^ 2) := by gcongr
              _ ≤ torus2Eig L k := torus2Eig_lower_bound L k
          have hsq : 16 * (r : ℝ) ^ 4 / (L : ℝ) ^ 4 ≤ torus2Eig L k ^ 2 := by
            have hnn : (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2 := by positivity
            have hpow := pow_le_pow_left₀ hnn heig 2
            calc
              16 * (r : ℝ) ^ 4 / (L : ℝ) ^ 4 = (4 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) ^ 2 := by ring
              _ ≤ _ := hpow
          calc
            ((torus2Eig L k) ^ 2)⁻¹ ≤ (16 * (r : ℝ) ^ 4 / (L : ℝ) ^ 4)⁻¹ :=
              inv_anti₀ (by positivity) hsq
            _ = (L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4) := by field_simp
        calc
          _ ≤ ∑ _k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).filter
                (fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r),
                (L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4) := Finset.sum_le_sum hterm
          _ = (((Finset.univ : Finset (FiniteTorus 2 L)).filter
                fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r).card : ℝ) *
                ((L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (12 * (r : ℝ)) * ((L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_shell_le L r hr1) (by positivity)
      _ ≤ (3 / 4 : ℝ) * (L : ℝ) ^ 4 * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h3 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by nlinarith
        calc
          (12 * (r : ℝ)) * ((L : ℝ) ^ 4 / (16 * (r : ℝ) ^ 4)) =
              (3 / 4 : ℝ) * (L : ℝ) ^ 4 * ((r : ℝ) ^ 3)⁻¹ := by
            field_simp [hrpos.ne']
            ring
          _ ≤ (3 / 4 : ℝ) * (L : ℝ) ^ 4 * ((r : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h3) (by positivity)
      _ ≤ (3 / 4 : ℝ) * (L : ℝ) ^ 4 * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_two L) (by positivity)
      _ = (3 / 2 : ℝ) * (L : ℝ) ^ 4 := by ring
  · intro r1 _ r2 _ hne
    refine Finset.disjoint_left.2 fun k hk1 hk2 => ?_
    exact hne ((Finset.mem_filter.1 hk1).2.symm.trans (Finset.mem_filter.1 hk2).2)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2_resolvent_sub_green_le (L : ℕ) [NeZero L] {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) :
    0 ≤ ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (2 * ν * torus2Eig L k)⁻¹ -
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (μ + 2 * ν * torus2Eig L k)⁻¹ ∧
      ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (2 * ν * torus2Eig L k)⁻¹ -
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, (μ + 2 * ν * torus2Eig L k)⁻¹ ≤
        3 * μ * (L : ℝ) ^ 4 / (8 * ν ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun k hk => ?_
    have he : 0 < torus2Eig L k := torus2Eig_pos_of_ne_zero (Finset.mem_erase.1 hk).1
    exact sub_nonneg.2 (inv_anti₀ (by positivity) (by linarith))
  · calc
      _ ≤ ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
            (μ / (4 * ν ^ 2)) * ((torus2Eig L k) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have he : 0 < torus2Eig L k := torus2Eig_pos_of_ne_zero (Finset.mem_erase.1 hk).1
        have h1 : (2 * ν * torus2Eig L k)⁻¹ - (μ + 2 * ν * torus2Eig L k)⁻¹ =
            μ / ((2 * ν * torus2Eig L k) * (μ + 2 * ν * torus2Eig L k)) := by
          field_simp [hν.ne', he.ne', (by positivity : (0 : ℝ) < μ + 2 * ν * torus2Eig L k).ne']
          ring
        rw [h1]
        have hden : (2 * ν * torus2Eig L k) * (2 * ν * torus2Eig L k) ≤
            (2 * ν * torus2Eig L k) * (μ + 2 * ν * torus2Eig L k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc
          μ / ((2 * ν * torus2Eig L k) * (μ + 2 * ν * torus2Eig L k)) ≤
              μ / ((2 * ν * torus2Eig L k) * (2 * ν * torus2Eig L k)) :=
            div_le_div_of_nonneg_left hμ (by positivity) hden
          _ = (μ / (4 * ν ^ 2)) * ((torus2Eig L k) ^ 2)⁻¹ := by
            field_simp [hν.ne', he.ne']
            ring
      _ = (μ / (4 * ν ^ 2)) *
            ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, ((torus2Eig L k) ^ 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (μ / (4 * ν ^ 2)) * ((3 / 2 : ℝ) * (L : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (torus2_inv_eig_sq_sum_le L) (by positivity)
      _ = 3 * μ * (L : ℝ) ^ 4 / (8 * ν ^ 2) := by ring

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2_resolvent_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {lam : ℝ} (hlam : 0 < lam) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
        (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹) /
      ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n))) atTop (𝓝 1) := by
  intro h
  obtain ⟨C, hC, hgreen⟩ := torus2_greenSum_asymp
  have hlog : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hinv_log : Tendsto (fun n => (Real.log (L n : ℝ))⁻¹) atTop (𝓝 0) :=
    hlog.inv_tendsto_atTop
  have hbound : Tendsto (fun n => (C * Real.pi / 2) * (Real.log (L n : ℝ))⁻¹ +
      (3 * Real.pi ^ 2 * lam / 8) * ((Real.log (L n : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hinv_log).add
      (tendsto_const_nhds.mul (hinv_log.pow 2))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound)
  filter_upwards [hL.eventually_ge_atTop 4] with n hLn
  have hL4 : 4 ≤ L n := by exact_mod_cast hLn
  have hLpos : (0 : ℝ) < L n := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
  have hνn : 0 < ν n := hν n
  have hγn : 0 < γ n := hγ n
  set D : ℝ := (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
  have hD_pos : 0 < D := by positivity
  have hh_ge : D ≤ h n := by
    dsimp [h, D]
    have : 0 ≤ (L n : ℝ) ^ 2 / γ n := by positivity
    linarith
  have hh_pos : 0 < h n := hD_pos.trans_le hh_ge
  have hres := torus2_resolvent_sub_green_le (L n) (μ := lam / h n) (ν := ν n) (by positivity) hνn
  have hgr := hgreen (L n) hL4
  have hscale_gr :
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (2 * ν n * torus2Eig (L n) k)⁻¹ -
          D| ≤ C / (2 * ν n) * (L n : ℝ) ^ 2 := by
    have hpull :
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (2 * ν n * torus2Eig (L n) k)⁻¹ =
          (2 * ν n)⁻¹ * ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (torus2Eig (L n) k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_inv]
    have hD_eq : D = (2 * ν n)⁻¹ * ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ)) := by
      dsimp [D]
      field_simp [Real.pi_pos.ne', hνn.ne']
    rw [hpull, hD_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * ν n)⁻¹)]
    calc
      _ ≤ (2 * ν n)⁻¹ * (C * (L n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgr (by positivity)
      _ = C / (2 * ν n) * (L n : ℝ) ^ 2 := by ring
  have hres_abs :
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹ - D| ≤
        C / (2 * ν n) * (L n : ℝ) ^ 2 + 3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * ν n ^ 2) := by
    set S1 := ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
      (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹
    set S2 := ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
      (2 * ν n * torus2Eig (L n) k)⁻¹
    have h1 : |S1 - D| ≤ |S1 - S2| + |S2 - D| := abs_sub_le S1 S2 D
    have h2 : |S1 - S2| = S2 - S1 := by rw [abs_sub_comm, abs_of_nonneg hres.1]
    linarith [hres.2, hscale_gr]
  rw [Real.norm_eq_abs, show (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
      (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹) / D - 1 =
      (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
        (lam / h n + 2 * ν n * torus2Eig (L n) k)⁻¹ - D) / D by field_simp [hD_pos.ne'],
    abs_div, abs_of_pos hD_pos]
  have hterm1 : (C / (2 * ν n) * (L n : ℝ) ^ 2) / D =
      (C * Real.pi / 2) * (Real.log (L n : ℝ))⁻¹ := by
    dsimp [D]
    field_simp [hLpos.ne', hlog_pos.ne', Real.pi_pos.ne', hνn.ne']
  have hterm2 : (3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * ν n ^ 2)) / D ≤
      (3 * Real.pi ^ 2 * lam / 8) * ((Real.log (L n : ℝ))⁻¹) ^ 2 := by
    have hinv_h : (h n)⁻¹ ≤ D⁻¹ := inv_anti₀ hD_pos hh_ge
    calc
      (3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * ν n ^ 2)) / D =
          (3 * lam * (L n : ℝ) ^ 4 / (8 * ν n ^ 2 * D)) * (h n)⁻¹ := by
        field_simp [hh_pos.ne', hνn.ne', hD_pos.ne']
      _ ≤ (3 * lam * (L n : ℝ) ^ 4 / (8 * ν n ^ 2 * D)) * D⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_h (by positivity)
      _ = (3 * Real.pi ^ 2 * lam / 8) * ((Real.log (L n : ℝ))⁻¹) ^ 2 := by
        dsimp [D]
        field_simp [hLpos.ne', hlog_pos.ne', Real.pi_pos.ne', hνn.ne']
  calc
    _ ≤ (C / (2 * ν n) * (L n : ℝ) ^ 2 + 3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * ν n ^ 2)) / D :=
      div_le_div_of_nonneg_right hres_abs hD_pos.le
    _ = (C / (2 * ν n) * (L n : ℝ) ^ 2) / D +
          (3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * ν n ^ 2)) / D := add_div _ _ _
    _ ≤ (C * Real.pi / 2) * (Real.log (L n : ℝ))⁻¹ +
          (3 * Real.pi ^ 2 * lam / 8) * ((Real.log (L n : ℝ))⁻¹) ^ 2 := by linarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2_discrete_resolvent_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 - η) (hc : ∀ n, 0 < c n)
    {lam : ℝ} (hlam : 0 < lam) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    let q (n : ℕ) := Real.exp (-lam / h n)
    Tendsto (fun n =>
      (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
        (q n * (1 - m n * torus2Eig (L n) k) ^ 2) /
          (1 - q n * (1 - m n * torus2Eig (L n) k) ^ 2)) /
      ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n))) atTop (𝓝 1) := by
  intro h q
  obtain ⟨C, hC, hgreen⟩ := torus2_greenSum_asymp
  have hlog : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hinv_log : Tendsto (fun n => (Real.log (L n : ℝ))⁻¹) atTop (𝓝 0) :=
    hlog.inv_tendsto_atTop
  have hbound : Tendsto (fun n => (C * Real.pi / 2 + Real.pi / η) * (Real.log (L n : ℝ))⁻¹ +
      (3 * Real.pi ^ 2 * lam / (8 * η ^ 2)) * ((Real.log (L n : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hinv_log).add
      (tendsto_const_nhds.mul (hinv_log.pow 2))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound)
  filter_upwards [hL.eventually_ge_atTop 4] with n hLn
  have hL4 : 4 ≤ L n := by exact_mod_cast hLn
  have hLpos : (0 : ℝ) < L n := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
  have hmn : 0 < m n := (hm n).1
  have hm_le : m n ≤ 1 - η := (hm n).2
  have hcn : 0 < c n := hc n
  set D : ℝ := (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
  have hD_pos : 0 < D := by positivity
  have hh_ge : D ≤ h n := by
    dsimp [h, D]
    have : 0 ≤ (L n : ℝ) ^ 2 / c n := by positivity
    linarith
  have hh_pos : 0 < h n := hD_pos.trans_le hh_ge
  have hq_pos : 0 < q n := Real.exp_pos _
  have hq_lt1 : q n < 1 := Real.exp_lt_one_iff.2 (by
    rw [neg_div]
    exact neg_neg_of_pos (div_pos hlam hh_pos))
  have h1_sub_q : 1 - q n ≤ lam / h n := by
    have h1 : -(lam / h n) + 1 ≤ q n := by
      dsimp [q]
      rw [neg_div]
      exact Real.add_one_le_exp (-(lam / h n))
    linarith
  have hpt (k : FiniteTorus 2 (L n)) (hk : k ≠ 0) :
      |(q n * (1 - m n * torus2Eig (L n) k) ^ 2) /
          (1 - q n * (1 - m n * torus2Eig (L n) k) ^ 2) -
        (2 * m n * torus2Eig (L n) k)⁻¹| ≤
      1 / η + ((1 - q n) / (4 * η ^ 2 * m n ^ 2)) * ((torus2Eig (L n) k) ^ 2)⁻¹ := by
    set e : ℝ := torus2Eig (L n) k
    have he_pos : 0 < e := torus2Eig_pos_of_ne_zero hk
    have he_le2 : e ≤ 2 := torus2Eig_le_two (L n) k
    set w : ℝ := 1 - m n * e
    have h2me : 2 * η ≤ 2 - m n * e := by nlinarith
    have hw_sq_lt1 : w ^ 2 < 1 := by
      have h1w : 1 - w ^ 2 = m n * e * (2 - m n * e) := by dsimp [w]; ring
      have h2p : 0 < 2 - m n * e := by linarith
      have : 0 < 1 - w ^ 2 := by rw [h1w]; positivity
      linarith
    have h1_sub_w2 : 2 * η * m n * e ≤ 1 - w ^ 2 := by
      have h1w : 1 - w ^ 2 = m n * e * (2 - m n * e) := by dsimp [w]; ring
      rw [h1w]
      nlinarith [mul_pos hmn he_pos]
    have h1_sub_qw2_pos : 0 < 1 - q n * w ^ 2 := by
      have : q n * w ^ 2 ≤ 1 * w ^ 2 := mul_le_mul_of_nonneg_right hq_lt1.le (sq_nonneg w)
      linarith
    have hdiff_q : |q n * w ^ 2 / (1 - q n * w ^ 2) - w ^ 2 / (1 - w ^ 2)| ≤
        ((1 - q n) / (4 * η ^ 2 * m n ^ 2)) * (e ^ 2)⁻¹ := by
      have h1w_pos : 0 < 1 - w ^ 2 := by linarith
      have heq : w ^ 2 / (1 - w ^ 2) - q n * w ^ 2 / (1 - q n * w ^ 2) =
          (1 - q n) * w ^ 2 / ((1 - w ^ 2) * (1 - q n * w ^ 2)) := by
        have hne1 : 1 - w ^ 2 ≠ 0 := h1w_pos.ne'
        have hne2 : 1 - q n * w ^ 2 ≠ 0 := h1_sub_qw2_pos.ne'
        rw [div_sub_div _ _ hne1 hne2]
        congr 1
        ring
      have hnn : 0 ≤ w ^ 2 / (1 - w ^ 2) - q n * w ^ 2 / (1 - q n * w ^ 2) := by
        rw [heq]
        exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg w))
          (mul_nonneg h1w_pos.le h1_sub_qw2_pos.le)
      rw [abs_sub_comm, abs_of_nonneg hnn, heq]
      have hnum : (1 - q n) * w ^ 2 ≤ 1 - q n := by nlinarith [hw_sq_lt1, hq_lt1]
      have hden1 : 1 - w ^ 2 ≤ 1 - q n * w ^ 2 := by nlinarith [hq_lt1, sq_nonneg w]
      have hden2 : (2 * η * m n * e) ^ 2 ≤ (1 - w ^ 2) * (1 - q n * w ^ 2) := by
        calc
          (2 * η * m n * e) ^ 2 ≤ (1 - w ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1_sub_w2 2
          _ = (1 - w ^ 2) * (1 - w ^ 2) := pow_two _
          _ ≤ (1 - w ^ 2) * (1 - q n * w ^ 2) := mul_le_mul_of_nonneg_left hden1 h1w_pos.le
      calc
        (1 - q n) * w ^ 2 / ((1 - w ^ 2) * (1 - q n * w ^ 2)) ≤
            (1 - q n) / (2 * η * m n * e) ^ 2 := by
          exact (div_le_div_of_nonneg_right hnum
        (mul_nonneg h1w_pos.le h1_sub_qw2_pos.le)).trans
            (div_le_div_of_nonneg_left (by linarith) (by positivity) hden2)
        _ = ((1 - q n) / (4 * η ^ 2 * m n ^ 2)) * (e ^ 2)⁻¹ := by
          field_simp [hη.ne', hmn.ne', he_pos.ne']
          ring
    have hdiff_w : |w ^ 2 / (1 - w ^ 2) - (2 * m n * e)⁻¹| ≤ 1 / η := by
      have h1w : 1 - w ^ 2 = m n * e * (2 - m n * e) := by dsimp [w]; ring
      have h1w_pos : 0 < 1 - w ^ 2 := by linarith
      have heq : w ^ 2 / (1 - w ^ 2) - (2 * m n * e)⁻¹ = (m n * e - 3 / 2) / (2 - m n * e) := by
        rw [h1w]
        have h2p : 0 < 2 - m n * e := by linarith
        dsimp [w]
        field_simp [hmn.ne', he_pos.ne', h2p.ne']
        ring
      rw [heq, abs_div, abs_of_pos (by linarith : 0 < 2 - m n * e)]
      have hnum : |m n * e - 3 / 2| ≤ 2 := by
        rw [abs_le]
        have hme_le : m n * e ≤ 2 := by nlinarith
        have hme_nn : 0 ≤ m n * e := by positivity
        constructor <;> linarith
      calc
        |m n * e - 3 / 2| / (2 - m n * e) ≤ 2 / (2 * η) :=
          (div_le_div_of_nonneg_right hnum (by linarith)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2me)
        _ = 1 / η := by field_simp [hη.ne']
    exact (abs_sub_le _ (w ^ 2 / (1 - w ^ 2)) _).trans (by linarith)
  have hsum_diff :
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (q n * (1 - m n * torus2Eig (L n) k) ^ 2) /
              (1 - q n * (1 - m n * torus2Eig (L n) k) ^ 2) -
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (2 * m n * torus2Eig (L n) k)⁻¹| ≤
        (L n : ℝ) ^ 2 / η + 3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (1 / η + ((1 - q n) / (4 * η ^ 2 * m n ^ 2)) * ((torus2Eig (L n) k) ^ 2)⁻¹) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk => hpt k (Finset.mem_erase.1 hk).1)
      _ = (((Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0).card : ℝ) * (1 / η) +
          ((1 - q n) / (4 * η ^ 2 * m n ^ 2)) *
            ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              ((torus2Eig (L n) k) ^ 2)⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (L n : ℝ) ^ 2 * (1 / η) +
          ((lam / h n) / (4 * η ^ 2 * m n ^ 2)) * ((3 / 2 : ℝ) * (L n : ℝ) ^ 4) := by
        have hcard : (((Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0).card : ℝ) ≤
            (L n : ℝ) ^ 2 := by
          have h1 : ((Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0).card ≤
              Fintype.card (FiniteTorus 2 (L n)) := Finset.card_le_univ _
          have h2 : Fintype.card (FiniteTorus 2 (L n)) = L n ^ 2 := by
            simp [FiniteTorus, ZMod.card]
          exact_mod_cast h1.trans_eq h2
        have ha := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 1 / η)
        have hb : ((1 - q n) / (4 * η ^ 2 * m n ^ 2)) *
              ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                ((torus2Eig (L n) k) ^ 2)⁻¹ ≤
            ((lam / h n) / (4 * η ^ 2 * m n ^ 2)) * ((3 / 2 : ℝ) * (L n : ℝ) ^ 4) := by
          refine mul_le_mul (div_le_div_of_nonneg_right h1_sub_q (by positivity))
            (torus2_inv_eig_sq_sum_le (L n)) (Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
        linarith
      _ = (L n : ℝ) ^ 2 / η + 3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2) := by ring
  have hscale_gr :
      |∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (2 * m n * torus2Eig (L n) k)⁻¹ -
          D| ≤ C / (2 * m n) * (L n : ℝ) ^ 2 := by
    have hpull :
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (2 * m n * torus2Eig (L n) k)⁻¹ =
          (2 * m n)⁻¹ * ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (torus2Eig (L n) k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_inv]
    have hD_eq : D = (2 * m n)⁻¹ * ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ)) := by
      dsimp [D]
      field_simp [Real.pi_pos.ne', hmn.ne']
    rw [hpull, hD_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * m n)⁻¹)]
    calc
      _ ≤ (2 * m n)⁻¹ * (C * (L n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hgreen (L n) hL4) (by positivity)
      _ = C / (2 * m n) * (L n : ℝ) ^ 2 := by ring
  have htot := (abs_sub_le _ (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
      (2 * m n * torus2Eig (L n) k)⁻¹) D).trans (add_le_add hsum_diff hscale_gr)
  rw [Real.norm_eq_abs, show (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
      (q n * (1 - m n * torus2Eig (L n) k) ^ 2) /
        (1 - q n * (1 - m n * torus2Eig (L n) k) ^ 2)) / D - 1 =
      (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
        (q n * (1 - m n * torus2Eig (L n) k) ^ 2) /
          (1 - q n * (1 - m n * torus2Eig (L n) k) ^ 2) - D) / D by field_simp [hD_pos.ne'],
    abs_div, abs_of_pos hD_pos]
  have hm_lt1 : m n ≤ 1 := by linarith
  have h1 : ((L n : ℝ) ^ 2 / η) / D ≤ (Real.pi / η) * (Real.log (L n : ℝ))⁻¹ := by
    have heq : ((L n : ℝ) ^ 2 / η) / D = (Real.pi * m n / η) * (Real.log (L n : ℝ))⁻¹ := by
      dsimp [D]
      field_simp [hLpos.ne', hlog_pos.ne', Real.pi_pos.ne', hmn.ne', hη.ne']
    rw [heq]
    gcongr
    nlinarith [Real.pi_pos]
  have h2 : (C / (2 * m n) * (L n : ℝ) ^ 2) / D = (C * Real.pi / 2) * (Real.log (L n : ℝ))⁻¹ := by
    dsimp [D]
    field_simp [hLpos.ne', hlog_pos.ne', Real.pi_pos.ne', hmn.ne']
  have h3 : (3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2)) / D ≤
      (3 * Real.pi ^ 2 * lam / (8 * η ^ 2)) * ((Real.log (L n : ℝ))⁻¹) ^ 2 := by
    have hinv_h : (h n)⁻¹ ≤ D⁻¹ := inv_anti₀ hD_pos hh_ge
    calc
      (3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2)) / D =
          (3 * lam * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2 * D)) * (h n)⁻¹ := by
        field_simp [hh_pos.ne', hmn.ne', hη.ne', hD_pos.ne']
      _ ≤ (3 * lam * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2 * D)) * D⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_h (by positivity)
      _ = (3 * Real.pi ^ 2 * lam / (8 * η ^ 2)) * ((Real.log (L n : ℝ))⁻¹) ^ 2 := by
        dsimp [D]
        field_simp [hLpos.ne', hlog_pos.ne', Real.pi_pos.ne', hmn.ne', hη.ne']
  calc
    _ ≤ (((L n : ℝ) ^ 2 / η + 3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2)) +
          C / (2 * m n) * (L n : ℝ) ^ 2) / D := div_le_div_of_nonneg_right htot hD_pos.le
    _ = ((L n : ℝ) ^ 2 / η) / D +
          (3 * (lam / h n) * (L n : ℝ) ^ 4 / (8 * η ^ 2 * m n ^ 2)) / D +
          (C / (2 * m n) * (L n : ℝ) ^ 2) / D := by ring
    _ ≤ (C * Real.pi / 2 + Real.pi / η) * (Real.log (L n : ℝ))⁻¹ +
          (3 * Real.pi ^ 2 * lam / (8 * η ^ 2)) * ((Real.log (L n : ℝ))⁻¹) ^ 2 := by linarith

end UniformResolvent

section AbelAndMixing

private theorem cyclic_tv_unimodal {L : ℕ} [NeZero L] (hL2 : 2 ≤ L)
    (f : ZMod L → ℝ) (hnn : ∀ x, 0 ≤ f x)
    (hdec : ∀ j : ℕ, j < L / 2 → f ((j + 1 : ℕ) : ZMod L) ≤ f (j : ZMod L))
    (hinc : ∀ j : ℕ, L / 2 ≤ j → j + 1 < L → f (j : ZMod L) ≤ f ((j + 1 : ℕ) : ZMod L))
    (hwrap : f (((L - 1 : ℕ) : ZMod L)) ≤ f 0) :
    ∑ x : ZMod L, |f x - f (x - 1)| ≤ 2 * f 0 := by
  have heq_range : ∑ x : ZMod L, |f x - f (x - 1)| =
      ∑ j ∈ Finset.range L, |f (j : ZMod L) - f ((j : ZMod L) - 1)| := by
    let e : Fin L ≃ ZMod L :=
      { toFun := fun i => (i.val : ZMod L)
        invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
        left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        right_inv := fun a => ZMod.natCast_zmod_val a }
    rw [← Equiv.sum_comp e]
    exact Fin.sum_univ_eq_sum_range (fun j => |f (j : ZMod L) - f ((j : ZMod L) - 1)|) L
  rw [heq_range]
  set M : ℕ := L / 2
  have hML : M < L := by omega
  have hsplit : Finset.range L = {0} ∪ Finset.Icc 1 M ∪ Finset.Icc (M + 1) (L - 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · have h0 : |f ((0 : ℕ) : ZMod L) - f (((0 : ℕ) : ZMod L) - 1)| =
        f 0 - f ((L - 1 : ℕ) : ZMod L) := by
      have hm1 : ((0 : ZMod L) - 1) = ((L - 1 : ℕ) : ZMod L) := by
        rw [zero_sub, Nat.cast_sub (by omega : 1 ≤ L), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [Nat.cast_zero, hm1, abs_of_nonneg (sub_nonneg.2 hwrap)]
    have hdec_sum : ∑ j ∈ Finset.Icc 1 M, |f (j : ZMod L) - f ((j : ZMod L) - 1)| =
        f 0 - f (M : ZMod L) := by
      have hterm : ∀ j ∈ Finset.Icc 1 M,
          |f (j : ZMod L) - f ((j : ZMod L) - 1)| =
            f ((j - 1 : ℕ) : ZMod L) - f (j : ZMod L) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hjM : j ≤ M := (Finset.mem_Icc.1 hj).2
        have hsub : ((j : ZMod L) - 1) = ((j - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub hj1, Nat.cast_one]
        rw [hsub]
        have hd := hdec (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hd
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hd)]
      rw [Finset.sum_congr rfl hterm]
      clear hterm hdec hinc hwrap h0
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hinc_sum : ∑ j ∈ Finset.Icc (M + 1) (L - 1), |f (j : ZMod L) - f ((j : ZMod L) - 1)| =
        f ((L - 1 : ℕ) : ZMod L) - f (M : ZMod L) := by
      have hterm : ∀ j ∈ Finset.Icc (M + 1) (L - 1),
          |f (j : ZMod L) - f ((j : ZMod L) - 1)| =
            f (j : ZMod L) - f ((j - 1 : ℕ) : ZMod L) := by
        intro j hj
        have hj1 : M + 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hjL : j ≤ L - 1 := (Finset.mem_Icc.1 hj).2
        have hsub : ((j : ZMod L) - 1) = ((j - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        rw [hsub]
        have hi := hinc (j - 1) (by omega) (by omega)
        rw [show j - 1 + 1 = j by omega] at hi
        rw [abs_of_nonneg (sub_nonneg.2 hi)]
      rw [Finset.sum_congr rfl hterm]
      have htele (k : ℕ) (hk : M ≤ k) :
          ∑ j ∈ Finset.Icc (M + 1) k, (f (j : ZMod L) - f ((j - 1 : ℕ) : ZMod L)) =
            f (k : ZMod L) - f (M : ZMod L) := by
        clear hterm hdec hinc hwrap h0 hdec_sum
        induction k with
        | zero =>
          have hM0 : M = 0 := by omega
          rw [hM0]
          simp
        | succ m ih =>
          rcases eq_or_lt_of_le hk with hEq | hlt
          · rw [hEq]
            simp
          · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
            simp only [Nat.add_sub_cancel]
            ring
      exact htele (L - 1) (by omega)
    rw [h0, hdec_sum, hinc_sum]
    linarith [hnn (M : ZMod L)]
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2
    omega

private theorem sum_inv_sin_sq_1d_le (L : ℕ) [NeZero L] :
    ∑ a ∈ (Finset.univ : Finset (ZMod L)).erase 0,
      (Real.sin (Real.pi * (a.val : ℝ) / L) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hpart : (Finset.univ : Finset (ZMod L)).erase 0 =
      (Finset.Icc 1 L).biUnion fun r =>
        (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = r := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_filter, true_and]
    constructor
    · intro ha
      exact ⟨torusDist L a, ⟨torusDist_pos_of_ne_zero ha,
        by have := torusDist_le_half L a; omega⟩, rfl⟩
    · rintro ⟨r, ⟨hr1, _⟩, hr⟩ h0
      subst h0
      rw [torusDist_zero] at hr
      omega
  rw [hpart, Finset.sum_biUnion]
  · calc
      _ ≤ ∑ r ∈ Finset.Icc 1 L, (2 : ℝ) * ((L : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
        have hterm (a : ZMod L)
            (ha : a ∈ (Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = r) :
            (Real.sin (Real.pi * (a.val : ℝ) / L) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := by
          have har : torusDist L a = r := (Finset.mem_filter.1 ha).2
          rw [sin_pi_val_div_eq_sin_torusDist, har]
          have h0 : 0 ≤ Real.pi * (r : ℝ) / L := by positivity
          have hle : Real.pi * (r : ℝ) / L ≤ Real.pi / 2 := by
            have hd : (2 : ℝ) * (r : ℝ) ≤ L := by
              have := torusDist_le_half L a
              rw [har] at this
              exact_mod_cast this
            rw [div_le_div_iff₀ hL two_pos]
            nlinarith [Real.pi_pos]
          have hj := Real.mul_le_sin h0 hle
          have hlow : 2 * (r : ℝ) / L ≤ Real.sin (Real.pi * (r : ℝ) / L) := by
            have heq : 2 / Real.pi * (Real.pi * (r : ℝ) / L) = 2 * (r : ℝ) / L := by
              field_simp [Real.pi_pos.ne', hL.ne']
            rwa [heq] at hj
          have hsq : 4 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ Real.sin (Real.pi * (r : ℝ) / L) ^ 2 := by
            calc
              4 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2 = (2 * (r : ℝ) / L) ^ 2 := by ring
              _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 2
          calc
            _ ≤ (4 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
            _ = (L : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := by field_simp
        calc
          _ ≤ ∑ _a ∈ (Finset.univ : Finset (ZMod L)).filter (fun a => torusDist L a = r),
                (L : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := Finset.sum_le_sum hterm
          _ = (((Finset.univ : Finset (ZMod L)).filter fun a => torusDist L a = r).card : ℝ) *
                ((L : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((L : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_torusDist_eq_le L r) (by positivity)
      _ = ((L : ℝ) ^ 2 / 2) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ((L : ℝ) ^ 2 / 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_two L) (by positivity)
      _ = (L : ℝ) ^ 2 := by ring
  · intro r1 _ r2 _ hne
    refine Finset.disjoint_left.2 fun a ha1 ha2 => ?_
    exact hne ((Finset.mem_filter.1 ha1).2.symm.trans (Finset.mem_filter.1 ha2).2)

private theorem sin_sq_pi_div_mono {L : ℕ} [NeZero L] {j : ℕ} (hj : j < L / 2) :
    Real.sin (Real.pi * ((j : ZMod L).val : ℝ) / L) ^ 2 ≤
      Real.sin (Real.pi * (((j + 1 : ℕ) : ZMod L).val : ℝ) / L) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hv1 : (j : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
  have hv2 : ((j + 1 : ℕ) : ZMod L).val = j + 1 := ZMod.val_natCast_of_lt (by omega)
  rw [hv1, hv2]
  have h1 : Real.pi * (j : ℝ) / L ≤ Real.pi * ((j + 1 : ℕ) : ℝ) / L := by
    gcongr
    exact_mod_cast Nat.le_succ j
  have hlo : -(Real.pi / 2) ≤ Real.pi * (j : ℝ) / L := by
    have : 0 ≤ Real.pi * (j : ℝ) / L := by positivity
    linarith [Real.pi_pos]
  have hhi : Real.pi * ((j + 1 : ℕ) : ℝ) / L ≤ Real.pi / 2 := by
    have : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (j + 1) ≤ L)
    rw [div_le_div_iff₀ hL two_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hlo hhi h1
  have hnn : 0 ≤ Real.sin (Real.pi * (j : ℝ) / L) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (h1.trans (hhi.trans (by linarith [Real.pi_pos])))
  exact pow_le_pow_left₀ hnn hsin 2

private theorem sin_sq_pi_div_anti {L : ℕ} [NeZero L] {j : ℕ} (h1 : L / 2 ≤ j) (h2 : j + 1 < L) :
    Real.sin (Real.pi * (((j + 1 : ℕ) : ZMod L).val : ℝ) / L) ^ 2 ≤
      Real.sin (Real.pi * ((j : ZMod L).val : ℝ) / L) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hv1 : (j : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
  have hv2 : ((j + 1 : ℕ) : ZMod L).val = j + 1 := ZMod.val_natCast_of_lt (by omega)
  rw [hv1, hv2]
  have hsym (k : ℕ) (hk : k ≤ L) :
      Real.sin (Real.pi * (k : ℝ) / L) = Real.sin (Real.pi * ((L - k : ℕ) : ℝ) / L) := by
    rw [Nat.cast_sub hk]
    have heq : Real.pi * ((L : ℝ) - (k : ℝ)) / L = Real.pi - Real.pi * (k : ℝ) / L := by
      field_simp [hL.ne']
    rw [heq, Real.sin_pi_sub]
  by_cases hodd : 2 * (L - j) ≤ L
  · rw [hsym j (by omega), hsym (j + 1) (by omega)]
    have hle : Real.pi * ((L - (j + 1) : ℕ) : ℝ) / L ≤ Real.pi * ((L - j : ℕ) : ℝ) / L := by
      have hnat0 : L - (j + 1) ≤ L - j := by omega
      have hnat : ((L - (j + 1) : ℕ) : ℝ) ≤ ((L - j : ℕ) : ℝ) := by exact_mod_cast hnat0
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnat Real.pi_pos.le) hL.le
    have hlo : -(Real.pi / 2) ≤ Real.pi * ((L - (j + 1) : ℕ) : ℝ) / L := by
      have : 0 ≤ Real.pi * ((L - (j + 1) : ℕ) : ℝ) / L := by positivity
      linarith [Real.pi_pos]
    have hhi : Real.pi * ((L - j : ℕ) : ℝ) / L ≤ Real.pi / 2 := by
      have : (2 : ℝ) * ((L - j : ℕ) : ℝ) ≤ L := by exact_mod_cast hodd
      rw [div_le_div_iff₀ hL two_pos]
      nlinarith [Real.pi_pos]
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hlo hhi hle
    have hnn : 0 ≤ Real.sin (Real.pi * ((L - (j + 1) : ℕ) : ℝ) / L) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (hle.trans (hhi.trans (by linarith [Real.pi_pos])))
    exact pow_le_pow_left₀ hnn hsin 2
  · have heq : L - (j + 1) = j := by omega
    rw [hsym (j + 1) (by omega), heq]

private theorem abel_resolvent_coord0 {L : ℕ} [NeZero L] (hL2 : 2 ≤ L)
    {μ ν c : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) (hc : 0 < c)
    {z : FiniteTorus 2 L} (hz : c * (L : ℝ) ≤ (torusDist L (z 0) : ℝ)) :
    ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        (torus2Char L k z) / ((μ + 2 * ν * torus2Eig L k : ℝ) : ℂ)‖ ≤
      (1 / 8 + 5 / (16 * c)) * (L : ℝ) ^ 2 / ν := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  let e1 : FiniteTorus 2 L := torusUnit 2 L 0
  have he1_ne : e1 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [e1, torusUnit, ↓reduceIte, Pi.zero_apply] at h0
    have : Fact (1 < L) := ⟨by omega⟩
    have h10 : (1 : ZMod L).val = 0 := by rw [h0, ZMod.val_zero]
    rw [ZMod.val_one L] at h10
    omega
  have he1_eig : torus2Eig L e1 = Real.sin (Real.pi * (1 : ℝ) / L) ^ 2 := by
    unfold torus2Eig
    have : Fact (1 < L) := ⟨by omega⟩
    have h0 : (e1 0).val = 1 := by
      simp only [e1, torusUnit, ↓reduceIte]
      exact ZMod.val_one L
    have h1 : (e1 1).val = 0 := by simp [e1, torusUnit]
    rw [h0, h1]
    simp
  have hsin1_ge : (2 : ℝ) / L ≤ Real.sin (Real.pi * (1 : ℝ) / L) := by
    have h0 : 0 ≤ Real.pi * (1 : ℝ) / L := by positivity
    have hle : Real.pi * (1 : ℝ) / L ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hL two_pos]
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin h0 hle
    have heq : 2 / Real.pi * (Real.pi * (1 : ℝ) / L) = 2 / L := by
      field_simp [Real.pi_pos.ne', hL.ne']
    rwa [heq] at hj
  have hsin1_sq_pos : 0 < Real.sin (Real.pi * (1 : ℝ) / L) ^ 2 := by
    have : (0 : ℝ) < 2 / L := by positivity
    have : 0 < Real.sin (Real.pi * (1 : ℝ) / L) := this.trans_le hsin1_ge
    positivity
  have hinv_sin1 : (Real.sin (Real.pi * (1 : ℝ) / L) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 / 4 := by
    have hsq : 4 / (L : ℝ) ^ 2 ≤ Real.sin (Real.pi * (1 : ℝ) / L) ^ 2 := by
      calc
        4 / (L : ℝ) ^ 2 = (2 / L) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hsin1_ge 2
    calc
      _ ≤ (4 / (L : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = (L : ℝ) ^ 2 / 4 := by field_simp
  let a : FiniteTorus 2 L → ℝ := fun k =>
    if k = 0 then (μ + 2 * ν * torus2Eig L e1)⁻¹ else (μ + 2 * ν * torus2Eig L k)⁻¹
  have ha_nn (k : FiniteTorus 2 L) : 0 ≤ a k := by
    dsimp [a]
    split_ifs with hk
    · have := torus2Eig_pos_of_ne_zero he1_ne
      positivity
    · have := torus2Eig_pos_of_ne_zero hk
      positivity
  have ha0_le : a 0 ≤ (L : ℝ) ^ 2 / (8 * ν) := by
    simp only [a, ↓reduceIte, he1_eig]
    calc
      (μ + 2 * ν * Real.sin (Real.pi * 1 / L) ^ 2)⁻¹ ≤
          (2 * ν * Real.sin (Real.pi * 1 / L) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      _ = (2 * ν)⁻¹ * (Real.sin (Real.pi * 1 / L) ^ 2)⁻¹ := by rw [mul_inv]
      _ ≤ (2 * ν)⁻¹ * ((L : ℝ) ^ 2 / 4) := mul_le_mul_of_nonneg_left hinv_sin1 (by positivity)
      _ = (L : ℝ) ^ 2 / (8 * ν) := by ring
  let ζ : ℂ := torus2Char L e1 z
  have hζ_eq : ζ = torus1Char L (z 0) 1 := by
    dsimp [ζ]
    rw [torus2Char_apply, torus1Char_symm]
    simp [e1, torusUnit, torus1Char_zero_left]
  have h1ζ : 4 * c ≤ ‖(1 : ℂ) - ζ‖ := by
    rw [hζ_eq, norm_one_sub_torus1Char_one]
    have h0 : 0 ≤ Real.pi * (torusDist L (z 0) : ℝ) / L := by positivity
    have hle : Real.pi * (torusDist L (z 0) : ℝ) / L ≤ Real.pi / 2 := by
      have hd : (2 : ℝ) * (torusDist L (z 0) : ℝ) ≤ L := by exact_mod_cast torusDist_le_half L (z 0)
      rw [div_le_div_iff₀ hL two_pos]
      nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin h0 hle
    have hlow : 2 * (torusDist L (z 0) : ℝ) / L ≤
        Real.sin (Real.pi * (torusDist L (z 0) : ℝ) / L) := by
      have heq : 2 / Real.pi * (Real.pi * (torusDist L (z 0) : ℝ) / L) =
          2 * (torusDist L (z 0) : ℝ) / L := by
        field_simp [Real.pi_pos.ne', hL.ne']
      rwa [heq] at hj
    have h2c : 2 * c ≤ 2 * (torusDist L (z 0) : ℝ) / L := by
      rw [le_div_iff₀ hL]
      linarith
    linarith
  have hshift : ((1 : ℂ) - ζ) * ∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z =
      ∑ k : FiniteTorus 2 L, ((a k - a (k - e1) : ℝ) : ℂ) * torus2Char L k z := by
    have hζ_sum : ζ * ∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z =
        ∑ k : FiniteTorus 2 L, (a (k - e1) : ℂ) * torus2Char L k z := by
      rw [Finset.mul_sum]
      calc
        ∑ k : FiniteTorus 2 L, ζ * ((a k : ℂ) * torus2Char L k z) =
            ∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L (k + e1) z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [torus2Char_add_left]
          dsimp [ζ]
          ring
        _ = ∑ k : FiniteTorus 2 L, (a (k - e1) : ℂ) * torus2Char L k z := by
          have := Equiv.sum_comp (Equiv.addRight e1)
            (fun k => (a (k - e1) : ℂ) * torus2Char L k z)
          simpa only [Equiv.coe_addRight, add_sub_cancel_right] using this
    calc
      ((1 : ℂ) - ζ) * ∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z =
          (∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z) -
            ζ * ∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z := by ring
      _ = (∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z) -
            ∑ k : FiniteTorus 2 L, (a (k - e1) : ℂ) * torus2Char L k z := by rw [hζ_sum]
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        ring
  have htv_bound : ∑ k : FiniteTorus 2 L, |a k - a (k - e1)| ≤ 5 * (L : ℝ) ^ 2 / (4 * ν) := by
    let pairEquiv : ZMod L × ZMod L ≃ FiniteTorus 2 L :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun k => (k 0, k 1)
        left_inv := fun _ => rfl
        right_inv := fun k => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    have hslice (k2 : ZMod L) :
        ∑ k1 : ZMod L, |a (pairEquiv (k1, k2)) - a (pairEquiv (k1, k2) - e1)| ≤
          if k2 = 0 then (L : ℝ) ^ 2 / (4 * ν)
          else (ν * Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹ := by
      let f : ZMod L → ℝ := fun k1 => a (pairEquiv (k1, k2))
      have hsub_eq (k1 : ZMod L) : pairEquiv (k1, k2) - e1 = pairEquiv (k1 - 1, k2) := by
        ext i
        fin_cases i <;> simp [pairEquiv, e1, torusUnit]
      simp_rw [hsub_eq]
      change ∑ k1 : ZMod L, |f k1 - f (k1 - 1)| ≤ _
      have hf_nn : ∀ k1, 0 ≤ f k1 := fun k1 => ha_nn _
      by_cases hk2 : k2 = 0
      · subst hk2
        rw [ite_eq_left rfl]
        have hf0 : f 0 = (μ + 2 * ν * Real.sin (Real.pi * (1 : ℝ) / L) ^ 2)⁻¹ := by
          have hp0 : pairEquiv (0, 0) = 0 := funext fun i => by fin_cases i <;> rfl
          simp [f, a, hp0, he1_eig]
        have hf_ne (k1 : ZMod L) (hk1 : k1 ≠ 0) :
            f k1 = (μ + 2 * ν * Real.sin (Real.pi * (k1.val : ℝ) / L) ^ 2)⁻¹ := by
          have hpne : pairEquiv (k1, 0) ≠ 0 := fun h => hk1 (congrFun h 0)
          have hp0 : pairEquiv (k1, 0) 0 = k1 := rfl
          have hp1 : pairEquiv (k1, 0) 1 = 0 := rfl
          dsimp only [f, a]
          rw [ite_eq_right hpne]
          simp [torus2Eig, hp0, hp1]
        have hdec : ∀ j : ℕ, j < L / 2 → f ((j + 1 : ℕ) : ZMod L) ≤ f (j : ZMod L) := by
          intro j hj
          have hj1_ne : ((j + 1 : ℕ) : ZMod L) ≠ 0 := by
            intro h
            have hv : ((j + 1 : ℕ) : ZMod L).val = 0 := by rw [h, ZMod.val_zero]
            rw [ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          rcases eq_or_ne j 0 with rfl | hj0
          · have : Fact (1 < L) := ⟨by omega⟩
            have h1v : (1 : ZMod L).val = 1 := ZMod.val_one L
            have h1ne : (1 : ZMod L) ≠ 0 := by simpa only [zero_add, Nat.cast_one] using hj1_ne
            rw [Nat.cast_zero, zero_add, Nat.cast_one, hf0, hf_ne 1 h1ne]
            simp [h1v]
          · have hj_ne : (j : ZMod L) ≠ 0 := by
              intro h
              have hv : (j : ZMod L).val = 0 := by rw [h, ZMod.val_zero]
              rw [ZMod.val_natCast_of_lt (by omega)] at hv
              omega
            rw [hf_ne _ hj1_ne, hf_ne _ hj_ne]
            have hmono := sin_sq_pi_div_mono (L := L) hj
            have hpos : 0 < μ + 2 * ν * Real.sin (Real.pi * ((j : ZMod L).val : ℝ) / L) ^ 2 := by
              have hne : pairEquiv ((j : ZMod L), 0) ≠ 0 := fun h => hj_ne (congrFun h 0)
              have he := torus2Eig_pos_of_ne_zero hne
              have he' : 0 < Real.sin (Real.pi * ((j : ZMod L).val : ℝ) / L) ^ 2 := by
                simpa [torus2Eig, pairEquiv] using he
              positivity
            exact inv_anti₀ hpos (by nlinarith [hmono, hν])
        have hinc : ∀ j : ℕ, L / 2 ≤ j → j + 1 < L →
            f (j : ZMod L) ≤ f ((j + 1 : ℕ) : ZMod L) := by
          intro j h1 h2
          have hj_ne : (j : ZMod L) ≠ 0 := by
            intro h
            have hv : (j : ZMod L).val = 0 := by rw [h, ZMod.val_zero]
            rw [ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          have hj1_ne : ((j + 1 : ℕ) : ZMod L) ≠ 0 := by
            intro h
            have hv : ((j + 1 : ℕ) : ZMod L).val = 0 := by rw [h, ZMod.val_zero]
            rw [ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          rw [hf_ne _ hj_ne, hf_ne _ hj1_ne]
          have hanti := sin_sq_pi_div_anti (L := L) h1 h2
          have hpos : 0 < μ + 2 * ν *
              Real.sin (Real.pi * (((j + 1 : ℕ) : ZMod L).val : ℝ) / L) ^ 2 := by
            have hne : pairEquiv (((j + 1 : ℕ) : ZMod L), 0) ≠ 0 :=
              fun h => hj1_ne (congrFun h 0)
            have he := torus2Eig_pos_of_ne_zero hne
            have he' : 0 < Real.sin (Real.pi * (((j + 1 : ℕ) : ZMod L).val : ℝ) / L) ^ 2 := by
              simpa [torus2Eig, pairEquiv] using he
            positivity
          exact inv_anti₀ hpos (by nlinarith [hanti, hν])
        have hwrap : f ((L - 1 : ℕ) : ZMod L) ≤ f 0 := by
          have hne : ((L - 1 : ℕ) : ZMod L) ≠ 0 := by
            intro h
            have hv : ((L - 1 : ℕ) : ZMod L).val = 0 := by rw [h, ZMod.val_zero]
            rw [ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          rw [hf_ne _ hne, hf0]
          have hval : ((L - 1 : ℕ) : ZMod L).val = L - 1 := ZMod.val_natCast_of_lt (by omega)
          rw [hval, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
          have heq : Real.pi * ((L : ℝ) - 1) / L = Real.pi - Real.pi * 1 / L := by
            field_simp [hL.ne']
          rw [heq, Real.sin_pi_sub]
        have htv := cyclic_tv_unimodal hL2 f hf_nn hdec hinc hwrap
        have hf0_le : 2 * f 0 ≤ (L : ℝ) ^ 2 / (4 * ν) := by
          have hp0 : pairEquiv (0, 0) = 0 := funext fun i => by fin_cases i <;> rfl
          have : f 0 = a 0 := by simp [f, hp0]
          rw [this]
          have h4 : (L : ℝ) ^ 2 / (4 * ν) = 2 * ((L : ℝ) ^ 2 / (8 * ν)) := by ring
          linarith [ha0_le]
        exact htv.trans hf0_le
      · rw [ite_eq_right hk2]
        have hsin2_pos : 0 < Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2 := by
          have hne : pairEquiv (0, k2) ≠ 0 := fun h => hk2 (congrFun h 1)
          have he := torus2Eig_pos_of_ne_zero hne
          simpa [torus2Eig, pairEquiv] using he
        have hf_eq (k1 : ZMod L) :
            f k1 = (μ + 2 * ν * (Real.sin (Real.pi * (k1.val : ℝ) / L) ^ 2 +
              Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2))⁻¹ := by
          have hpne : pairEquiv (k1, k2) ≠ 0 := fun h => hk2 (congrFun h 1)
          have hp0 : pairEquiv (k1, k2) 0 = k1 := rfl
          have hp1 : pairEquiv (k1, k2) 1 = k2 := rfl
          dsimp only [f, a]
          rw [ite_eq_right hpne]
          simp [torus2Eig, hp0, hp1]
        have hdec : ∀ j : ℕ, j < L / 2 → f ((j + 1 : ℕ) : ZMod L) ≤ f (j : ZMod L) := by
          intro j hj
          rw [hf_eq, hf_eq]
          have hmono := sin_sq_pi_div_mono (L := L) hj
          exact inv_anti₀ (by positivity) (by nlinarith [hν])
        have hinc : ∀ j : ℕ, L / 2 ≤ j → j + 1 < L →
            f (j : ZMod L) ≤ f ((j + 1 : ℕ) : ZMod L) := by
          intro j h1 h2
          rw [hf_eq, hf_eq]
          have hanti := sin_sq_pi_div_anti (L := L) h1 h2
          exact inv_anti₀ (by positivity) (by nlinarith [hν])
        have hwrap : f ((L - 1 : ℕ) : ZMod L) ≤ f 0 := by
          rw [hf_eq, hf_eq]
          simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
            zero_pow two_ne_zero, zero_add]
          have hsq := sq_nonneg (Real.sin (Real.pi * (((L - 1 : ℕ) : ZMod L).val : ℝ) / L))
          exact inv_anti₀ (by positivity) (by nlinarith [hν])
        have htv := cyclic_tv_unimodal hL2 f hf_nn hdec hinc hwrap
        have hf0_le : 2 * f 0 ≤ (ν * Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹ := by
          rw [hf_eq]
          simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
            zero_pow two_ne_zero, zero_add]
          calc
            2 * (μ + 2 * ν * Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹ ≤
                2 * (2 * ν * Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by norm_num)
            _ = (ν * Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹ := by
              field_simp [hν.ne', hsin2_pos.ne']
        exact htv.trans hf0_le
    calc
      _ ≤ ∑ k2 : ZMod L, (if k2 = 0 then (L : ℝ) ^ 2 / (4 * ν)
            else (ν * Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun k2 _ => hslice k2
      _ = (L : ℝ) ^ 2 / (4 * ν) +
          ν⁻¹ * ∑ k2 ∈ (Finset.univ : Finset (ZMod L)).erase 0,
            (Real.sin (Real.pi * (k2.val : ℝ) / L) ^ 2)⁻¹ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod L)), ite_eq_left rfl,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k2 hk2 => ?_
        rw [ite_eq_right (Finset.mem_erase.1 hk2).1, mul_inv]
      _ ≤ (L : ℝ) ^ 2 / (4 * ν) + ν⁻¹ * (L : ℝ) ^ 2 :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (sum_inv_sin_sq_1d_le L) (inv_nonneg.2 hν.le)) _
      _ = 5 * (L : ℝ) ^ 2 / (4 * ν) := by field_simp [hν.ne']; ring
  have hnorm_full : ‖∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z‖ ≤
      5 * (L : ℝ) ^ 2 / (16 * c * ν) := by
    have hmul_norm : ‖(1 : ℂ) - ζ‖ * ‖∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z‖ ≤
        5 * (L : ℝ) ^ 2 / (4 * ν) := by
      rw [← norm_mul, hshift]
      calc
        _ ≤ ∑ k : FiniteTorus 2 L, ‖((a k - a (k - e1) : ℝ) : ℂ) * torus2Char L k z‖ :=
          norm_sum_le _ _
        _ = ∑ k : FiniteTorus 2 L, |a k - a (k - e1)| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, torus2Char_norm, mul_one]
        _ ≤ 5 * (L : ℝ) ^ 2 / (4 * ν) := htv_bound
    have h4c : 0 < 4 * c := by positivity
    have hle : 4 * c * ‖∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z‖ ≤
        5 * (L : ℝ) ^ 2 / (4 * ν) :=
      (mul_le_mul_of_nonneg_right h1ζ (norm_nonneg _)).trans hmul_norm
    rw [show 5 * (L : ℝ) ^ 2 / (16 * c * ν) = (5 * (L : ℝ) ^ 2 / (4 * ν)) / (4 * c) by
      field_simp [hν.ne', hc.ne']; ring]
    exact (le_div_iff₀' h4c).2 hle
  have hsum_eq :
      ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        (torus2Char L k z) / ((μ + 2 * ν * torus2Eig L k : ℝ) : ℂ) =
      (∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z) - (a 0 : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L)), torus2Char_zero_left,
      mul_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
    simp only [a, hk0, ↓reduceIte, Complex.ofReal_inv, inv_mul_eq_div]
  rw [hsum_eq]
  calc
    _ ≤ ‖∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z‖ + ‖(a 0 : ℂ)‖ := norm_sub_le _ _
    _ = ‖∑ k : FiniteTorus 2 L, (a k : ℂ) * torus2Char L k z‖ + a 0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn 0)]
    _ ≤ 5 * (L : ℝ) ^ 2 / (16 * c * ν) + (L : ℝ) ^ 2 / (8 * ν) := add_le_add hnorm_full ha0_le
    _ = (1 / 8 + 5 / (16 * c)) * (L : ℝ) ^ 2 / ν := by field_simp [hν.ne', hc.ne']; ring

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2_abel_resolvent_bound {L : ℕ} [NeZero L] (hL2 : 2 ≤ L)
    {μ ν c : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) (hc : 0 < c)
    {z : FiniteTorus 2 L}
    (hz : c * (L : ℝ) ≤ (max (torusDist L (z 0)) (torusDist L (z 1)) : ℝ)) :
    ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        (torus2Char L k z) / ((μ + 2 * ν * torus2Eig L k : ℝ) : ℂ)‖ ≤
      (1 / 8 + 5 / (16 * c)) * (L : ℝ) ^ 2 / ν := by
  rcases max_choice (torusDist L (z 0) : ℝ) (torusDist L (z 1) : ℝ) with h | h
  · rw [h] at hz
    exact abel_resolvent_coord0 hL2 hμ hν hc hz
  · rw [h] at hz
    let swap : FiniteTorus 2 L ≃ FiniteTorus 2 L :=
      { toFun := fun x i => if i = 0 then x 1 else x 0
        invFun := fun x i => if i = 0 then x 1 else x 0
        left_inv := fun x => funext fun i => by fin_cases i <;> rfl
        right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
    have hsw0 : swap 0 = 0 := funext fun i => by fin_cases i <;> rfl
    have heq :
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (torus2Char L k z) / ((μ + 2 * ν * torus2Eig L k : ℝ) : ℂ) =
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (torus2Char L k (swap z)) / ((μ + 2 * ν * torus2Eig L k : ℝ) : ℂ) := by
      refine Finset.sum_nbij swap ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
        intro h0
        exact hk (swap.injective (h0.trans hsw0.symm))
      · intro _ _ _ _ h; exact swap.injective h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact ⟨swap k, Finset.mem_coe.2 (Finset.mem_erase.2
          ⟨fun h0 => hk (by rw [← swap.apply_symm_apply k]; exact h0 ▸ hsw0), Finset.mem_univ _⟩),
          swap.apply_symm_apply k⟩
      · intro k _
        have hc_eq : torus2Char L k z = torus2Char L (swap k) (swap z) := by
          simp [torus2Char_apply, swap, mul_comm]
        have he_eq : torus2Eig L k = torus2Eig L (swap k) := by
          simp [torus2Eig, swap, add_comm]
        rw [hc_eq, he_eq]
    rw [heq]
    exact abel_resolvent_coord0 hL2 hμ hν hc (by simpa [swap] using hz)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
def torus2WalkChain (L : ℕ) [NeZero L] (ν : ℝ) (hν : 0 ≤ ν) : RateChain (FiniteTorus 2 L) where
  Q x y := ν * (nearestNeighborWeight 2 L 1 (y - x) - if x = y then 1 else 0)
  off_diag_nonneg x y hxy := by
    simp only [hxy, ↓reduceIte, sub_zero]
    exact mul_nonneg hν (nearestNeighborWeight_nonneg 1 ⟨zero_le_one, le_rfl⟩ _)
  row_sum x := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ x)]
    have hsum : ∑ y : FiniteTorus 2 L, nearestNeighborWeight 2 L 1 (y - x) = 1 := by
      have := Equiv.sum_comp (Equiv.subRight x) (nearestNeighborWeight 2 L 1)
      exact this.trans (nearestNeighborWeight_sum (L := L) two_pos 1)
    rw [hsum, sub_self, mul_zero]

private theorem torus2WalkChain_mul_char (L : ℕ) [NeZero L] {ν : ℝ} (hν : 0 ≤ ν)
    (k x : FiniteTorus 2 L) :
    ∑ y : FiniteTorus 2 L, ((torus2WalkChain L ν hν).Q x y : ℂ) * torus2Char L k y =
      ((-(ν * torus2Eig L k) : ℝ) : ℂ) * torus2Char L k x := by
  have h1 : ∑ y : FiniteTorus 2 L,
      ((nearestNeighborWeight 2 L 1 (y - x) : ℝ) : ℂ) * torus2Char L k y =
      nearestNeighborSymbol 2 L 1 (torus2Char L k) * torus2Char L k x := by
    rw [← nearestNeighborWeight_fourier, steppingFourier, Finset.sum_mul]
    calc
      _ = ∑ y : FiniteTorus 2 L, ((nearestNeighborWeight 2 L 1 (y - x) : ℝ) : ℂ) *
            (torus2Char L k (y - x) * torus2Char L k x) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [← (torus2Char L k).map_add_eq_mul, sub_add_cancel]
      _ = ∑ z : FiniteTorus 2 L, ((nearestNeighborWeight 2 L 1 z : ℝ) : ℂ) *
            torus2Char L k z * torus2Char L k x := by
        have hmul : ∀ y : FiniteTorus 2 L,
            ((nearestNeighborWeight 2 L 1 (y - x) : ℝ) : ℂ) *
              (torus2Char L k (y - x) * torus2Char L k x) =
            ((nearestNeighborWeight 2 L 1 (Equiv.subRight x y) : ℝ) : ℂ) *
              torus2Char L k (Equiv.subRight x y) * torus2Char L k x := fun y => by
          change _ = ((nearestNeighborWeight 2 L 1 (y - x) : ℝ) : ℂ) *
            torus2Char L k (y - x) * torus2Char L k x
          ring
        simp_rw [hmul]
        exact Equiv.sum_comp (Equiv.subRight x)
          (fun z => ((nearestNeighborWeight 2 L 1 z : ℝ) : ℂ) *
            torus2Char L k z * torus2Char L k x)
  have hQ : ∑ y : FiniteTorus 2 L, ((torus2WalkChain L ν hν).Q x y : ℂ) * torus2Char L k y =
      (ν : ℂ) * ((∑ y : FiniteTorus 2 L, ((nearestNeighborWeight 2 L 1 (y - x) : ℝ) : ℂ) *
        torus2Char L k y) - torus2Char L k x) := by
    have hite : torus2Char L k x =
        ∑ y : FiniteTorus 2 L, (if x = y then torus2Char L k y else 0) := by
      simp
    rw [hite, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [torus2WalkChain]
    split_ifs <;> push_cast <;> ring
  rw [hQ, h1, nearestNeighborSymbol_torus2Char]
  push_cast
  ring

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2WalkChain_semigroup_fourier (L : ℕ) [NeZero L] {ν : ℝ} (hν : 0 ≤ ν)
    (t : ℝ) (x y : FiniteTorus 2 L) :
    (((torus2WalkChain L ν hν).semigroup t x y : ℝ) : ℂ) =
      ((L : ℂ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L,
        ((Real.exp (-(ν * t * torus2Eig L k)) : ℝ) : ℂ) * torus2Char L k (y - x) := by
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  let F : ℝ → FiniteTorus 2 L → ℂ := fun s x =>
    ∑ z : FiniteTorus 2 L, (((torus2WalkChain L ν hν).semigroup s x z : ℝ) : ℂ) *
      torus2Char L (0 : FiniteTorus 2 L) z
  have heig_action (k : FiniteTorus 2 L) (s : ℝ) (x : FiniteTorus 2 L) :
      ∑ z : FiniteTorus 2 L, (((torus2WalkChain L ν hν).semigroup s x z : ℝ) : ℂ) *
        torus2Char L k z =
      ((Real.exp (-(ν * s * torus2Eig L k)) : ℝ) : ℂ) * torus2Char L k x := by
    let g : ℝ → FiniteTorus 2 L → ℂ := fun u w =>
      ((Real.exp (ν * u * torus2Eig L k) : ℝ) : ℂ) *
        ∑ z : FiniteTorus 2 L, (((torus2WalkChain L ν hν).semigroup u w z : ℝ) : ℂ) *
          torus2Char L k z
    have hderiv (u : ℝ) (w : FiniteTorus 2 L) : HasDerivAt (fun r => g r w) 0 u := by
      have h1 : HasDerivAt (fun r : ℝ => ((Real.exp (ν * r * torus2Eig L k) : ℝ) : ℂ))
          (((ν * torus2Eig L k * Real.exp (ν * u * torus2Eig L k) : ℝ) : ℂ)) u := by
        have hr : HasDerivAt (fun r : ℝ => Real.exp (ν * r * torus2Eig L k))
            (Real.exp (ν * u * torus2Eig L k) * (ν * 1 * torus2Eig L k)) u := by
          have ha : HasDerivAt (fun r : ℝ => ν * r * torus2Eig L k) (ν * 1 * torus2Eig L k) u :=
            ((hasDerivAt_id u).const_mul ν).mul_const (torus2Eig L k)
          exact ha.exp
        have hr' : HasDerivAt (fun r : ℝ => Real.exp (ν * r * torus2Eig L k))
            (ν * torus2Eig L k * Real.exp (ν * u * torus2Eig L k)) u := by
          convert hr using 1
          ring
        exact hr'.ofReal_comp
      have h2 : HasDerivAt
          (fun r : ℝ => ∑ z : FiniteTorus 2 L,
            (((torus2WalkChain L ν hν).semigroup r w z : ℝ) : ℂ) * torus2Char L k z)
          (∑ z : FiniteTorus 2 L,
            ((((torus2WalkChain L ν hν).semigroup u * (torus2WalkChain L ν hν).Q) w z : ℝ) : ℂ) *
              torus2Char L k z) u := by
        have hterm (z : FiniteTorus 2 L) : HasDerivAt
            (fun r : ℝ => (((torus2WalkChain L ν hν).semigroup r w z : ℝ) : ℂ) *
              torus2Char L k z)
            (((((torus2WalkChain L ν hν).semigroup u * (torus2WalkChain L ν hν).Q) w z : ℝ) : ℂ) *
              torus2Char L k z) u :=
          (((torus2WalkChain L ν hν).hasDerivAt_semigroup u w z).ofReal_comp).mul_const _
        simpa using HasDerivAt.fun_sum (u := Finset.univ) fun z _ => hterm z
      have hsum_q :
          ∑ z : FiniteTorus 2 L,
            ((((torus2WalkChain L ν hν).semigroup u * (torus2WalkChain L ν hν).Q) w z : ℝ) : ℂ) *
              torus2Char L k z =
          ((-(ν * torus2Eig L k) : ℝ) : ℂ) *
            ∑ v : FiniteTorus 2 L, (((torus2WalkChain L ν hν).semigroup u w v : ℝ) : ℂ) *
              torus2Char L k v := by
        simp_rw [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [torus2WalkChain_mul_char L hν k v]
        ring
      have hprod := h1.mul h2
      rw [hsum_q] at hprod
      convert hprod using 1
      push_cast
      ring
    have hconst : g s x = g 0 x :=
      is_const_of_deriv_eq_zero (fun u => (hderiv u x).differentiableAt)
        (fun u => (hderiv u x).deriv) s 0
    have hg0 : g 0 x = torus2Char L k x := by
      simp only [g, mul_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul,
        RateChain.semigroup_zero, Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hg0] at hconst
    have hmul := congrArg (fun z : ℂ => ((Real.exp (-(ν * s * torus2Eig L k)) : ℝ) : ℂ) * z) hconst
    dsimp [g] at hmul
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul] at hmul
    exact hmul
  have hinv := torus2_fourier_inversion L
    (fun z => (((torus2WalkChain L ν hν).semigroup t x z : ℝ) : ℂ)) y
  have hcoef (k : FiniteTorus 2 L) :
      ∑ z : FiniteTorus 2 L, (((torus2WalkChain L ν hν).semigroup t x z : ℝ) : ℂ) *
        torus2Char L k (-z) =
      ((Real.exp (-(ν * t * torus2Eig L k)) : ℝ) : ℂ) * torus2Char L k (-x) := by
    have hchar (z : FiniteTorus 2 L) : torus2Char L k (-z) = torus2Char L (-k) z := by
      rw [torus2Char_neg_right, torus2Char_symm L k z, ← torus2Char_neg_right,
        torus2Char_symm L z (-k)]
    have heig_neg : torus2Eig L (-k) = torus2Eig L k := by
      rw [torus2Eig_eq_torusDist, torus2Eig_eq_torusDist]
      simp [torusDist_neg]
    simp_rw [hchar]
    rw [heig_action (-k) t x, heig_neg, ← hchar]
  simp_rw [hcoef] at hinv
  have hfinal : ((L : ℂ) ^ 2) * (((torus2WalkChain L ν hν).semigroup t x y : ℝ) : ℂ) =
      ∑ k : FiniteTorus 2 L,
        ((Real.exp (-(ν * t * torus2Eig L k)) : ℝ) : ℂ) * torus2Char L k (y - x) := by
    rw [hinv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← (torus2Char L k).map_add_eq_mul, neg_add_eq_sub]
  apply mul_left_cancel₀ hL2
  rw [hfinal, ← mul_assoc, mul_inv_cancel₀ hL2, one_mul]

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have hsq (x y : ι) : (f x - f y) ^ 2 = f x ^ 2 - 2 * (f x * f y) + f y ^ 2 := by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2_rw_tv_mixing_le (L : ℕ) [NeZero L] {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hstep : Real.log 4 ≤ 8 * ν * t / (L : ℝ) ^ 2) (x : FiniteTorus 2 L) :
    (1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L, |(torus2WalkChain L ν hν.le).semigroup t x y -
        ((L : ℝ) ^ 2)⁻¹| ≤
      4 * Real.exp (-(4 * ν * t / (L : ℝ) ^ 2)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  let c : FiniteTorus 2 L → ℂ := fun k =>
    if k = 0 then 0 else ((Real.exp (-(ν * t * torus2Eig L k)) : ℝ) : ℂ) * torus2Char L k (-x)
  have hdiff (y : FiniteTorus 2 L) :
      (((torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) =
        ((L : ℂ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, c k * torus2Char L k y := by
    push_cast
    rw [torus2WalkChain_semigroup_fourier L hν.le t x y,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L)),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun k => c k * torus2Char L k y)
        (Finset.mem_univ (0 : FiniteTorus 2 L))]
    simp only [torus2Eig_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one,
      torus2Char_zero_left, mul_one, c, ↓reduceIte, zero_add, mul_add]
    have htail :
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          ((Real.exp (-(ν * t * torus2Eig L k)) : ℝ) : ℂ) * torus2Char L k (y - x) =
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (if k = 0 then 0 else ((Real.exp (-(ν * t * torus2Eig L k)) : ℝ) : ℂ) *
            torus2Char L k (-x)) * torus2Char L k y := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_right (Finset.mem_erase.1 hk).1, sub_eq_add_neg, add_comm y (-x),
        (torus2Char L k).map_add_eq_mul]
      ring
    rw [htail]
    ring
  have hl2 : (L : ℝ) ^ 2 * ∑ y : FiniteTorus 2 L,
        |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹| ^ 2 =
      ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        Real.exp (-(2 * ν * t * torus2Eig L k)) := by
    have hp := torus2_parseval L c
    have hlhs : ∑ y : FiniteTorus 2 L,
          ‖((L : ℂ) ^ 2)⁻¹ * ∑ k : FiniteTorus 2 L, c k * torus2Char L k y‖ ^ 2 =
        ∑ y : FiniteTorus 2 L,
          |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹| ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hdiff y, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs] at hp
    rw [hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L))]
    simp only [c, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.mem_erase.1 hk).1, norm_mul, torus2Char_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 1
    ring
  have hcs : (∑ y : FiniteTorus 2 L, |(torus2WalkChain L ν hν.le).semigroup t x y -
        ((L : ℝ) ^ 2)⁻¹|) ^ 2 ≤
      ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        Real.exp (-(2 * ν * t * torus2Eig L k)) := by
    rw [← hl2]
    have hcard : (Finset.univ : Finset (FiniteTorus 2 L)).card = L ^ 2 := by
      simp [FiniteTorus, ZMod.card]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (FiniteTorus 2 L)))
      (f := fun y => |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹|)
    simpa [hcard] using hsq
  set q : ℝ := Real.exp (-(8 * ν * t / (L : ℝ) ^ 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ 1 / 4 := by
    dsimp [q]
    have h4 : Real.exp (-(Real.log 4)) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [← h4]
    exact Real.exp_le_exp.2 (by linarith)
  have hexp_sum : ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
      Real.exp (-(2 * ν * t * torus2Eig L k)) ≤ 48 * q := by
    have hpart : (Finset.univ : Finset (FiniteTorus 2 L)).erase 0 =
        (Finset.Icc 1 L).biUnion fun r =>
          (Finset.univ : Finset (FiniteTorus 2 L)).filter
            fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_filter, true_and]
      constructor
      · intro hk
        have hex : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
          by_contra h
          push Not at h
          exact hk (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
        have hpos : 1 ≤ max (torusDist L (k 0)) (torusDist L (k 1)) := by
          rcases hex with h0 | h1
          · exact (torusDist_pos_of_ne_zero h0).trans_le (le_max_left _ _)
          · exact (torusDist_pos_of_ne_zero h1).trans_le (le_max_right _ _)
        have hle : max (torusDist L (k 0)) (torusDist L (k 1)) ≤ L := max_le
          (by have := torusDist_le_half L (k 0); omega)
          (by have := torusDist_le_half L (k 1); omega)
        exact ⟨max (torusDist L (k 0)) (torusDist L (k 1)), ⟨hpos, hle⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, _⟩, hmax⟩ h0
        subst h0
        simp only [Pi.zero_apply, torusDist_zero, max_self] at hmax
        omega
    rw [hpart, Finset.sum_biUnion]
    · calc
        _ ≤ ∑ r ∈ Finset.Icc 1 L, (12 * (r : ℝ)) * q ^ r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
          have hterm (k : FiniteTorus 2 L)
              (hk : k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).filter
                fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r) :
              Real.exp (-(2 * ν * t * torus2Eig L k)) ≤ q ^ r := by
            have hmax : max (torusDist L (k 0)) (torusDist L (k 1)) = r :=
              (Finset.mem_filter.1 hk).2
            have hge : (r : ℝ) ≤ (torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2 := by
              have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
              rcases max_choice (torusDist L (k 0)) (torusDist L (k 1)) with h | h
              · have h0 : torusDist L (k 0) = r := h.symm.trans hmax
                rw [h0]
                nlinarith [sq_nonneg (torusDist L (k 1) : ℝ)]
              · have h1 : torusDist L (k 1) = r := h.symm.trans hmax
                rw [h1]
                nlinarith [sq_nonneg (torusDist L (k 0) : ℝ)]
            have heig : (4 : ℝ) * (r : ℝ) / (L : ℝ) ^ 2 ≤ torus2Eig L k := by
              calc
                (4 : ℝ) * (r : ℝ) / (L : ℝ) ^ 2 = (4 : ℝ) * ((r : ℝ) / (L : ℝ) ^ 2) := by ring
                _ ≤ (4 : ℝ) * (((torusDist L (k 0) : ℝ) ^ 2 + (torusDist L (k 1) : ℝ) ^ 2) /
                      (L : ℝ) ^ 2) := by gcongr
                _ ≤ torus2Eig L k := torus2Eig_lower_bound L k
            dsimp [q]
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.2
            have hmul := mul_le_mul_of_nonneg_left heig (by positivity : (0 : ℝ) ≤ 2 * ν * t)
            have heq : 2 * ν * t * (4 * (r : ℝ) / (L : ℝ) ^ 2) =
                (r : ℝ) * (8 * ν * t / (L : ℝ) ^ 2) := by ring
            linarith
          calc
            _ ≤ ∑ _k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).filter
                  (fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r), q ^ r :=
              Finset.sum_le_sum hterm
            _ = (((Finset.univ : Finset (FiniteTorus 2 L)).filter
                  fun k => max (torusDist L (k 0)) (torusDist L (k 1)) = r).card : ℝ) * q ^ r := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (12 * (r : ℝ)) * q ^ r :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_shell_le L r hr1) (by positivity)
        _ ≤ 12 * ∑ r ∈ Finset.Icc 1 L, (2 * q) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          have hpow : (r : ℝ) ≤ (2 : ℝ) ^ r := by
            have : r ≤ 2 ^ r := Nat.le_of_lt (Nat.lt_two_pow_self (n := r))
            exact_mod_cast this
          calc
            12 * (r : ℝ) * q ^ r ≤ 12 * (2 : ℝ) ^ r * q ^ r := by
              have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 12)
              exact mul_le_mul_of_nonneg_right this (by positivity)
            _ = 12 * (2 * q) ^ r := by rw [mul_pow]; ring
        _ ≤ 12 * (4 * q) := by
          have hgeo (M : ℕ) : ∑ r ∈ Finset.Icc 1 M, (2 * q) ^ r ≤ 4 * q := by
            have h2q : 2 * q ≤ 1 / 2 := by linarith
            have hclosed (m : ℕ) : (1 - 2 * q) * ∑ r ∈ Finset.Icc 1 m, (2 * q) ^ r =
                2 * q - (2 * q) ^ (m + 1) := by
              induction m with
              | zero => simp
              | succ j ih =>
                rw [Finset.sum_Icc_succ_top (Nat.succ_pos j), mul_add, ih, pow_succ]
                ring
            have hc := hclosed M
            have hnn : 0 ≤ (2 * q) ^ (M + 1) := by positivity
            have h1 : (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 M, (2 * q) ^ r ≤ 2 * q := by
              have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 M, (2 * q) ^ r :=
                Finset.sum_nonneg fun _ _ => by positivity
              nlinarith
            linarith
          exact mul_le_mul_of_nonneg_left (hgeo L) (by norm_num)
        _ = 48 * q := by ring
    · intro r1 _ r2 _ hne
      refine Finset.disjoint_left.2 fun k hk1 hk2 => ?_
      exact hne ((Finset.mem_filter.1 hk1).2.symm.trans (Finset.mem_filter.1 hk2).2)
  have hsq_tv : ((1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L,
        |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 ≤
      (4 * Real.exp (-(4 * ν * t / (L : ℝ) ^ 2))) ^ 2 := by
    have hq_sq : (Real.exp (-(4 * ν * t / (L : ℝ) ^ 2))) ^ 2 = q := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h1 : (∑ y : FiniteTorus 2 L,
        |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 ≤ 48 * q :=
      hcs.trans hexp_sum
    have h2 : ((1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L,
          |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 =
        (1 / 4 : ℝ) * (∑ y : FiniteTorus 2 L,
          |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 := by ring
    rw [h2, mul_pow, hq_sq]
    nlinarith [hq_pos]
  have hnn_l : 0 ≤ (1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L,
      |(torus2WalkChain L ν hν.le).semigroup t x y - ((L : ℝ) ^ 2)⁻¹| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hnn_r : 0 ≤ 4 * Real.exp (-(4 * ν * t / (L : ℝ) ^ 2)) := by positivity
  nlinarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2_rw_tv_mixing_tendsto_zero
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (x : ∀ n, FiniteTorus 2 (L n)) :
    let s (n : ℕ) := (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n
    Tendsto (fun n => (1 / 2 : ℝ) * ∑ y : FiniteTorus 2 (L n),
      |(torus2WalkChain (L n) (ν n) (hν n).le).semigroup (s n) (x n) y -
        ((L n : ℝ) ^ 2)⁻¹|) atTop (𝓝 0) := by
  intro s
  have hsqrt : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 (Real.tendsto_log_atTop.comp hL) (max b 0 ^ 2)
      refine ⟨N, fun n hn => ?_⟩
      have h1 : max b 0 ≤ Real.sqrt (Real.log (L n : ℝ)) :=
        Real.le_sqrt_of_sq_le (hN n hn)
      exact (le_max_left b 0).trans h1
  have hexp0 : Tendsto (fun n => 4 * Real.exp (-(4 * Real.sqrt (Real.log (L n : ℝ)))))
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => 4 * Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt
    have hneg : Tendsto (fun n => -(4 * Real.sqrt (Real.log (L n : ℝ)))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h4
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_ hexp0
  filter_upwards [hL.eventually_ge_atTop 2, hsqrt.eventually_ge_atTop (Real.log 4 / 8)]
    with n hLn hsq
  have hLpos : (0 : ℝ) < L n := by linarith
  have hνn : 0 < ν n := hν n
  have hs_nn : 0 ≤ s n := by
    dsimp [s]
    have : 0 ≤ Real.log (L n : ℝ) := Real.log_nonneg (by linarith)
    positivity
  have hratio : 8 * ν n * s n / (L n : ℝ) ^ 2 = 8 * Real.sqrt (Real.log (L n : ℝ)) := by
    dsimp [s]
    field_simp [hνn.ne', hLpos.ne']
  have hratio4 : 4 * ν n * s n / (L n : ℝ) ^ 2 = 4 * Real.sqrt (Real.log (L n : ℝ)) := by
    dsimp [s]
    field_simp [hνn.ne', hLpos.ne']
  have hstep : Real.log 4 ≤ 8 * ν n * s n / (L n : ℝ) ^ 2 := by
    rw [hratio]
    linarith
  have htv := torus2_rw_tv_mixing_le (L n) hνn hs_nn hstep (x n)
  rwa [hratio4] at htv

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2_discrete_rw_tv_mixing_le (L : ℕ) [NeZero L] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (k : ℕ)
    (hstep : Real.log 4 ≤ 8 * m * (k : ℝ) / (L : ℝ) ^ 2) (x : FiniteTorus 2 L) :
    let C := torusMigration (L := L) two_pos m ⟨hm0.le, by linarith⟩
    (1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹| ≤
      4 * Real.exp (-(4 * m * (k : ℝ) / (L : ℝ) ^ 2)) := by
  intro C
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL2C : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hpow_char (j : ℕ) (ξ z : FiniteTorus 2 L) :
      ∑ y : FiniteTorus 2 L, (((C.P ^ j) z y : ℝ) : ℂ) * torus2Char L ξ y =
        (((1 - m * torus2Eig L ξ) ^ j : ℝ) : ℂ) * torus2Char L ξ z := by
    induction j generalizing z with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    | succ j ih =>
      rw [pow_succ']
      simp_rw [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner (u : FiniteTorus 2 L) :
          ∑ y : FiniteTorus 2 L, ((C.P z u : ℝ) : ℂ) * (((C.P ^ j) u y : ℝ) : ℂ) *
              torus2Char L ξ y =
            ((C.P z u : ℝ) : ℂ) * ((((1 - m * torus2Eig L ξ) ^ j : ℝ) : ℂ) *
              torus2Char L ξ u) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [ih u]
      simp_rw [hinner]
      have hstep1 : ∑ u : FiniteTorus 2 L, ((C.P z u : ℝ) : ℂ) * torus2Char L ξ u =
          ((1 - m * torus2Eig L ξ : ℝ) : ℂ) * torus2Char L ξ z := by
        rw [← nearestNeighborSymbol_torus2Char L m ξ, ← nearestNeighborWeight_fourier,
          steppingFourier, Finset.sum_mul]
        calc
          ∑ u : FiniteTorus 2 L, ((nearestNeighborWeight 2 L m (u - z) : ℝ) : ℂ) *
              torus2Char L ξ u =
            ∑ u : FiniteTorus 2 L, ((nearestNeighborWeight 2 L m (u - z) : ℝ) : ℂ) *
              (torus2Char L ξ (u - z) * torus2Char L ξ z) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            congr 1
            rw [← (torus2Char L ξ).map_add_eq_mul, sub_add_cancel]
          _ = ∑ v : FiniteTorus 2 L, ((nearestNeighborWeight 2 L m v : ℝ) : ℂ) *
              torus2Char L ξ v * torus2Char L ξ z := by
            have hmul : ∀ u : FiniteTorus 2 L,
                ((nearestNeighborWeight 2 L m (u - z) : ℝ) : ℂ) *
                  (torus2Char L ξ (u - z) * torus2Char L ξ z) =
                ((nearestNeighborWeight 2 L m (Equiv.subRight z u) : ℝ) : ℂ) *
                  torus2Char L ξ (Equiv.subRight z u) * torus2Char L ξ z := fun u => by
              change _ = ((nearestNeighborWeight 2 L m (u - z) : ℝ) : ℂ) *
                torus2Char L ξ (u - z) * torus2Char L ξ z
              ring
            simp_rw [hmul]
            exact Equiv.sum_comp (Equiv.subRight z)
              (fun v => ((nearestNeighborWeight 2 L m v : ℝ) : ℂ) *
                torus2Char L ξ v * torus2Char L ξ z)
      calc
        ∑ u : FiniteTorus 2 L, ((C.P z u : ℝ) : ℂ) *
            ((((1 - m * torus2Eig L ξ) ^ j : ℝ) : ℂ) * torus2Char L ξ u) =
          (((1 - m * torus2Eig L ξ) ^ j : ℝ) : ℂ) *
            ∑ u : FiniteTorus 2 L, ((C.P z u : ℝ) : ℂ) * torus2Char L ξ u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        _ = _ := by
          rw [hstep1]
          push_cast
          rw [pow_succ']
          ring
  have hfourier (y : FiniteTorus 2 L) :
      (((C.P ^ k) x y : ℝ) : ℂ) =
        ((L : ℂ) ^ 2)⁻¹ * ∑ ξ : FiniteTorus 2 L,
          (((1 - m * torus2Eig L ξ) ^ k : ℝ) : ℂ) * torus2Char L ξ (y - x) := by
    have hinv := torus2_fourier_inversion L (fun z => (((C.P ^ k) x z : ℝ) : ℂ)) y
    have hcoef (ξ : FiniteTorus 2 L) :
        ∑ z : FiniteTorus 2 L, (((C.P ^ k) x z : ℝ) : ℂ) * torus2Char L ξ (-z) =
          (((1 - m * torus2Eig L ξ) ^ k : ℝ) : ℂ) * torus2Char L ξ (-x) := by
      have hchar (z : FiniteTorus 2 L) : torus2Char L ξ (-z) = torus2Char L (-ξ) z := by
        rw [torus2Char_neg_right, torus2Char_symm L ξ z, ← torus2Char_neg_right,
          torus2Char_symm L z (-ξ)]
      have heig_neg : torus2Eig L (-ξ) = torus2Eig L ξ := by
        rw [torus2Eig_eq_torusDist, torus2Eig_eq_torusDist]
        simp [torusDist_neg]
      simp_rw [hchar]
      rw [hpow_char k (-ξ) x, heig_neg, ← hchar]
    simp_rw [hcoef] at hinv
    apply mul_left_cancel₀ hL2C
    rw [hinv, ← mul_assoc, mul_inv_cancel₀ hL2C, one_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_assoc, ← (torus2Char L ξ).map_add_eq_mul, neg_add_eq_sub]
  let coef : FiniteTorus 2 L → ℂ := fun ξ =>
    if ξ = 0 then 0 else (((1 - m * torus2Eig L ξ) ^ k : ℝ) : ℂ) * torus2Char L ξ (-x)
  have hdiff (y : FiniteTorus 2 L) :
      (((C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) =
        ((L : ℂ) ^ 2)⁻¹ * ∑ ξ : FiniteTorus 2 L, coef ξ * torus2Char L ξ y := by
    push_cast
    rw [hfourier y, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L)),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun ξ => coef ξ * torus2Char L ξ y)
        (Finset.mem_univ (0 : FiniteTorus 2 L))]
    simp only [torus2Eig_zero, mul_zero, sub_zero, one_pow, Complex.ofReal_one,
      torus2Char_zero_left, mul_one, coef, ↓reduceIte, zero_add, mul_add]
    have htail :
        ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (((1 - m * torus2Eig L ξ) ^ k : ℝ) : ℂ) * torus2Char L ξ (y - x) =
        ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
          (if ξ = 0 then 0 else (((1 - m * torus2Eig L ξ) ^ k : ℝ) : ℂ) *
            torus2Char L ξ (-x)) * torus2Char L ξ y := by
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      have hsub : y - x = -x + y := by abel
      rw [ite_eq_right (Finset.mem_erase.1 hξ).1, hsub, (torus2Char L ξ).map_add_eq_mul]
      ring
    rw [htail]
    ring
  have hl2 : (L : ℝ) ^ 2 * ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹| ^ 2 ≤
      ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        Real.exp (-(2 * m * (k : ℝ) * torus2Eig L ξ)) := by
    have hp := torus2_parseval L coef
    have hlhs : ∑ y : FiniteTorus 2 L,
          ‖((L : ℂ) ^ 2)⁻¹ * ∑ ξ : FiniteTorus 2 L, coef ξ * torus2Char L ξ y‖ ^ 2 =
        ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹| ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hdiff y, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs] at hp
    rw [hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L))]
    simp only [coef, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [ite_eq_right (Finset.mem_erase.1 hξ).1, norm_mul, torus2Char_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ 1 - m * torus2Eig L ξ := by nlinarith [torus2Eig_le_two L ξ]
    rw [abs_of_nonneg (pow_nonneg hnn k), ← pow_mul]
    have h1e : 1 - m * torus2Eig L ξ ≤ Real.exp (-(m * torus2Eig L ξ)) := by
      have := Real.add_one_le_exp (-(m * torus2Eig L ξ))
      linarith
    calc
      (1 - m * torus2Eig L ξ) ^ (k * 2) ≤ (Real.exp (-(m * torus2Eig L ξ))) ^ (k * 2) :=
        pow_le_pow_left₀ hnn h1e _
      _ = Real.exp (-(2 * m * (k : ℝ) * torus2Eig L ξ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hcs : (∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 ≤
      ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
        Real.exp (-(2 * m * (k : ℝ) * torus2Eig L ξ)) := by
    have hcard : (Finset.univ : Finset (FiniteTorus 2 L)).card = L ^ 2 := by
      simp [FiniteTorus, ZMod.card]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (FiniteTorus 2 L)))
      (f := fun y => |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹|)
    have hsq' : (∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 ≤
        (L : ℝ) ^ 2 * ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹| ^ 2 := by
      simpa [hcard] using hsq
    exact hsq'.trans hl2
  have htv_ct := torus2_rw_tv_mixing_le L hm0 (Nat.cast_nonneg k) hstep x
  set q : ℝ := Real.exp (-(8 * m * (k : ℝ) / (L : ℝ) ^ 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ 1 / 4 := by
    dsimp [q]
    have h4 : Real.exp (-(Real.log 4)) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [← h4]
    exact Real.exp_le_exp.2 (by linarith)
  have hexp_sum : ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0,
      Real.exp (-(2 * m * (k : ℝ) * torus2Eig L ξ)) ≤ 48 * q := by
    have hpart : (Finset.univ : Finset (FiniteTorus 2 L)).erase 0 =
        (Finset.Icc 1 L).biUnion fun r =>
          (Finset.univ : Finset (FiniteTorus 2 L)).filter
            fun ξ => max (torusDist L (ξ 0)) (torusDist L (ξ 1)) = r := by
      ext ξ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_filter, true_and]
      constructor
      · intro hξ
        have hex : ξ 0 ≠ 0 ∨ ξ 1 ≠ 0 := by
          by_contra h
          push Not at h
          exact hξ (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
        have hpos : 1 ≤ max (torusDist L (ξ 0)) (torusDist L (ξ 1)) := by
          rcases hex with h0 | h1
          · exact (torusDist_pos_of_ne_zero h0).trans_le (le_max_left _ _)
          · exact (torusDist_pos_of_ne_zero h1).trans_le (le_max_right _ _)
        have hle : max (torusDist L (ξ 0)) (torusDist L (ξ 1)) ≤ L := max_le
          (by have := torusDist_le_half L (ξ 0); omega)
          (by have := torusDist_le_half L (ξ 1); omega)
        exact ⟨max (torusDist L (ξ 0)) (torusDist L (ξ 1)), ⟨hpos, hle⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, _⟩, hmax⟩ h0
        subst h0
        simp only [Pi.zero_apply, torusDist_zero, max_self] at hmax
        omega
    rw [hpart, Finset.sum_biUnion]
    · calc
        _ ≤ ∑ r ∈ Finset.Icc 1 L, (12 * (r : ℝ)) * q ^ r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
          have hterm (ξ : FiniteTorus 2 L)
              (hξ : ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).filter
                fun ξ => max (torusDist L (ξ 0)) (torusDist L (ξ 1)) = r) :
              Real.exp (-(2 * m * (k : ℝ) * torus2Eig L ξ)) ≤ q ^ r := by
            have hmax : max (torusDist L (ξ 0)) (torusDist L (ξ 1)) = r :=
              (Finset.mem_filter.1 hξ).2
            have hge : (r : ℝ) ≤ (torusDist L (ξ 0) : ℝ) ^ 2 + (torusDist L (ξ 1) : ℝ) ^ 2 := by
              have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
              rcases max_choice (torusDist L (ξ 0)) (torusDist L (ξ 1)) with h | h
              · have h0 : torusDist L (ξ 0) = r := h.symm.trans hmax
                rw [h0]
                nlinarith [sq_nonneg (torusDist L (ξ 1) : ℝ)]
              · have h1 : torusDist L (ξ 1) = r := h.symm.trans hmax
                rw [h1]
                nlinarith [sq_nonneg (torusDist L (ξ 0) : ℝ)]
            have heig : (4 : ℝ) * (r : ℝ) / (L : ℝ) ^ 2 ≤ torus2Eig L ξ := by
              calc
                (4 : ℝ) * (r : ℝ) / (L : ℝ) ^ 2 = (4 : ℝ) * ((r : ℝ) / (L : ℝ) ^ 2) := by ring
                _ ≤ (4 : ℝ) * (((torusDist L (ξ 0) : ℝ) ^ 2 + (torusDist L (ξ 1) : ℝ) ^ 2) /
                      (L : ℝ) ^ 2) := by gcongr
                _ ≤ torus2Eig L ξ := torus2Eig_lower_bound L ξ
            dsimp [q]
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.2
            have hmul := mul_le_mul_of_nonneg_left heig
              (by positivity : (0 : ℝ) ≤ 2 * m * (k : ℝ))
            have heq : 2 * m * (k : ℝ) * (4 * (r : ℝ) / (L : ℝ) ^ 2) =
                (r : ℝ) * (8 * m * (k : ℝ) / (L : ℝ) ^ 2) := by ring
            linarith
          calc
            _ ≤ ∑ _ξ ∈ (Finset.univ : Finset (FiniteTorus 2 L)).filter
                  (fun ξ => max (torusDist L (ξ 0)) (torusDist L (ξ 1)) = r), q ^ r :=
              Finset.sum_le_sum hterm
            _ = (((Finset.univ : Finset (FiniteTorus 2 L)).filter
                  fun ξ => max (torusDist L (ξ 0)) (torusDist L (ξ 1)) = r).card : ℝ) * q ^ r := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (12 * (r : ℝ)) * q ^ r :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_shell_le L r hr1) (by positivity)
        _ ≤ 12 * ∑ r ∈ Finset.Icc 1 L, (2 * q) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          have hpow : (r : ℝ) ≤ (2 : ℝ) ^ r := by
            have : r ≤ 2 ^ r := Nat.le_of_lt (Nat.lt_two_pow_self (n := r))
            exact_mod_cast this
          calc
            12 * (r : ℝ) * q ^ r ≤ 12 * (2 : ℝ) ^ r * q ^ r := by
              have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 12)
              exact mul_le_mul_of_nonneg_right this (by positivity)
            _ = 12 * (2 * q) ^ r := by rw [mul_pow]; ring
        _ ≤ 12 * (4 * q) := by
          have hgeo (M : ℕ) : ∑ r ∈ Finset.Icc 1 M, (2 * q) ^ r ≤ 4 * q := by
            have h2q : 2 * q ≤ 1 / 2 := by linarith
            have hclosed (j : ℕ) : (1 - 2 * q) * ∑ r ∈ Finset.Icc 1 j, (2 * q) ^ r =
                2 * q - (2 * q) ^ (j + 1) := by
              induction j with
              | zero => simp
              | succ j ih =>
                rw [Finset.sum_Icc_succ_top (Nat.succ_pos j), mul_add, ih, pow_succ]
                ring
            have hc := hclosed M
            have hnn : 0 ≤ (2 * q) ^ (M + 1) := by positivity
            have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 M, (2 * q) ^ r :=
              Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_left (hgeo L) (by norm_num)
        _ = 48 * q := by ring
    · intro r1 _ r2 _ hne
      refine Finset.disjoint_left.2 fun ξ hξ1 hξ2 => ?_
      exact hne ((Finset.mem_filter.1 hξ1).2.symm.trans (Finset.mem_filter.1 hξ2).2)
  have hsq_tv : ((1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 ≤
      (4 * Real.exp (-(4 * m * (k : ℝ) / (L : ℝ) ^ 2))) ^ 2 := by
    have hq_sq : (Real.exp (-(4 * m * (k : ℝ) / (L : ℝ) ^ 2))) ^ 2 = q := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h1 := hcs.trans hexp_sum
    have h2 : ((1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 =
        (1 / 4 : ℝ) * (∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹|) ^ 2 := by ring
    rw [h2, mul_pow, hq_sq]
    nlinarith [hq_pos]
  have hnn_l : 0 ≤ (1 / 2 : ℝ) * ∑ y : FiniteTorus 2 L, |(C.P ^ k) x y - ((L : ℝ) ^ 2)⁻¹| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hnn_r : 0 ≤ 4 * Real.exp (-(4 * m * (k : ℝ) / (L : ℝ) ^ 2)) := by positivity
  nlinarith

end AbelAndMixing

end

end Rhone.Coalescent.Torus2DFourierGreen
