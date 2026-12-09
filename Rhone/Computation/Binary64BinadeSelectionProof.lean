/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Mathlib.Data.Nat.Size
public import Rhone.Computation.Binary64BinadeSelection
public import Rhone.Computation.Binary64EncodeCompletenessProof

/-! # Correctness of the bit-length binade algorithm -/

@[expose] public section
namespace Rhone.Computation.Binary64BinadeSelectionProof
open Rhone.Computation.Binary64BinadeSelection

theorem bitLength_eq_size (n : Nat) : bitLength n = n.size := by
  by_cases hn : n = 0
  · simp [bitLength, hn]
  · have hlo : n.log2 + 1 ≤ n.size := by
      have h := Nat.lt_size.mpr (Nat.log2_self_le hn)
      omega
    have hhi : n.size ≤ n.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
    simp only [bitLength, ite_eq_right hn]
    exact Nat.le_antisymm hlo hhi

theorem ge_pow2_iff {n d : Nat} (hd : 0 < d) (e : Int) :
    gePow2 n d e = true ↔ (2 : Rat) ^ e ≤ (n : Rat) / (d : Rat) := by
  have hdq : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  by_cases he : 0 ≤ e
  · have heq : (e.toNat : Int) = e := Int.toNat_of_nonneg he
    have hp : (2 : Rat) ^ e = (2 : Rat) ^ e.toNat := by
      calc
        (2 : Rat) ^ e = (2 : Rat) ^ (e.toNat : Int) :=
          congrArg (fun z : Int => (2 : Rat) ^ z) heq.symm
        _ = (2 : Rat) ^ e.toNat := zpow_natCast _ _
    simp only [gePow2, he, ↓reduceIte, decide_eq_true_eq]
    rw [hp, le_div_iff₀ hdq, Nat.shiftLeft_eq]
    calc
      d * 2 ^ e.toNat ≤ n ↔
          (d : Rat) * (2 : Rat) ^ e.toNat ≤ (n : Rat) := by norm_cast
      _ ↔ (2 : Rat) ^ e.toNat * (d : Rat) ≤ (n : Rat) := by
        rw [mul_comm (d : Rat) ((2 : Rat) ^ e.toNat)]
  · have hneg : 0 ≤ -e := by omega
    have hk : (((-e).toNat : Nat) : Int) = -e := Int.toNat_of_nonneg hneg
    have heq : e = -((((-e).toNat : Nat) : Int)) := by omega
    have hp : (2 : Rat) ^ e = ((2 : Rat) ^ (-e).toNat)⁻¹ := by
      calc
        (2 : Rat) ^ e = (2 : Rat) ^ (-((((-e).toNat : Nat) : Int))) :=
          congrArg (fun z : Int => (2 : Rat) ^ z) heq
        _ = ((2 : Rat) ^ (-e).toNat)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hpow : (0 : Rat) < (2 : Rat) ^ (-e).toNat := by positivity
    simp only [gePow2, he, ↓reduceIte, decide_eq_true_eq]
    rw [hp, le_div_iff₀ hdq, Nat.shiftLeft_eq]
    calc
      d ≤ n * 2 ^ (-e).toNat ↔
          (d : Rat) ≤ (n : Rat) * (2 : Rat) ^ (-e).toNat := by norm_cast
      _ ↔ ((2 : Rat) ^ (-e).toNat)⁻¹ * (d : Rat) ≤ (n : Rat) := by
        rw [mul_comm (((2 : Rat) ^ (-e).toNat)⁻¹) (d : Rat),
          ← div_eq_mul_inv, div_le_iff₀ hpow]

theorem initial_bracket {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    (2 : Rat) ^ (initialExponent n d - 1) < (n : Rat) / (d : Rat) ∧
      (n : Rat) / (d : Rat) < (2 : Rat) ^ (initialExponent n d + 1) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hnq : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hdq : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  have hs : initialExponent n d = (n.log2 : Int) - (d.log2 : Int) := by
    simp only [initialExponent, bitLength, ite_eq_right hn0, ite_eq_right hd0]
    push_cast; omega
  have hnlo : (2 : Rat) ^ n.log2 ≤ (n : Rat) := by
    exact_mod_cast Nat.log2_self_le hn0
  have hnhi : (n : Rat) < (2 : Rat) ^ (n.log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := n))
  have hdlo : (2 : Rat) ^ d.log2 ≤ (d : Rat) := by
    exact_mod_cast Nat.log2_self_le hd0
  have hdhi : (d : Rat) < (2 : Rat) ^ (d.log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := d))
  have hlower : (2 : Rat) ^ (initialExponent n d - 1) =
      (2 : Rat) ^ n.log2 / (2 : Rat) ^ (d.log2 + 1) := by
    rw [hs]
    have he : (n.log2 : Int) - (d.log2 : Int) - 1 =
        (n.log2 : Int) - ((d.log2 + 1 : Nat) : Int) := by push_cast; omega
    rw [he, zpow_sub₀ (by norm_num)]
    simp only [zpow_natCast]
  have hupper : (2 : Rat) ^ (initialExponent n d + 1) =
      (2 : Rat) ^ (n.log2 + 1) / (2 : Rat) ^ d.log2 := by
    rw [hs]
    have he : (n.log2 : Int) - (d.log2 : Int) + 1 =
        ((n.log2 + 1 : Nat) : Int) - (d.log2 : Int) := by push_cast; omega
    rw [he, zpow_sub₀ (by norm_num)]
    simp only [zpow_natCast]
  constructor
  · rw [hlower]
    apply (div_lt_div_iff₀ (pow_pos (by norm_num) _) hdq).mpr
    calc
      (2 : Rat) ^ n.log2 * (d : Rat) <
          (2 : Rat) ^ n.log2 * (2 : Rat) ^ (d.log2 + 1) :=
        mul_lt_mul_of_pos_left hdhi (pow_pos (by norm_num) _)
      _ ≤ (n : Rat) * (2 : Rat) ^ (d.log2 + 1) :=
        mul_le_mul_of_nonneg_right hnlo (pow_nonneg (by norm_num) _)
  · rw [hupper]
    apply (div_lt_div_iff₀ hdq (pow_pos (by norm_num) _)).mpr
    calc
      (n : Rat) * (2 : Rat) ^ d.log2 ≤ (n : Rat) * (d : Rat) :=
        mul_le_mul_of_nonneg_left hdlo hnq.le
      _ < (2 : Rat) ^ (n.log2 + 1) * (d : Rat) :=
        mul_lt_mul_of_pos_right hnhi hdq

theorem selected_binade {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    (2 : Rat) ^ (exponent n d) ≤ (n : Rat) / (d : Rat) ∧
      (n : Rat) / (d : Rat) < (2 : Rat) ^ (exponent n d + 1) := by
  have hb := initial_bracket hn hd
  dsimp only [exponent]
  split_ifs with hge
  · exact ⟨(ge_pow2_iff hd _).mp hge, hb.2⟩
  · have hupper : (n : Rat) / (d : Rat) < (2 : Rat) ^ initialExponent n d := by
      apply lt_of_not_ge
      intro h
      exact hge ((ge_pow2_iff hd _).mpr h)
    exact ⟨hb.1.le, by simpa only [sub_add_cancel] using hupper⟩

theorem selected_ld_range {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (hlo : (2 : Rat) ^ (-260 : Int) < (n : Rat) / (d : Rat))
    (hhi : (n : Rat) / (d : Rat) ≤ 1) : -260 ≤ exponent n d ∧ exponent n d ≤ 0 := by
  have hb := selected_binade hn hd
  have hl : (-260 : Int) < exponent n d + 1 :=
    (zpow_lt_zpow_iff_right₀ (show (1 : Rat) < 2 by norm_num)).mp (lt_trans hlo hb.2)
  have hu : (2 : Rat) ^ (exponent n d) ≤ (2 : Rat) ^ (0 : Int) := by
    simpa only [zpow_zero] using hb.1.trans hhi
  have hu' : exponent n d ≤ 0 :=
    (zpow_le_zpow_iff_right₀ (show (1 : Rat) < 2 by norm_num)).mp hu
  exact ⟨by omega, hu'⟩

theorem emit_selected_ld {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (hlo : (2 : Rat) ^ (-260 : Int) < (n : Rat) / (d : Rat))
    (hhi : (n : Rat) / (d : Rat) ≤ 1) :
    Binary64Encode.emit ((n : Rat) / (d : Rat)) (exponent n d) =
      some (Binary64Encode.word ((n : Rat) / (d : Rat)) (exponent n d)) := by
  exact Binary64EncodeCompletenessProof.emit_ld_binade
    (selected_ld_range hn hd hlo hhi) (selected_binade hn hd)

end Rhone.Computation.Binary64BinadeSelectionProof
