/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Computation.Binary64IntegerWord
public import Rhone.Computation.Binary64IntegerMantissaProof
public import Rhone.Computation.Binary64EncodeCompletenessProof

/-! # Computed integer carry and masked IEEE word bridge -/

@[expose] public section
namespace Rhone.Computation.Binary64IntegerWordProof
open Rhone.Computation.Binary64IntegerWord
open Rhone.Computation.Binary64IntegerMantissa

theorem mantissa_bounds {n d : Nat} {e : Int} (hd : 0 < d)
    (hbin : (2 : Rat) ^ e ≤ (n : Rat) / d ∧ (n : Rat) / d < (2 : Rat) ^ (e + 1)) :
    2 ^ 52 ≤ mantissa n d e ∧ mantissa n d e ≤ 2 ^ 53 := by
  have hm := Binary64IntegerMantissaProof.mantissa_eq_nearestEven_grid n hd e
  have hlo := Binary64TieEven.binade_index_lower hbin.1
  have hhi := Binary64EncodeCompletenessProof.binade_index_upper hbin.2
  rw [← hm] at hlo hhi
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

theorem carry_normalized_bounds {m : Nat} (e : Int)
    (hm : 2 ^ 52 ≤ m ∧ m ≤ 2 ^ 53) :
    (2 ^ 52 ≤ carryMantissa m ∧ carryMantissa m < 2 ^ 53) ∧
    e ≤ carryExponent e m ∧ carryExponent e m ≤ e + 1 := by
  dsimp only [carryMantissa, carryExponent]
  split_ifs with hcarry
  · exact ⟨⟨le_refl _, by norm_num⟩, by omega, le_refl _⟩
  · exact ⟨⟨hm.1, Nat.lt_of_le_of_ne hm.2 hcarry⟩, le_refl _, by omega⟩

theorem pack_eq_normal_encode {m : Nat} (e : Int)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    pack e m = Binary64Normal.encode false (e + 1023).toNat (m - 2 ^ 52) := by
  have hf : m - 2 ^ 52 < 2 ^ 52 := by norm_num at hm ⊢; omega
  have hmask : m &&& (2 ^ 52 - 1) = m - 2 ^ 52 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    norm_num at hm ⊢
    omega
  dsimp only [pack]
  rw [hmask, ← Nat.shiftLeft_add_eq_or_of_lt hf]
  simp only [Binary64Normal.encode, Bool.false_eq_true, ↓reduceIte, zero_add,
    Nat.shiftLeft_eq]

theorem word_eq_abstract {n d : Nat} {e : Int} (hd : 0 < d)
    (hbin : (2 : Rat) ^ e ≤ (n : Rat) / d ∧ (n : Rat) / d < (2 : Rat) ^ (e + 1)) :
    word n d e = Binary64Encode.word ((n : Rat) / d) e := by
  have hm := mantissa_bounds hd hbin
  have hn := (carry_normalized_bounds e hm).1
  have hp := pack_eq_normal_encode (carryExponent e (mantissa n d e)) hn
  change pack (carryExponent e (mantissa n d e)) (carryMantissa (mantissa n d e)) = _
  rw [hp]
  unfold Binary64Encode.word
  rw [← Binary64IntegerMantissaProof.mantissa_eq_nearestEven_grid n hd e]
  by_cases hc : mantissa n d e = 2 ^ 53
  · simp [carryExponent, carryMantissa, hc]
  · have hci : (mantissa n d e : Int) ≠ (2 : Int) ^ 53 := by exact_mod_cast hc
    have hsub : ((mantissa n d e : Int) - 2 ^ 52).toNat = mantissa n d e - 2 ^ 52 := by
      norm_num at hm ⊢
      omega
    simp only [carryExponent, carryMantissa, hc, hci, ↓reduceIte, hsub]

theorem word_decode_ld_binade {n d : Nat} {e : Int} (hd : 0 < d)
    (he : -260 ≤ e ∧ e ≤ 0)
    (hbin : (2 : Rat) ^ e ≤ (n : Rat) / d ∧ (n : Rat) / d < (2 : Rat) ^ (e + 1)) :
    Binary64Normal.decode (word n d e) =
      some (RatRounding.quantize ((2 : Rat) ^ (e - 52)) ((n : Rat) / d)) := by
  rw [word_eq_abstract hd hbin]
  exact Binary64EncodeCompletenessProof.word_decode_ld_binade he hbin

theorem emit_ld_binade {n d : Nat} {e : Int} (hd : 0 < d)
    (he : -260 ≤ e ∧ e ≤ 0)
    (hbin : (2 : Rat) ^ e ≤ (n : Rat) / d ∧ (n : Rat) / d < (2 : Rat) ^ (e + 1)) :
    emit n d e = some (word n d e) := by
  have hn := (carry_normalized_bounds e (mantissa_bounds hd hbin)).2
  have hout : ¬(carryExponent e (mantissa n d e) < -1022 ∨
      1023 < carryExponent e (mantissa n d e)) := by omega
  simp only [emit, hout, ↓reduceIte]

end Rhone.Computation.Binary64IntegerWordProof
