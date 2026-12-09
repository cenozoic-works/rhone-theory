/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Computation.Binary64TieEven

/-! # Word construction on the observed-LD binade range -/

@[expose] public section
namespace Rhone.Computation.Binary64EncodeCompletenessProof

theorem binade_index_upper {x : Rat} {e : Int} (hhi : x < (2 : Rat) ^ (e + 1)) :
    RatRounding.nearestEven (x / (2 : Rat) ^ (e - 52)) ≤ (2 : Int) ^ 53 := by
  have hs : (0 : Rat) < 2 ^ (e - 52) := zpow_pos (by norm_num) _
  have hp : ((2 : Int) ^ 53 : Rat) * (2 : Rat) ^ (e - 52) =
      (2 : Rat) ^ (e + 1) := by
    calc
      _ = (2 : Rat) ^ (e - 52) * (2 : Rat) ^ 53 := by norm_num; ring
      _ = (2 : Rat) ^ (e - 52 + (53 : Int)) := Binary64Nearest.binade_power e 53
      _ = (2 : Rat) ^ (e + 1) := by congr 1; omega
  have hindex : x / (2 : Rat) ^ (e - 52) < ((2 : Int) ^ 53 : Rat) :=
    (div_lt_iff₀ hs).mpr (by rw [hp]; exact hhi)
  have hf : Int.floor (x / (2 : Rat) ^ (e - 52)) < (2 : Int) ^ 53 :=
    Int.floor_lt.mpr hindex
  have hn : RatRounding.nearestEven (x / (2 : Rat) ^ (e - 52)) ≤
      Int.floor (x / (2 : Rat) ^ (e - 52)) + 1 := by
    dsimp only [RatRounding.nearestEven]
    split_ifs <;> omega
  omega

theorem normalized_word_decode {e m : Int} (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : (2 : Int) ^ 52 ≤ m ∧ m < (2 : Int) ^ 53) :
    Binary64Normal.decode (Binary64Normal.encode false (e + 1023).toNat
      (m - 2 ^ 52).toNat) = some ((m : Rat) * (2 : Rat) ^ (e - 52)) := by
  have hm0 : 0 ≤ m := le_trans (by norm_num) hm.1
  have hb : 1 ≤ (e + 1023).toNat ∧ (e + 1023).toNat ≤ 2046 := by omega
  have hf : (m - 2 ^ 52).toNat < 2 ^ 52 := by
    norm_num at hm ⊢
    omega
  have hn : (2 ^ 52 + (m - 2 ^ 52).toNat : Nat) = m.toNat := by
    norm_num at hm ⊢
    omega
  have hc : ((m.toNat : Nat) : Rat) = (m : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg hm0
  have hexp : (((e + 1023).toNat : Nat) : Int) - 1075 = e - 52 := by omega
  have hd := Binary64Normal.decode_encode false hb hf
  simpa only [Bool.false_eq_true, ↓reduceIte, hn, hc, hexp] using hd

theorem word_decode_ld_binade {x : Rat} {e : Int} (he : -260 ≤ e ∧ e ≤ 0)
    (hbin : (2 : Rat) ^ e ≤ x ∧ x < (2 : Rat) ^ (e + 1)) :
    Binary64Normal.decode (Binary64Encode.word x e) =
      some (RatRounding.quantize ((2 : Rat) ^ (e - 52)) x) := by
  let m := RatRounding.nearestEven (x / (2 : Rat) ^ (e - 52))
  have hmlo : (2 : Int) ^ 52 ≤ m := Binary64TieEven.binade_index_lower hbin.1
  have hmhi : m ≤ (2 : Int) ^ 53 := binade_index_upper hbin.2
  by_cases hcarry : m = (2 : Int) ^ 53
  · have hw : Binary64Encode.word x e =
        Binary64Normal.encode false (e + 1 + 1023).toNat 0 := by
      change Binary64Normal.encode false
        ((if m = (2 : Int) ^ 53 then e + 1 else e) + 1023).toNat
        ((if m = (2 : Int) ^ 53 then (2 : Int) ^ 52 else m) - 2 ^ 52).toNat = _
      simp [hcarry]
    have hd := normalized_word_decode (e := e + 1) (m := (2 : Int) ^ 52)
      (by omega) (by constructor <;> norm_num)
    have hd' : Binary64Normal.decode
        (Binary64Normal.encode false (e + 1 + 1023).toNat 0) =
        some (((2 : Int) ^ 52 : Rat) * (2 : Rat) ^ ((e + 1) - 52)) := by
      norm_num at hd ⊢; exact hd
    have hp : (2 : Rat) ^ ((e + 1) - 52) = (2 : Rat) ^ (e - 52) * 2 := by
      calc
        _ = (2 : Rat) ^ ((e - 52) + 1) := by congr 1; omega
        _ = (2 : Rat) ^ (e - 52) * 2 := by
          rw [zpow_add₀ (by norm_num)]
          norm_num
    have hv : ((2 : Int) ^ 52 : Rat) * (2 : Rat) ^ ((e + 1) - 52) =
        RatRounding.quantize ((2 : Rat) ^ (e - 52)) x := by
      change _ = (2 : Rat) ^ (e - 52) * (m : Rat)
      rw [hcarry, hp]
      norm_num; ring
    rw [hw, hd', hv]
  · have hw : Binary64Encode.word x e =
        Binary64Normal.encode false (e + 1023).toNat (m - 2 ^ 52).toNat := by
      change Binary64Normal.encode false
        ((if m = (2 : Int) ^ 53 then e + 1 else e) + 1023).toNat
        ((if m = (2 : Int) ^ 53 then (2 : Int) ^ 52 else m) - 2 ^ 52).toNat = _
      simp only [hcarry, ↓reduceIte]
    have hd := normalized_word_decode (e := e) (m := m) (by omega) ⟨hmlo, by omega⟩
    rw [hw, hd]
    congr 1
    change (m : Rat) * (2 : Rat) ^ (e - 52) = (2 : Rat) ^ (e - 52) * (m : Rat)
    ring

theorem word_accepts_ld_binade {x : Rat} {e : Int} (he : -260 ≤ e ∧ e ≤ 0)
    (hbin : (2 : Rat) ^ e ≤ x ∧ x < (2 : Rat) ^ (e + 1)) :
    Binary64Normal.acceptedPositive x (Binary64Encode.word x e) e = true := by
  simp only [Binary64Normal.acceptedPositive, decide_eq_true_eq]
  exact ⟨hbin.1, hbin.2, word_decode_ld_binade he hbin⟩

theorem emit_ld_binade {x : Rat} {e : Int} (he : -260 ≤ e ∧ e ≤ 0)
    (hbin : (2 : Rat) ^ e ≤ x ∧ x < (2 : Rat) ^ (e + 1)) :
    Binary64Encode.emit x e = some (Binary64Encode.word x e) := by
  have hout : ¬(e < -1023 ∨ 1023 < e) := by omega
  simp only [Binary64Encode.emit, hout, ↓reduceIte, word_accepts_ld_binade he hbin]

end Rhone.Computation.Binary64EncodeCompletenessProof
