/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDTaggedSetExpectation
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Combinatorics.Enumerative.Stirling

/-! # Arbitrary weighted factorial and power moments for finite iid counts -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Function

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z]

def iidCount (w : Z) (y : I → Z) : ℕ := (univ.filter fun i => y i = w).card

omit [Fintype Z] [DecidableEq I] in
private theorem iidCount_descFactorial_eq (w : Z) (y : I → Z) (j : ℕ) :
    ((iidCount w y).descFactorial j : ℝ) =
      ∑ e : Fin j ↪ I, ∏ i : Fin j, if y (e i) = w then (1 : ℝ) else 0 := by
  classical
  let E := {e : Fin j ↪ I // ∀ i, y (e i) = w}
  let K := {i : I // y i = w}
  let e : E ≃ (Fin j ↪ K) := {
    toFun x := ⟨fun i => ⟨x.val i, x.property i⟩,
      fun _ _ h => x.val.injective (congrArg Subtype.val h)⟩
    invFun x := ⟨x.trans (Embedding.subtype _), fun i => (x i).property⟩
    left_inv x := by apply Subtype.ext; ext i; rfl
    right_inv x := by ext i; rfl }
  have hk : Fintype.card K = iidCount w y := by
    unfold K iidCount
    exact Fintype.card_of_subtype (univ.filter fun i => y i = w) (by simp)
  have he : Fintype.card E = (iidCount w y).descFactorial j := by
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, hk]
  rw [← he]
  simp_rw [Fintype.prod_ite_zero]
  simp [E, Fintype.card_subtype]

omit [Fintype Z] [DecidableEq Z] [DecidableEq I] in
private theorem sum_embedding_prod_le_pow (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (j : ℕ) :
    (∑ e : Fin j ↪ I, ∏ i, a (e i)) ≤ (∑ i, a i) ^ j := by
  classical
  let C := (univ : Finset (Fin j ↪ I)).image (fun e : Fin j ↪ I => (e : Fin j → I))
  calc
    _ = ∑ e ∈ C, ∏ i, a (e i) := by
      unfold C
      rw [sum_image]
      intro e _ f _ h
      exact DFunLike.ext _ _ (congrFun h)
    _ ≤ ∑ e : Fin j → I, ∏ i, a (e i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => prod_nonneg fun i _ => ha _)
    _ = _ := by
      rw [← Fintype.prod_sum (fun _ : Fin j => a)]
      simp

variable [Nonempty I]

theorem iidExpect_weighted_count_descFactorial_le (q h : Z → ℝ) (a : Z)
    (hq₀ : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1)
    (b : ℝ) (hb : 0 < b) (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a)
    (p j : ℕ) (hj : j ≤ p) :
    let W (y : I → Z) := ∑ i, h (y i)
    let H := ∑ z, q z * h z
    iidExpect q (fun y => ((iidCount a y).descFactorial j : ℝ) / W y ^ p) ≤
      (q a / H) ^ j / ((Fintype.card I : ℝ) * b) ^ (p - j) := by
  classical
  dsimp
  let W (y : I → Z) := ∑ i, h (y i)
  let H := ∑ z, q z * h z
  let d := (Fintype.card I : ℝ) * b
  let Q := (q a / H) ^ j / d ^ (p - j)
  have hd : 0 < d := mul_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)) hb
  have hQ : 0 ≤ Q := by
    unfold Q
    have hH : 0 ≤ H := sum_nonneg fun z _ => mul_nonneg (hq₀ z) (hb.le.trans (hl z))
    exact div_nonneg (pow_nonneg (div_nonneg (hq₀ a) hH) _) (pow_nonneg hd.le _)
  have hH : 0 < H := hb.trans_le (by
    calc
      b = ∑ z, q z * b := by rw [← sum_mul, hq, one_mul]
      _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hl z) (hq₀ z))
  have hW (y : I → Z) : d ≤ W y := calc
    _ = ∑ _i : I, b := by simp [d, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => hl (y i)
  have hWp (y : I → Z) : 0 < W y := hd.trans_le (hW y)
  let V (y : I → Z) (i : I) : ℝ := if y i = a then 1 else 0
  have htag (e : Fin j ↪ I) :
      iidExpect q (fun y => (∏ i, V y (e i)) / W y ^ p) ≤
        Q * iidExpect q (fun y => (∏ i, h (y (e i))) / W y ^ j) := by
    let T := (univ : Finset (Fin j)).map e
    let Wtag (y : I → Z) := W (taggedSetUpdate T a y)
    have hT : T.card = j := by simp [T]
    have hrep (y : I → Z) : W y ≤ Wtag y := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ T
      · simpa [Wtag, taggedSetUpdate, hi] using hu (y i)
      · simp [taggedSetUpdate, hi]
    have hind : iidExpect q (fun y => (∏ i, V y (e i)) / W y ^ p) =
        (q a) ^ j * iidExpect q (fun y => 1 / Wtag y ^ p) := by
      have hh := iidExpect_indicator_eq_taggedSetUpdate q hq T a (fun y => 1 / W y ^ p)
      simpa only [T, prod_map, hT, mul_one_div, V, Wtag] using hh
    have hmul : iidExpect q (fun y => (∏ i, h (y (e i))) / Wtag y ^ p) =
        H ^ j * iidExpect q (fun y => 1 / Wtag y ^ p) := by
      have hh := iidExpect_mul_taggedSetUpdate q h hq T a (fun y => 1 / W y ^ p)
      simpa only [T, prod_map, hT, mul_one_div, H, Wtag] using hh
    have hcmp : iidExpect q (fun y => (∏ i, h (y (e i))) / Wtag y ^ p) ≤
        (1 / d ^ (p - j)) * iidExpect q (fun y => (∏ i, h (y (e i))) / W y ^ j) := by
      rw [← iidExpect_const_mul]
      apply iidExpect_mono q hq₀
      intro y
      rw [show (1 / d ^ (p - j)) * ((∏ i, h (y (e i))) / W y ^ j) =
        (∏ i, h (y (e i))) / (W y ^ j * d ^ (p - j)) by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring]
      apply div_le_div_of_nonneg_left (prod_nonneg fun i _ => hb.le.trans (hl _))
        (mul_pos (pow_pos (hWp y) _) (pow_pos hd _))
      have hs : Wtag y ^ p = Wtag y ^ j * Wtag y ^ (p - j) :=
        (congrArg (fun k : ℕ => Wtag y ^ k) (by omega : p = j + (p - j))).trans (pow_add _ _ _)
      rw [hs]
      apply mul_le_mul
      · exact pow_le_pow_left₀ (hWp y).le (hrep y) _
      · exact pow_le_pow_left₀ hd.le ((hW y).trans (hrep y)) _
      · positivity
      · exact pow_nonneg ((hWp y).le.trans (hrep y)) _
    have hfactor : (q a / H) ^ j * H ^ j = (q a) ^ j := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hH.ne')]
    calc
      _ = (q a / H) ^ j * iidExpect q (fun y => (∏ i, h (y (e i))) / Wtag y ^ p) := by
        rw [hind, hmul, ← mul_assoc, hfactor]
      _ ≤ _ := by
        unfold Q
        simpa only [div_eq_mul_inv, one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left hcmp (pow_nonneg (div_nonneg (hq₀ a) hH.le) j)
  have hnorm (y : I → Z) : (∑ e : Fin j ↪ I, (∏ i, h (y (e i))) / W y ^ j) ≤ 1 := by
    rw [← sum_div, div_le_one (pow_pos (hWp y) _)]
    exact sum_embedding_prod_le_pow (fun i => h (y i)) (fun i => hb.le.trans (hl _)) j
  calc
    _ = ∑ e : Fin j ↪ I, iidExpect q (fun y => (∏ i, V y (e i)) / W y ^ p) := by
      simp_rw [iidCount_descFactorial_eq, sum_div, iidExpect_sum]
      rfl
    _ ≤ ∑ e : Fin j ↪ I, Q * iidExpect q (fun y => (∏ i, h (y (e i))) / W y ^ j) :=
      sum_le_sum fun e _ => htag e
    _ ≤ Q * 1 := by
      rw [← mul_sum, ← iidExpect_sum]
      apply mul_le_mul_of_nonneg_left _ hQ
      rw [← iidExpect_const (I := I) q hq 1]
      exact iidExpect_mono q hq₀ _ _ hnorm
    _ = _ := mul_one Q

theorem iidExpect_weighted_count_pow_le (q h : Z → ℝ) (a : Z)
    (hq₀ : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1)
    (b : ℝ) (hb : 0 < b) (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a) (p : ℕ) :
    let W (y : I → Z) := ∑ i, h (y i)
    let H := ∑ z, q z * h z
    iidExpect q (fun y => ((iidCount a y : ℝ) / W y) ^ p) ≤
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) *
        ((q a / H) ^ j / ((Fintype.card I : ℝ) * b) ^ (p - j)) := by
  classical
  dsimp
  let W (y : I → Z) := ∑ i, h (y i)
  have he (y : I → Z) : ((iidCount a y : ℝ) / W y) ^ p =
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) *
        (((iidCount a y).descFactorial j : ℝ) / W y ^ p) := by
    rw [div_pow]
    have h := congrArg (fun k : ℕ => (k : ℝ))
      (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (iidCount a y) p)
    push_cast at h
    rw [h, sum_div]
    exact sum_congr rfl fun _ _ => mul_div_assoc _ _ _
  change iidExpect q (fun y => ((iidCount a y : ℝ) / W y) ^ p) ≤ _
  simp_rw [he, iidExpect_sum, iidExpect_const_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (iidExpect_weighted_count_descFactorial_le q h a hq₀ hq b hb hl hu p j
      (Nat.lt_succ_iff.mp (mem_range.mp hj))) (Nat.cast_nonneg _)

end Rhone.MarkovChain
