/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic

/-! # Pair-weighted factorial approximation for central Cannings moments -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov
open Finset

def normalizedFactorialTail (N a m : ℕ) : ℝ :=
  ((a - 2).descFactorial m : ℝ) / (N : ℝ) ^ m

theorem normalizedFactorialTail_bounds {N a : ℕ} (ha : a ≤ N) (hN : 0 < N)
    (m : ℕ) : 0 ≤ normalizedFactorialTail N a m ∧ normalizedFactorialTail N a m ≤ 1 := by
  have hle : (a - 2).descFactorial m ≤ N ^ m :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) m)
  constructor
  · unfold normalizedFactorialTail
    positivity
  · unfold normalizedFactorialTail
    apply (div_le_one (pow_pos (Nat.cast_pos.mpr hN) _)).mpr
    exact_mod_cast hle

theorem normalizedFactorialTail_succ (N a m : ℕ) :
    normalizedFactorialTail N a (m + 1) =
      ((a - 2 - m : ℕ) : ℝ) / N * normalizedFactorialTail N a m := by
  simp only [normalizedFactorialTail, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  ring

theorem normalizedFactorialTail_power_error {N a : ℕ} (ha : a ≤ N) (hN : 0 < N)
    (m : ℕ) :
    0 ≤ ((a : ℝ) / N) ^ m - normalizedFactorialTail N a m ∧
    ((a : ℝ) / N) ^ m - normalizedFactorialTail N a m ≤
      ((m : ℝ) * (m + 1)) / N := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx0 : 0 ≤ (a : ℝ) / N := by positivity
  have hx1 : (a : ℝ) / N ≤ 1 := (div_le_one hNp).mpr (Nat.cast_le.mpr ha)
  induction m with
  | zero => simp [normalizedFactorialTail]
  | succ m ih =>
    have ht := normalizedFactorialTail_bounds ha hN m
    have hy0 : (0 : ℝ) ≤ ((a - 2 - m : ℕ) : ℝ) / N := by positivity
    have hyx : ((a - 2 - m : ℕ) : ℝ) / N ≤ (a : ℝ) / N := by
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hNp.le
    have hd : (a : ℝ) - ((a - 2 - m : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
      have h : a ≤ (a - 2 - m) + (m + 2) := by omega
      have h' : (a : ℝ) ≤ ((a - 2 - m : ℕ) : ℝ) + ((m : ℝ) + 2) := by
        exact_mod_cast h
      linarith
    have hdiff : (a : ℝ) / N - ((a - 2 - m : ℕ) : ℝ) / N ≤ ((m : ℝ) + 2) / N := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hd hNp.le
    rw [pow_succ, normalizedFactorialTail_succ]
    have hnonneg : 0 ≤ ((a : ℝ) / N) ^ m - normalizedFactorialTail N a m := ih.1
    have hb := mul_le_mul_of_nonneg_right hx1 hnonneg
    have hc := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hyx)
    constructor
    · nlinarith [mul_nonneg hx0 hnonneg,
        mul_nonneg (sub_nonneg.mpr hyx) ht.1]
    · have hfinal : (m : ℝ) * (m + 1) / N + ((m : ℝ) + 2) / N ≤
          ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) / N := by
        apply div_le_div_of_nonneg_right _ hNp.le |>.trans' (le_of_eq (add_div _ _ _).symm)
        nlinarith
      push_cast
      nlinarith [ih.2, hfinal]

def normalizedPairWeight (N a : ℕ) : ℝ := (a.descFactorial 2 : ℝ) / (N : ℝ) ^ 2

theorem normalizedFactorial_pair_tail (N a m : ℕ) :
    (a.descFactorial (m + 2) : ℝ) / (N : ℝ) ^ (m + 2) =
      normalizedPairWeight N a * normalizedFactorialTail N a m := by
  have hn := Nat.descFactorial_mul_descFactorial (n := a) (m := m + 2) (k := 2)
    (by omega)
  simp only [Nat.add_sub_cancel] at hn
  have hr : (a.descFactorial (m + 2) : ℝ) =
      ((a - 2).descFactorial m : ℝ) * (a.descFactorial 2 : ℝ) := by
    exact_mod_cast hn.symm
  rw [hr, pow_add]
  simp only [normalizedPairWeight, normalizedFactorialTail]
  ring

theorem pair_weighted_factorial_power_error {N a : ℕ} (ha : a ≤ N) (hN : 0 < N)
    (m : ℕ) :
    0 ≤ normalizedPairWeight N a * ((a : ℝ) / N) ^ m -
      (a.descFactorial (m + 2) : ℝ) / (N : ℝ) ^ (m + 2) ∧
    normalizedPairWeight N a * ((a : ℝ) / N) ^ m -
        (a.descFactorial (m + 2) : ℝ) / (N : ℝ) ^ (m + 2) ≤
      ((m : ℝ) * (m + 1)) / N * normalizedPairWeight N a := by
  rw [normalizedFactorial_pair_tail]
  have hw : 0 ≤ normalizedPairWeight N a := by unfold normalizedPairWeight; positivity
  have he := normalizedFactorialTail_power_error ha hN m
  constructor
  · nlinarith [mul_nonneg hw he.1]
  · nlinarith [mul_le_mul_of_nonneg_left he.2 hw]

theorem prod_unitInterval_sub_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hgf : ∀ i ∈ s, g i ≤ f i)
    (hf : ∀ i ∈ s, f i ≤ 1) :
    0 ≤ (∏ i ∈ s, f i) - ∏ i ∈ s, g i ∧
      (∏ i ∈ s, f i) - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (f i - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hga := hg a (mem_insert_self _ _)
    have hgfa := hgf a (mem_insert_self _ _)
    have hfa := hf a (mem_insert_self _ _)
    have ih := ih (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => hgf i (mem_insert_of_mem hi))
      (fun i hi => hf i (mem_insert_of_mem hi))
    have hpg0 : 0 ≤ ∏ i ∈ s, g i := prod_nonneg (fun i hi => hg i (mem_insert_of_mem hi))
    have hpg1 : (∏ i ∈ s, g i) ≤ 1 := prod_le_one₀
      (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => (hgf i (mem_insert_of_mem hi)).trans (hf i (mem_insert_of_mem hi)))
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have hfa0 : 0 ≤ f a := hga.trans hgfa
    have hleft := mul_le_mul_of_nonneg_right hfa ih.1
    have hright := mul_le_mul_of_nonneg_left hpg1 (sub_nonneg.mpr hgfa)
    constructor
    · nlinarith [mul_nonneg hfa0 ih.1, mul_nonneg (sub_nonneg.mpr hgfa) hpg0]
    · nlinarith [ih.2]

theorem pair_weighted_joint_factorial_power_error {r N : ℕ}
    (a m : Fin r → ℕ) (ha : ∀ i, a i ≤ N) (hN : 0 < N) :
    let W := ∏ i, normalizedPairWeight N (a i)
    let P := ∏ i, ((a i : ℝ) / N) ^ m i
    let F := ∏ i, ((a i).descFactorial (m i + 2) : ℝ) / (N : ℝ) ^ (m i + 2)
    0 ≤ W * P - F ∧ W * P - F ≤
      (∑ i, (m i : ℝ) * (m i + 1)) / N * W := by
  dsimp only
  let f : Fin r → ℝ := fun i => ((a i : ℝ) / N) ^ m i
  let g : Fin r → ℝ := fun i => normalizedFactorialTail N (a i) (m i)
  let W := ∏ i, normalizedPairWeight N (a i)
  have hw : 0 ≤ W := prod_nonneg (fun i _ => by
    unfold normalizedPairWeight
    positivity)
  have hfactor : (∏ i, ((a i).descFactorial (m i + 2) : ℝ) /
      (N : ℝ) ^ (m i + 2)) = W * ∏ i, g i := by
    simp only [normalizedFactorial_pair_tail, prod_mul_distrib]
    rfl
  have he := prod_unitInterval_sub_le_sum univ f g
    (fun i _ => (normalizedFactorialTail_bounds (ha i) hN (m i)).1)
    (fun i _ => sub_nonneg.mp (normalizedFactorialTail_power_error (ha i) hN (m i)).1)
    (fun i _ => pow_le_one₀ (by positivity)
      ((div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr (ha i))))
  have hs : (∑ i, (f i - g i)) ≤ (∑ i, (m i : ℝ) * (m i + 1)) / N := by
    rw [Finset.sum_div]
    exact sum_le_sum (fun i _ =>
      (normalizedFactorialTail_power_error (ha i) hN (m i)).2)
  rw [hfactor]
  change 0 ≤ W * (∏ i, f i) - W * (∏ i, g i) ∧
    W * (∏ i, f i) - W * (∏ i, g i) ≤ _
  constructor
  · nlinarith [mul_nonneg hw he.1]
  · nlinarith [mul_le_mul_of_nonneg_left (he.2.trans hs) hw]

theorem central_normalization_identity {r N : ℕ} (hN : 0 < N)
    (E : Fin r → ℝ) (m : Fin r → ℕ) (c : ℝ) :
    (N : ℝ) ^ r / c * (∏ i, E i / (N : ℝ) ^ (m i + 2)) =
      (∏ i, E i) / (c * (N : ℝ) ^ ((∑ i, m i) + r)) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp : (∑ i, (m i + 2)) = (∑ i, m i) + r + r := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [prod_div_distrib, prod_pow_eq_pow_sum, hexp, pow_add _ _ r]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

theorem pair_weight_normalization_identity {r N : ℕ} (hN : 0 < N)
    (a : Fin r → ℕ) (c : ℝ) :
    (N : ℝ) ^ r / c * (∏ i, normalizedPairWeight N (a i)) =
      (∏ i, ((a i).descFactorial 2 : ℝ)) / (c * (N : ℝ) ^ r) := by
  simpa only [normalizedPairWeight, zero_add, sum_const_zero, pow_two,
    Nat.zero_add] using central_normalization_identity hN
      (fun i => ((a i).descFactorial 2 : ℝ)) (fun _ => 0) c

theorem finite_expectation_factorial_power_error {Ω : Type*} [Fintype Ω] {r N : ℕ}
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (a : Ω → Fin r → ℕ)
    (ha : ∀ ω i, a ω i ≤ N) (m : Fin r → ℕ) (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    let W := fun ω => w ω * (∏ i, ((a ω i).descFactorial 2 : ℝ)) / (c * (N : ℝ) ^ r)
    let P := ∑ ω, W ω * ∏ i, ((a ω i : ℝ) / N) ^ m i
    let E := (∑ ω, w ω * ∏ i, ((a ω i).descFactorial (m i + 2) : ℝ)) /
      (c * (N : ℝ) ^ ((∑ i, m i) + r))
    0 ≤ P - E ∧ P - E ≤ (∑ i, (m i : ℝ) * (m i + 1)) / N * ∑ ω, W ω := by
  classical
  dsimp only
  let K : ℝ := (∑ i, (m i : ℝ) * (m i + 1)) / N
  let W := fun ω => w ω * (∏ i, ((a ω i).descFactorial 2 : ℝ)) / (c * (N : ℝ) ^ r)
  let P := fun ω => W ω * ∏ i, ((a ω i : ℝ) / N) ^ m i
  let E := fun ω => w ω * (∏ i, ((a ω i).descFactorial (m i + 2) : ℝ)) /
    (c * (N : ℝ) ^ ((∑ i, m i) + r))
  have hpoint (ω : Ω) : 0 ≤ P ω - E ω ∧ P ω - E ω ≤ K * W ω := by
    have he := pair_weighted_joint_factorial_power_error (a ω) m (ha ω) hN
    dsimp only at he
    let D : ℝ := w ω * ((N : ℝ) ^ r / c)
    have hD : 0 ≤ D := mul_nonneg (hw ω)
      (div_nonneg (pow_nonneg (Nat.cast_nonneg N) _) hc)
    have hW : D * (∏ i, normalizedPairWeight N (a ω i)) = W ω := by
      dsimp [D, W]
      rw [mul_assoc, pair_weight_normalization_identity hN, ← mul_div_assoc]
      rfl
    have hE : D * (∏ i, ((a ω i).descFactorial (m i + 2) : ℝ) /
        (N : ℝ) ^ (m i + 2)) = E ω := by
      dsimp [D, E]
      rw [mul_assoc, central_normalization_identity hN, ← mul_div_assoc]
    have hp : P ω - E ω = D *
        ((∏ i, normalizedPairWeight N (a ω i)) *
          (∏ i, ((a ω i : ℝ) / N) ^ m i) -
          ∏ i, ((a ω i).descFactorial (m i + 2) : ℝ) / (N : ℝ) ^ (m i + 2)) := by
      rw [mul_sub, ← mul_assoc, hW, hE]
    rw [hp]
    constructor
    · exact mul_nonneg hD he.1
    · calc
        _ ≤ D * (K * ∏ i, normalizedPairWeight N (a ω i)) :=
          mul_le_mul_of_nonneg_left he.2 hD
        _ = K * W ω := by rw [mul_left_comm, hW]
  have heq : (∑ ω, P ω) - (∑ ω, w ω *
      ∏ i, ((a ω i).descFactorial (m i + 2) : ℝ)) /
      (c * (N : ℝ) ^ ((∑ i, m i) + r)) = ∑ ω, (P ω - E ω) := by
    rw [sum_sub_distrib, ← sum_div]
  change 0 ≤ (∑ ω, P ω) - _ ∧ (∑ ω, P ω) - _ ≤ K * ∑ ω, W ω
  rw [heq]
  constructor
  · exact sum_nonneg (fun ω _ => (hpoint ω).1)
  · rw [mul_sum]
    exact sum_le_sum (fun ω _ => (hpoint ω).2)

end Rhone.Coalescent.MohleSagitov
