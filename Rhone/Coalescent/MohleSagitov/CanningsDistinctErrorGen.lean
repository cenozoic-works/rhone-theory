/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CanningsDistinctError
public import Rhone.Coalescent.MohleSagitov.CentralDistinctErrorGen

/-! # The r-group functional against the ranked offspring measure and the canonical moment -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset
open Rhone.Coalescent Rhone.MarkovChain

variable {N : ℕ} {Ω : Type*} [Fintype Ω] {r : ℕ}

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_w_injSum_eq (M : CanningsModel N Ω) (hr : r ≤ N) (k : Fin r → ℕ) :
    ∑ ω, M.w ω * (∑ c : Fin r → Fin N, if Function.Injective c then
        ∏ j, ((M.ν ω (c j)).descFactorial (k j) : ℝ) else 0) =
      (N.descFactorial r : ℝ) * M.canonicalFactorialMoment k := by
  classical
  have h1 : ∀ c : Fin r → Fin N, ∑ ω, M.w ω * (if Function.Injective c then
      ∏ j, ((M.ν ω (c j)).descFactorial (k j) : ℝ) else 0) =
      if Function.Injective c then M.canonicalFactorialMoment k else 0 := by
    intro c
    by_cases hc : Function.Injective c
    · simp only [hc, ↓reduceIte]
      exact sum_w_prod_injective M hr c hc k
    · simp [hc]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun c _ => by
    simpa only [Finset.mul_sum, mul_ite, mul_zero] using h1 c]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun c : Fin r → Fin N => Function.Injective c).card =
      N.descFactorial r := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin r) (Fin N))]
    rw [Fintype.card_embedding_eq]
    simp
  exact_mod_cast this

theorem injSum_descFactorial (ν : Fin N → ℕ) (k : Fin r → ℕ) :
    injSum (fun (j : Fin r) (i : Fin N) => ((ν i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j) =
      (∑ c : Fin r → Fin N, if Function.Injective c then
        ∏ j, ((ν (c j)).descFactorial (k j) : ℝ) else 0) / (N : ℝ) ^ (∑ j, k j) := by
  classical
  unfold injSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : Function.Injective c
  · simp only [hc, ↓reduceIte]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  · simp [hc]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem canonical_norm_gen (M : CanningsModel N Ω) (hN : 0 < N) (hr : r ≤ N) {c : ℝ}
    (hc : 0 < c) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    M.canonicalFactorialMoment k / (c * (N : ℝ) ^ ((∑ j, k j) - r)) =
      ∑ ω, (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) (i : Fin N) =>
          ((M.ν ω i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : (0 : ℝ) < (N.descFactorial r : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hr
  have hsk : r ≤ ∑ j, k j := by
    calc r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j, k j := Finset.sum_le_sum fun j _ => by have := hk j; omega
  obtain ⟨m, hm⟩ : ∃ m, ∑ j, k j = m + r := ⟨(∑ j, k j) - r, by omega⟩
  simp only [injSum_descFactorial]
  have h1 : ∀ ω, (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
      ((∑ c : Fin r → Fin N, if Function.Injective c then
        ∏ j, ((M.ν ω (c j)).descFactorial (k j) : ℝ) else 0) / (N : ℝ) ^ (∑ j, k j)) =
      ((N : ℝ) ^ r / (c * (N.descFactorial r : ℝ) * (N : ℝ) ^ (∑ j, k j))) *
        (M.w ω * (∑ c : Fin r → Fin N, if Function.Injective c then
          ∏ j, ((M.ν ω (c j)).descFactorial (k j) : ℝ) else 0)) := by
    intro ω
    field_simp
  rw [Finset.sum_congr rfl fun ω _ => h1 ω, ← Finset.mul_sum, sum_w_injSum_eq M hr k, hm]
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem distinct_integral_sub_canonical_le_gen (M : CanningsModel N Ω) (hr : 2 ≤ r)
    (hN : 2 * r ≤ N) {c : ℝ} (hc : 0 < c) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτN : 2 ≤ τ * N) :
    |∫ x, rankedSimplexDistinctCentral k x ∂rankedOffspringMeasure M (by omega) c -
        M.canonicalFactorialMoment k / (c * (N : ℝ) ^ ((∑ j, k j) - r))| ≤
      (2 ^ r * τ + 2 * errConst k / ((N : ℝ) * τ ^ 2)) *
        (M.pairCoalProb / c * (((N : ℝ) - 1) / N)) := by
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  rw [integral_distinctCentral_rankedOffspringMeasure M hN0 hc.le k hk (by omega),
    canonical_norm_gen M hN0 (by omega) hc k hk, ← Finset.sum_sub_distrib]
  set K : ℝ := 2 ^ r * τ + 2 * errConst k / ((N : ℝ) * τ ^ 2) with hK
  have hterm : ∀ ω, |(M.w ω / c) * (1 - 1 / ((N : ℝ) * ∑ i, offspringProportion M ω i ^ 2)) *
        offspringDistinct M ω k - (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) (i : Fin N) =>
          ((M.ν ω i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤
      (M.w ω / c) * (K * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ))) := by
    intro ω
    have hw : 0 ≤ M.w ω / c := div_nonneg (M.w_nonneg ω) hc.le
    have hv : offF (M.ν ω) 2 = ∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ) :=
      offF_two (M.sum_ν ω) hN0
    have h := distinct_error_le_gen (ν := M.ν ω) (M.sum_ν ω) hr hN k hk hτ0 hτ1 hτN
    rw [← hv]
    have e : (M.w ω / c) * (1 - 1 / ((N : ℝ) * ∑ i, offspringProportion M ω i ^ 2)) *
        offspringDistinct M ω k - (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) (i : Fin N) =>
          ((M.ν ω i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j) =
        (M.w ω / c) * ((1 - 1 / ((N : ℝ) * offP (M.ν ω) 2)) *
          injSum (fun (j : Fin r) (i : Fin N) => ((M.ν ω i : ℝ) / N) ^ k j) -
          ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
            injSum (fun (j : Fin r) (i : Fin N) =>
              ((M.ν ω i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)) := by
      have : ∑ i, offspringProportion M ω i ^ 2 = offP (M.ν ω) 2 := rfl
      have h2 : offspringDistinct M ω k =
          injSum (fun (j : Fin r) (i : Fin N) => ((M.ν ω i : ℝ) / N) ^ k j) := by
        unfold offspringDistinct injSum offspringProportion
        exact Finset.sum_congr rfl fun c _ => by congr
      rw [this, h2]
      ring
    rw [e, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left h hw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun ω _ => hterm ω).trans ?_
  have h2 := sum_w_mul_variance M hN2
  have e2 : ∑ ω, (M.w ω / c) * (K * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ))) =
      K * (1 / c) * ∑ ω, M.w ω * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [e2, h2]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  apply le_of_eq
  field_simp

end Rhone.Coalescent.MohleSagitov.XiExpansion
