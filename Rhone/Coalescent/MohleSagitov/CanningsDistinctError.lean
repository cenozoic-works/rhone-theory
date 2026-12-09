/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.PairMoment

/-! # The pair functional against the ranked offspring measure and the canonical moment -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset
open Rhone.Coalescent Rhone.MarkovChain

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

theorem offF_mul_sub_offDiag (ν : Fin N → ℕ) (a b : ℕ) :
    offF ν a * offF ν b - offDiag ν a b =
      ((∑ i, ((ν i).descFactorial a : ℝ)) * (∑ j, ((ν j).descFactorial b : ℝ)) -
        ∑ i, ((ν i).descFactorial a : ℝ) * ((ν i).descFactorial b : ℝ)) /
        (N : ℝ) ^ (a + b) := by
  unfold offF offDiag
  simp only [← Finset.sum_div]
  rw [pow_add]
  field_simp
  rw [← Finset.sum_div, sub_div]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem canonical_pair_norm (M : CanningsModel N Ω) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    (a b : ℕ) (hab : 2 ≤ a + b) :
    M.canonicalFactorialMoment ![a, b] / (c * (N : ℝ) ^ (a + b - 2)) =
      ∑ ω, (M.w ω / c) * ((N : ℝ) / ((N : ℝ) - 1)) *
        (offF (M.ν ω) a * offF (M.ν ω) b - offDiag (M.ν ω) a b) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hNp : (N : ℝ) ≠ 0 := by linarith
  have h := sum_w_pair_eq M hN a b
  simp only [offF_mul_sub_offDiag]
  have e : ∀ ω, (M.w ω / c) * ((N : ℝ) / ((N : ℝ) - 1)) *
      (((∑ i, ((M.ν ω i).descFactorial a : ℝ)) * (∑ j, ((M.ν ω j).descFactorial b : ℝ)) -
        ∑ i, ((M.ν ω i).descFactorial a : ℝ) * ((M.ν ω i).descFactorial b : ℝ)) /
        (N : ℝ) ^ (a + b)) =
      (1 / (c * ((N : ℝ) - 1) * (N : ℝ) ^ (a + b - 1))) * (M.w ω *
        ((∑ i, ((M.ν ω i).descFactorial a : ℝ)) * (∑ j, ((M.ν ω j).descFactorial b : ℝ)) -
        ∑ i, ((M.ν ω i).descFactorial a : ℝ) * ((M.ν ω i).descFactorial b : ℝ))) := by
    intro ω
    obtain ⟨m, hm⟩ : ∃ m, a + b = m + 2 := ⟨a + b - 2, by omega⟩
    rw [hm]
    simp only [show m + 2 - 1 = m + 1 by omega]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.mul_sum, h]
  obtain ⟨m, hm⟩ : ∃ m, a + b = m + 2 := ⟨a + b - 2, by omega⟩
  rw [hm]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  field_simp
  ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem distinct_integral_sub_canonical_le (M : CanningsModel N Ω) (hN : 2 ≤ N) {c : ℝ}
    (hc : 0 < c) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hτN : 2 ≤ τ * N) :
    |∫ x, rankedSimplexDistinctCentral ![a, b] x ∂rankedOffspringMeasure M (by omega) c -
        M.canonicalFactorialMoment ![a, b] / (c * (N : ℝ) ^ (a + b - 2))| ≤
      (2 * τ + ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2)) *
        (M.pairCoalProb / c * (((N : ℝ) - 1) / N)) := by
  have hN0 : 0 < N := by omega
  rw [integral_distinctCentral_rankedOffspringMeasure M hN0 hc.le ![a, b]
    (fun j => by fin_cases j <;> simp [ha, hb]) (by norm_num),
    canonical_pair_norm M hN hc a b (by omega), ← Finset.sum_sub_distrib]
  set K : ℝ := 2 * τ + ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) with hK
  have hterm : ∀ ω, |(M.w ω / c) * (1 - 1 / ((N : ℝ) * ∑ i, offspringProportion M ω i ^ 2)) *
        offspringDistinct M ω ![a, b] - (M.w ω / c) * ((N : ℝ) / ((N : ℝ) - 1)) *
        (offF (M.ν ω) a * offF (M.ν ω) b - offDiag (M.ν ω) a b)| ≤
      (M.w ω / c) * (K * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ))) := by
    intro ω
    have hw : 0 ≤ M.w ω / c := div_nonneg (M.w_nonneg ω) hc.le
    have hv : offF (M.ν ω) 2 = ∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ) :=
      offF_two (M.sum_ν ω) hN0
    have h := distinct_error_le (ν := M.ν ω) (M.sum_ν ω) hN ha hb hτ0 hτ1 hτN
    rw [← hv]
    have e : (M.w ω / c) * (1 - 1 / ((N : ℝ) * ∑ i, offspringProportion M ω i ^ 2)) *
        offspringDistinct M ω ![a, b] - (M.w ω / c) * ((N : ℝ) / ((N : ℝ) - 1)) *
        (offF (M.ν ω) a * offF (M.ν ω) b - offDiag (M.ν ω) a b) =
        (M.w ω / c) * ((1 - 1 / ((N : ℝ) * offP (M.ν ω) 2)) *
          (offP (M.ν ω) a * offP (M.ν ω) b - offP (M.ν ω) (a + b)) -
          ((N : ℝ) / ((N : ℝ) - 1)) *
            (offF (M.ν ω) a * offF (M.ν ω) b - offDiag (M.ν ω) a b)) := by
      rw [offspringDistinct_two]
      have : ∑ i, offspringProportion M ω i ^ 2 = offP (M.ν ω) 2 := rfl
      rw [this]
      ring
    rw [e, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left h hw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun ω _ => hterm ω).trans ?_
  have h2 := sum_w_mul_variance M hN
  have e2 : ∑ ω, (M.w ω / c) * (K * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ))) =
      K * (1 / c) * ∑ ω, M.w ω * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [e2, h2]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  apply le_of_eq
  field_simp

end Rhone.Coalescent.MohleSagitov.XiExpansion
