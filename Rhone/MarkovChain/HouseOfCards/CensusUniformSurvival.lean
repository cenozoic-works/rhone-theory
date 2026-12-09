/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryLoss

/-! # A census-uniform one-generation survival floor -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁

theorem inv_le_censusFrequency_optimum_of_live (hN : 0 < N) (x : LiveCensus N A) :
    (N : ℝ)⁻¹ ≤ censusFrequency x.val none := by
  have hx := mem_compl.1 x.property
  rw [mem_optimumFree_iff, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  have hv : (1 : ℝ) ≤ ∑ i : Fin N, if x.val i = none then 1 else 0 := by
    have h := single_le_sum (f := fun i : Fin N => if x.val i = none then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa [not_not.mp hj] using h
  simpa only [censusFrequency, one_div] using
    div_le_div_of_nonneg_right hv (by exact_mod_cast hN.le : (0 : ℝ) ≤ N)

include hN hu₁ in
theorem censusChild_optimum_ge_of_live (hS : 0 < S) (x : LiveCensus N A) :
    (1 - u) / (N : ℝ) ≤ mutationSelection ν a S u (censusFrequency x.val) none := by
  let p := censusFrequency x.val
  let m := ∑ j, p j * fitness a S j
  have hm := meanFitness_pos (fitness a S) p (fitness_pos a S)
    (censusFrequency_nonneg x.val) (censusFrequency_sum hN x.val)
  have hml : m ≤ 1 := calc
    _ ≤ ∑ j, p j := sum_le_sum fun j _ =>
      mul_le_of_le_one_right (censusFrequency_nonneg x.val j) (fitness_le_one a S hS j)
    _ = 1 := censusFrequency_sum hN x.val
  rw [mutationSelection_apply_eq ν a S u p hm.ne']
  change (1 - u) / (N : ℝ) ≤ (1-u) * (p none * 1 / m) + u * 0
  rw [mul_one, mul_zero, add_zero, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu₁)
  apply (inv_le_censusFrequency_optimum_of_live hN x).trans
  simpa only [div_one] using div_le_div_of_nonneg_left (censusFrequency_nonneg x.val none) hm hml

theorem censusKilledMatrix_row_sum_ge (hS : 0 < S) (x : LiveCensus N A) :
    1 - Real.exp (-(1-u)) ≤ ∑ y, (K) x y := by
  let q := mutationSelection ν a S u (censusFrequency x.val) none
  have hq : (1-u) / (N : ℝ) ≤ q :=
    censusChild_optimum_ge_of_live ν a S u hN hu₁ hS x
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqn : 1 - u ≤ q * (N : ℝ) := (div_le_iff₀ hN').mp hq
  have hq₁ : q ≤ 1 := (censusChild_optimum_le ν a S u hN hu₁ x.val).trans
    (sub_le_self 1 hu₀)
  have he : (1-q)^N ≤ Real.exp (-(1-u)) := calc
    _ ≤ (Real.exp (-q))^N := pow_le_pow_left₀ (sub_nonneg.mpr hq₁)
      (Real.one_sub_le_exp_neg q) _
    _ = Real.exp (-q * (N : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [censusKilledMatrix_row_sum]
  have h := (censusChain ν a S u hN hν₀ hν hu₀ hu₁).survival_add_sum
    (optimumFree N A) 1 x.val
  rw [FinChain.stepN_one, census_optimumFree_row ν a S u hN hν₀ hν hu₀ hu₁] at h
  change _ + (1 - q)^N = _ at h
  linarith

theorem census_quasiStationary_rate_ge_uniform (hS : 0 < S)
    {r : ℝ} {p : LiveCensus N A → ℝ} (hp : IsPositiveMatrixEigenlaw (K) r p) :
    1 - Real.exp (-(1-u)) ≤ r := by
  have h := census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hp 1
  rw [pow_one] at h
  calc
    _ = ∑ x, p x * (1 - Real.exp (-(1-u))) := by rw [← sum_mul, hp.2.2.1, one_mul]
    _ ≤ ∑ x, p x * ∑ y, (K) x y :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (censusKilledMatrix_row_sum_ge ν a S u hN hν₀ hν hu₀ hu₁ hS x) (hp.2.1 x).le
    _ = _ := by simpa only [censusKilledMatrix_row_sum] using h

end Rhone.MarkovChain.HouseOfCards
