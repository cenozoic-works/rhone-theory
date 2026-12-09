/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusConcentration

/-! # An exponential persistence lower bound for a positive optimum atom -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix

private theorem sum_stepN_ge_pow_of_inside {X : Type*} [Fintype X] [DecidableEq X]
    (C : FinChain X) (B : Finset X) (s : ℝ) (hs : 0 ≤ s)
    (hstep : ∀ x ∈ B, s ≤ ∑ y ∈ B, C.P x y) (t : ℕ) (x : X) (hx : x ∈ B) :
    s ^ t ≤ ∑ y ∈ B, C.stepN t x y := by
  induction t generalizing x with
  | zero => simp [FinChain.stepN_zero, Matrix.one_apply, hx]
  | succ t ih =>
    have h : ∑ y ∈ B, C.stepN (t + 1) x y =
        ∑ z, C.P x z * ∑ y ∈ B, C.stepN t z y := by
      simp only [FinChain.stepN_succ, Matrix.mul_apply, mul_sum]
      exact sum_comm
    rw [h, pow_succ']
    calc
      s * s ^ t ≤ (∑ z ∈ B, C.P x z) * s ^ t :=
        mul_le_mul_of_nonneg_right (hstep x hx) (pow_nonneg hs _)
      _ = ∑ z ∈ B, C.P x z * s ^ t := Finset.sum_mul ..
      _ ≤ ∑ z ∈ B, C.P x z * ∑ y ∈ B, C.stepN t z y :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (ih z hz) (C.nonneg _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
        mul_nonneg (C.nonneg _ _) (sum_nonneg fun y _ => C.stepN_nonneg _ z y)

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u δ : ℝ)

local notation "R" => effectRatioUpper ν a S u δ

def censusTrap : Finset (CensusRoster N A) :=
  univ.filter (fun x => ∀ i : A, censusFrequency x (some i) ≤ R i * censusFrequency x none)

omit [DecidableEq A] in
def censusTrapFrequencyFloor : ℝ :=
  1 / (1 + ∑ i, R i)

omit [DecidableEq A] in
def censusTrapExitBound (N : ℕ) : ℝ :=
  ∑ i : A, Real.exp (-2 * (N : ℝ) * (δ * u * ν i *
    censusTrapFrequencyFloor ν a S u δ / (1 + R i)) ^ 2)

variable (hN : 0 < N) (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1)
  (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hS : 0 < S) (ha : ∀ i, a i ≠ 0)
  (hδ : 0 ≤ δ) (hα : 0 < optimumMass ν a S u)

local notation "B" => censusTrap (N := N) ν a S u δ
local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" x => mutationSelection ν a S u (censusFrequency x)
local notation "pmin" => censusTrapFrequencyFloor ν a S u δ

include hN in
private theorem censusTrap_frequency_ge (hR : ∀ i, 0 ≤ R i)
    (x : CensusRoster N A) (hx : x ∈ B) : pmin ≤ censusFrequency x none := by
  have hr : ∀ i : A, censusFrequency x (some i) ≤ R i * censusFrequency x none :=
    (mem_filter.1 hx).2
  have hp := censusFrequency_sum hN x
  rw [Fintype.sum_option] at hp
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hr i
  rw [← sum_mul] at hsum
  have hden : 0 < 1 + ∑ i, R i := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hR i)
  unfold censusTrapFrequencyFloor
  apply (div_le_iff₀ hden).2
  nlinarith

include hS ha hδ hα in
theorem census_optimum_survival_ge_of_mem_censusTrap (t : ℕ) (x : CensusRoster N A)
    (hx : x ∈ B) :
    (max 0 (1 - censusTrapExitBound ν a S u δ N)) ^ t ≤ (C).survival (optimumFree N A) t x := by
  classical
  have hR (i : A) : 0 ≤ R i :=
    mul_nonneg (div_nonneg (by linarith) hα.le)
      (equilibrium_nonneg ν a S u hν₀ hS ha hu₀ hα.le (some i))
  let η (i : A) := δ * u * ν i * pmin
  have hpmin : 0 < pmin := div_pos one_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hR i))
  have hstep (z : CensusRoster N A) (hz : z ∈ B) :
      max 0 (1 - censusTrapExitBound ν a S u δ N) ≤ ∑ y ∈ B, (C).P z y := by
    let p := censusFrequency z
    let m := ∑ j, p j * fitness a S j
    have hm := meanFitness_pos (fitness a S) p (fitness_pos a S) (censusFrequency_nonneg z)
      (censusFrequency_sum hN z)
    have hm₁ : m ≤ 1 := by
      calc
        _ ≤ ∑ j, p j := sum_le_sum fun j _ => mul_le_of_le_one_right
          (censusFrequency_nonneg z j) (fitness_le_one a S hS j)
        _ = 1 := censusFrequency_sum hN z
    have hratio : pmin ≤ p none / m :=
      (censusTrap_frequency_ge ν a S u δ hN hR z hz).trans
        ((le_div_iff₀ hm).2 (mul_le_of_le_one_right (censusFrequency_nonneg z none) hm₁))
    have hrow (i : A) :
        (∑ y with R i * censusFrequency y none < censusFrequency y (some i), (C).P z y) ≤
          Real.exp (-2 * (N : ℝ) * (η i / (1 + R i)) ^ 2) := by
      apply census_ratio_violation_row_le ν a S u hN hν₀ hν hu₀ hu₁ z i (R i) (η i)
        (hR i) (mul_nonneg (mul_nonneg (mul_nonneg hδ hu₀) (hν₀ i)) hpmin.le)
      have hgap := mutationSelection_effectRatioUpper_margin ν a S u δ hS ha hν₀ hν
        hu₀ hu₁ hα p (censusFrequency_nonneg z) (censusFrequency_sum hN z) (mem_filter.1 hz).2 i
      have he := mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (mul_nonneg hδ hu₀) (hν₀ i))
      change η i ≤ δ * u * ν i * (p none / m) at he
      change (q z) (some i) + δ * u * ν i * (p none / m) ≤ R i * (q z) none at hgap
      linarith
    have hbad : ∑ y ∈ Bᶜ, (C).P z y ≤ censusTrapExitBound ν a S u δ N := by
      calc
        _ = ∑ y, if y ∉ B then (C).P z y else 0 := by
          rw [← sum_filter]
          congr 1
          ext y
          simp
        _ ≤ ∑ y, ∑ i : A,
            if R i * censusFrequency y none < censusFrequency y (some i) then (C).P z y else 0 := by
          apply sum_le_sum
          intro y _
          by_cases hy : y ∈ B
          · rw [ite_eq_right (not_not.mpr hy)]
            exact sum_nonneg fun _ _ => ite_nonneg ((C).nonneg z y) (le_refl 0)
          · rw [ite_eq_left hy]
            have hsome : ∃ i : A, R i * censusFrequency y none < censusFrequency y (some i) := by
              simpa [censusTrap, not_forall, not_le] using hy
            obtain ⟨i, hi⟩ := hsome
            calc
              _ = (if R i * censusFrequency y none < censusFrequency y (some i)
                  then (C).P z y else 0) := (ite_eq_left hi).symm
              _ ≤ _ := single_le_sum (f := fun j : A =>
                if R j * censusFrequency y none < censusFrequency y (some j) then
                  (C).P z y else 0)
                (fun _ _ => ite_nonneg ((C).nonneg z y) (le_refl 0)) (mem_univ i)
        _ ≤ _ := by
          rw [sum_comm]
          simp_rw [← sum_filter]
          exact sum_le_sum fun i _ => hrow i
    have htotal := (C).row_sum z
    rw [← sum_add_sum_compl B] at htotal
    exact max_le (sum_nonneg fun y _ => (C).nonneg z y) (by linarith)
  have hsub : B ⊆ (optimumFree N A)ᶜ := by
    intro z hz
    apply mem_compl.2
    intro hfree
    have he := censusTrap_frequency_ge ν a S u δ hN hR z hz
    rw [censusFrequency_none_of_mem_optimumFree hfree] at he
    exact hpmin.not_ge he
  exact (sum_stepN_ge_pow_of_inside (C) B _ (le_max_left _ _) hstep t x hx).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => (C).stepN_nonneg t x y)

include hν₀ hS ha hu₀ hδ hα in
theorem census_allOptimum_mem_censusTrap :
    (fun _ : Fin N => (none : Option A)) ∈ B := by
  apply mem_filter.2 ⟨mem_univ _, ?_⟩
  intro i
  have hR : 0 ≤ R i :=
    mul_nonneg (div_nonneg (by linarith) hα.le)
      (equilibrium_nonneg ν a S u hν₀ hS ha hu₀ hα.le (some i))
  have hzero : censusFrequency (fun _ : Fin N => (none : Option A)) (some i) = 0 := by
    simp [censusFrequency]
  rw [hzero]
  exact mul_nonneg hR (censusFrequency_nonneg _ _)

end Rhone.MarkovChain.HouseOfCards
