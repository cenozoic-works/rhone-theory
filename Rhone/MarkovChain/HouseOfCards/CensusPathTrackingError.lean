/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError
public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1
public import Rhone.MarkovChain.JumpProcesses.RareTransitionSpacing

/-! # A uniform finite-trajectory bound for census frequency tracking errors -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset MeasureTheory

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" x => mutationSelection ν a S u (censusFrequency x)

theorem censusFrequency_expect_l1_sq_le (x : CensusRoster N A) :
    (C).expect (fun y => finiteArrayL1 (censusFrequency y) (q x) ^ 2) x ≤
      (Fintype.card (Option A) : ℝ) ^ 2 / (4 * (N : ℝ)) := by
  let m := (Fintype.card (Option A) : ℝ)
  let e (y : CensusRoster N A) (j : Option A) := censusFrequency y j - (q x) j
  have hc (y : CensusRoster N A) :
      finiteArrayL1 (censusFrequency y) (q x) ^ 2 ≤ m * ∑ j, (e y j) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Option A => (1 : ℝ))
      (fun j => |e y j|)
    simpa [finiteArrayL1, m, e] using h
  have hvar (j : Option A) : (C).expect (fun y => (e y j) ^ 2) x ≤
      1 / (4 * (N : ℝ)) := by
    change (C).expect (fun y => (censusFrequency y j - (q x) j) ^ 2) x ≤ _
    rw [censusFrequency_expect_centered_sq ν a S u hN hν₀ hν hu₀ hu₁]
    have he : (q x) j * (1 - (q x) j) ≤ 1/4 := by
      nlinarith [sq_nonneg ((q x) j - 1/2)]
    calc
      _ ≤ (1/4 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right he (Nat.cast_nonneg N)
      _ = _ := by ring
  calc
    _ ≤ ∑ y : CensusRoster N A, (C).P x y * (m * ∑ j, (e y j) ^ 2) := by
      rw [FinChain.expect_apply]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hc y) ((C).nonneg x y)
    _ = m * ∑ j, (C).expect (fun y => (e y j) ^ 2) x := by
      rw [mul_sum]
      simp only [FinChain.expect_apply]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ m * ∑ _j : Option A, (1 / (4 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hvar j) (Nat.cast_nonneg _)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; unfold m; ring

theorem censusFrequency_l1_error_row_le (x : CensusRoster N A) (ε : ℝ) (hε : 0 < ε) :
    (∑ y with ε < finiteArrayL1 (censusFrequency y) (q x), (C).P x y) ≤
      ((Fintype.card (Option A) : ℝ) ^ 2 / (4 * (N : ℝ))) / ε ^ 2 := by
  let U := univ.filter (fun y : CensusRoster N A =>
    ε < finiteArrayL1 (censusFrequency y) (q x))
  apply (le_div_iff₀ (pow_pos hε _)).2
  calc
    _ = ∑ y ∈ U, (C).P x y * ε ^ 2 := sum_mul U _ _
    _ ≤ ∑ y ∈ U, (C).P x y * finiteArrayL1 (censusFrequency y) (q x) ^ 2 :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε.le (mem_filter.1 hy).2.le _) ((C).nonneg x y)
    _ ≤ (C).expect (fun y => finiteArrayL1 (censusFrequency y) (q x) ^ 2) x := by
      rw [FinChain.expect_apply]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg ((C).nonneg x y) (sq_nonneg _)
    _ ≤ _ := censusFrequency_expect_l1_sq_le ν a S u hN hν₀ hν hu₀ hu₁ x

variable [MeasurableSpace (CensusRoster N A)] [DiscreteMeasurableSpace (CensusRoster N A)]

theorem censusFrequency_l1_error_path_le (x : CensusRoster N A) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ((C).pathLaw x).real
      (⋃ i : Fin m, FinChain.transitionEvent
        (fun y z => ε < finiteArrayL1 (censusFrequency z) (q y)) i.val) ≤
      (m : ℝ) * (((Fintype.card (Option A) : ℝ) ^ 2 / (4 * (N : ℝ))) / ε ^ 2) := by
  let J (y z : CensusRoster N A) := ε < finiteArrayL1 (censusFrequency z) (q y)
  have hrow (y : CensusRoster N A) : ((C).kernel y).real {z | J y z} ≤
      ((Fintype.card (Option A) : ℝ) ^ 2 / (4 * (N : ℝ))) / ε ^ 2 := by
    classical
    let U := univ.filter (fun z => J y z)
    have hset : ((U : Finset (CensusRoster N A)) : Set (CensusRoster N A)) = {z | J y z} := by
      ext z
      simp [U]
    rw [← hset, ← sum_measureReal_singleton]
    simp_rw [FinChain.kernel_real_singleton]
    exact censusFrequency_l1_error_row_le ν a S u hN hν₀ hν hu₀ hu₁ y ε hε
  simpa only [Fintype.card_fin, J] using
    (C).pathLaw_real_iUnion_transitionEvent_le x J _ hrow (fun i : Fin m => i.val)

end Rhone.MarkovChain.HouseOfCards
