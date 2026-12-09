/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.PeriodicAtomicMoranFixation
public import Rhone.MarkovChain.DriftHeterozygosity

/-! # Heterozygosity across neutral Moran births, deaths and replacements -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.MoranCensusHeterozygosity

open Finset
open ChangingCensusMoranFixation (CountMove clone remove replace twoPointRow_sum_mul)
open PeriodicAtomicMoranFixation (compose)

/-- The output heterozygosity uses the census after the specified event. -/
def HasFactor {N M : ℕ} (move : CountMove N M) (a : ℝ) : Prop :=
  ∀ i, (∑ j, move.row i j * het M j) = a * het N i

theorem replacement_factor (N : ℕ) : HasFactor (replace N) (1 - 2 / (N : ℝ) ^ 2) :=
  moran_expect_het N

theorem clone_factor (N : ℕ) (hN : 0 < N) :
    HasFactor (clone N hN) (1 - 1 / ((N : ℝ) + 1) ^ 2) := by
  intro i
  simp only [clone, twoPointRow_sum_mul, het, Nat.cast_add, Nat.cast_one]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem removal_factor (N : ℕ) (hN : 0 < N) :
    HasFactor (remove N hN) (1 - 1 / (N : ℝ) ^ 2) := by
  intro i
  simp only [remove, twoPointRow_sum_mul, het, ChangingCensusMoranFixation.afterFocalDeath,
    ChangingCensusMoranFixation.afterOtherDeath]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  by_cases hz : i.val = 0
  · simp [hz]
  by_cases ht : i.val = N + 1
  · have hs : (N : ℝ) + 1 ≠ 0 := by positivity
    simp [ht, hn, hs]
  have hmin : min i.val N = i.val := by have := i.isLt; omega
  rw [hmin, Nat.cast_sub (show 1 ≤ i.val by omega)]
  push_cast
  have hs : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem compose_factor {N M K : ℕ} {A : CountMove N M} {B : CountMove M K}
    {a b : ℝ} (ha : HasFactor A a) (hb : HasFactor B b) :
    HasFactor (compose A B) (a * b) := by
  intro i
  simp only [compose, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j, A.row i j * (∑ k, B.row j k * het K k) := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ j, b * (A.row i j * het M j) := by
      apply sum_congr rfl
      intro j _
      rw [hb]
      ring
    _ = _ := by rw [← mul_sum, ha]; ring

/-- A schedule from three old gene copies to five new gene copies. -/
def threeToFiveSchedule : CountMove 3 5 :=
  compose (compose (compose (replace 3) (clone 3 (by decide))) (clone 4 (by decide))) (replace 5)

theorem three_to_five_schedule_factor : HasFactor threeToFiveSchedule (161 / 250) := by
  have h := compose_factor (compose_factor (compose_factor (replacement_factor 3)
    (clone_factor 3 (by decide))) (clone_factor 4 (by decide))) (replacement_factor 5)
  norm_num at h
  exact h

/-- The four inputs to a literal census formula at an event: old or new census,
    each counted as gene copies or as twice the number of diploid individuals. -/
def literalFactors (old new : ℚ) : List ℚ :=
  [1 - 1 / (2 * old), 1 - 1 / old, 1 - 1 / (2 * new), 1 - 1 / new]

/-- Enumerate all 256 readings, including coincidences between choices at unchanged census. -/
theorem three_to_five_schedule_rejects_literal_products :
    (161 / 250 : ℚ) ∉
      ((literalFactors 3 3).flatMap fun a =>
        (literalFactors 3 4).flatMap fun b =>
        (literalFactors 4 5).flatMap fun c =>
        (literalFactors 5 5).map fun d => a * b * c * d) := by
  intro h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, he⟩ := h
  norm_num [literalFactors] at ha hb hc hd
  have ha' : a = 5 / 6 ∨ a = 2 / 3 := by tauto
  have hd' : d = 9 / 10 ∨ d = 4 / 5 := by tauto
  rcases ha' with (rfl | rfl) <;> rcases hb with (rfl | rfl | rfl | rfl) <;>
    rcases hc with (rfl | rfl | rfl | rfl) <;> rcases hd' with (rfl | rfl) <;>
    norm_num at he

/-- The initial state has positive heterozygosity. Its actual expected final value is 322/1125. -/
theorem three_to_five_schedule_expectation :
    (∑ j, threeToFiveSchedule.row 1 j * het 5 j) = 322 / 1125 := by
  rw [three_to_five_schedule_factor]
  norm_num [het]

end Rhone.MarkovChain.MoranCensusHeterozygosity
