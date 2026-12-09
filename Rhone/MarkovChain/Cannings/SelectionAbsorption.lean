/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs

/-! # Absorption for a Cannings count chain tilted by offspring fitness -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

noncomputable def selectionNormalizer (M : CanningsModel N Ω) (r : ℝ)
    (i : Fin (N + 1)) : ℝ :=
  ∑ j : Fin (N + 1), M.countChain.P i j * r ^ j.val

theorem selectionNormalizer_pos (M : CanningsModel N Ω) {r : ℝ} (hr : 0 < r)
    (i : Fin (N + 1)) : 0 < M.selectionNormalizer r i := by
  have hsum : 0 < ∑ j, M.countChain.P i j := by
    rw [M.countChain.row_sum]
    exact zero_lt_one
  obtain ⟨j, -, hj⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun j _ => M.countChain.nonneg i j)).mp hsum
  exact (Finset.sum_pos_iff_of_nonneg
    (fun k _ => mul_nonneg (M.countChain.nonneg i k) (pow_nonneg hr.le _))).mpr
      ⟨j, Finset.mem_univ _, mul_pos hj (pow_pos hr _)⟩

noncomputable def selectedCountChain (M : CanningsModel N Ω) (r : ℝ) (hr : 0 < r) :
    FinChain (Fin (N + 1)) where
  P i j := M.countChain.P i j * r ^ j.val / M.selectionNormalizer r i
  nonneg i j := div_nonneg (mul_nonneg (M.countChain.nonneg i j) (pow_nonneg hr.le _))
    (M.selectionNormalizer_pos hr i).le
  row_sum i := by
    rw [← Finset.sum_div]
    exact div_self (M.selectionNormalizer_pos hr i).ne'

theorem selectedCountChain_P_pos (M : CanningsModel N Ω) {r : ℝ} (hr : 0 < r)
    (i j : Fin (N + 1)) : 0 < (M.selectedCountChain r hr).P i j ↔ 0 < M.countChain.P i j := by
  change 0 < M.countChain.P i j * r ^ j.val / M.selectionNormalizer r i ↔
    0 < M.countChain.P i j
  rw [lt_div_iff₀ (M.selectionNormalizer_pos hr i), zero_mul]
  exact mul_pos_iff_of_pos_right (pow_pos hr j.val)

theorem selectedCountChain_one (M : CanningsModel N Ω) :
    M.selectedCountChain 1 one_pos = M.countChain := by
  have h (i : Fin (N + 1)) : M.selectionNormalizer 1 i = 1 := by
    simp [selectionNormalizer, M.countChain.row_sum]
  have hp : (M.selectedCountChain 1 one_pos).P = M.countChain.P := by
    ext i j
    change M.countChain.P i j * (1 : ℝ) ^ j.val / M.selectionNormalizer 1 i = _
    simp [h i]
  have eq_of_P {C D : FinChain (Fin (N + 1))} (hP : C.P = D.P) : C = D := by
    cases C
    cases D
    cases hP
    rfl
  exact eq_of_P hp

theorem selectedCountChain_stepN_pos (M : CanningsModel N Ω) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (i j : Fin (N + 1)) :
    0 < (M.selectedCountChain r hr).stepN n i j ↔ 0 < M.countChain.stepN n i j := by
  induction n generalizing i with
  | zero => simp only [FinChain.stepN_zero]
  | succ n ih =>
    rw [FinChain.stepN_succ, FinChain.stepN_succ, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_pos_iff_of_nonneg fun k _ =>
        mul_nonneg ((M.selectedCountChain r hr).nonneg i k)
          ((M.selectedCountChain r hr).stepN_nonneg n k j),
      Finset.sum_pos_iff_of_nonneg fun k _ =>
        mul_nonneg (M.countChain.nonneg i k) (M.countChain.stepN_nonneg n k j)]
    simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro k
    rw [mul_pos_iff, mul_pos_iff, M.selectedCountChain_P_pos hr i k, ih k]
    simp [not_lt_of_ge ((M.selectedCountChain r hr).nonneg i k),
      not_lt_of_ge (M.countChain.nonneg i k)]

theorem selectedCountChain_absorbing (M : CanningsModel N Ω) {r : ℝ} (hr : 0 < r) :
    (M.selectedCountChain r hr).IsAbsorbingSet (fixationBoundary N) := by
  intro i hi
  have hi' : M.countChain.IsAbsorbing i := canningsChain_absorbing M i hi
  have h (j : Fin (N + 1)) (hj : j ≠ i) : (M.selectedCountChain r hr).P i j = 0 := by
    apply le_antisymm _ ((M.selectedCountChain r hr).nonneg i j)
    rw [← not_lt, selectedCountChain_P_pos]
    simp [hi'.P_apply, Ne.symm hj]
  have hsum := (M.selectedCountChain r hr).row_sum i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero] at hsum
  · simpa [FinChain.IsAbsorbing] using hsum
  · intro j hj
    exact h j (Finset.ne_of_mem_erase hj)

theorem selectedCountChain_reaches (M : CanningsModel N Ω) (hM : M.NonDegenerate)
    {r : ℝ} (hr : 0 < r) : (M.selectedCountChain r hr).Reaches (fixationBoundary N) := by
  intro i
  obtain ⟨n, j, hj, hp⟩ := M.countChain_reaches hM i
  exact ⟨n, j, hj, (M.selectedCountChain_stepN_pos hr n i j).mpr hp⟩

theorem selectedCountChain_fixationProb (M : CanningsModel N Ω) (hM : M.NonDegenerate)
    (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    FixationProbSpec (M.selectedCountChain r hr) {Fin.last N} {0} :=
  fixation_of_boundary hN (M.selectedCountChain_absorbing hr) (M.selectedCountChain_reaches hM hr)

theorem selectedCountChain_meanAbsorptionTime (M : CanningsModel N Ω) (hM : M.NonDegenerate)
    {r : ℝ} (hr : 0 < r) :
    MeanTimeSpec (M.selectedCountChain r hr) (fixationBoundary N) :=
  mean_of_boundary (M.selectedCountChain_absorbing hr) (M.selectedCountChain_reaches hM hr)

theorem selectedCountChain_absorptionTimeVariance (M : CanningsModel N Ω) (hM : M.NonDegenerate)
    {r : ℝ} (hr : 0 < r) :
    VarianceSpec (M.selectedCountChain r hr) (fixationBoundary N) :=
  variance_of_boundary (M.selectedCountChain_absorbing hr) (M.selectedCountChain_reaches hM hr)

theorem selectedCountChain_conditionalFixationTime (M : CanningsModel N Ω) (hM : M.NonDegenerate)
    {r : ℝ} (hr : 0 < r) :
    ConditionalTimeSpec (M.selectedCountChain r hr) {Fin.last N} {0} :=
  conditional_of_boundary (M.selectedCountChain_absorbing hr) (M.selectedCountChain_reaches hM hr)

end Rhone.MarkovChain.CanningsModel
