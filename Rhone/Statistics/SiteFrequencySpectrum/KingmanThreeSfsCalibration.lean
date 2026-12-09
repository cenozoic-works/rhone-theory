/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.SfsCovariance

/-! # Exact second moments of the three-sample marked Kingman spectrum -/

@[expose] public section
namespace Rhone.Statistics

open Coalescent Finset MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem harmonic_one_real : (harmonic 1 : ℝ) = 1 := by
  rw [harmonic_cast_of_eq_succ (n := 0) rfl]
  norm_num [harmonic_zero]

private theorem harmonic_two_real : (harmonic 2 : ℝ) = 3 / 2 := by
  rw [harmonic_cast_of_eq_succ (n := 1) rfl, harmonic_cast_of_eq_succ (n := 0) rfl]
  norm_num [harmonic_zero]

private theorem harmonic_three_real : (harmonic 3 : ℝ) = 11 / 6 := by
  rw [harmonic_cast_of_eq_succ (n := 2) rfl, harmonic_two_real]
  norm_num

private theorem fuBeta_three_two : fuBeta 3 2 = 1 / 2 := by
  unfold fuBeta
  rw [harmonic_three_real]
  norm_num [harmonic_one_real]

private theorem fuSigma_three_one_one : fuSigma 3 1 1 = 1 / 2 := by
  rw [fuSigma_self, fuSigmaDiag]
  simpa only [show 2 * 1 < 3 by decide, ↓reduceIte, show 1 + 1 = 2 by decide] using fuBeta_three_two

private theorem fuSigma_three_two_two : fuSigma 3 2 2 = 1 / 4 := by
  rw [fuSigma_self, fuSigmaDiag]
  norm_num [fuBeta_three_two]

private theorem fuSigma_three_one_two : fuSigma 3 1 2 = 1 / 4 := by
  unfold fuSigma
  norm_num [harmonic_zero, harmonic_one_real, harmonic_two_real, fuBeta_three_two]

/-- Source: kingman1982, sec. 1; fu1995, eq. (1)–(5). -/
theorem markedKingmanThreeSfs_moments (θ : ℝ≥0) :
    (∫ x, markedKingmanSfs 3 1 x ∂markedKingmanLaw 3 θ) = (θ : ℝ) ∧
    (∫ x, markedKingmanSfs 3 2 x ∂markedKingmanLaw 3 θ) = (θ : ℝ) / 2 ∧
    variance (markedKingmanSfs 3 1) (markedKingmanLaw 3 θ) = (θ : ℝ) + (θ : ℝ) ^ 2 / 2 ∧
    variance (markedKingmanSfs 3 2) (markedKingmanLaw 3 θ) = (θ : ℝ) / 2 + (θ : ℝ) ^ 2 / 4 ∧
    cov[markedKingmanSfs 3 1, markedKingmanSfs 3 2; markedKingmanLaw 3 θ] = (θ : ℝ) ^ 2 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using markedKingmanSfs_mean (n := 3) (i := 1) (by decide) (by decide) θ
  · simpa using markedKingmanSfs_mean (n := 3) (i := 2) (by decide) (by decide) θ
  · rw [← covariance_self (measurable_markedKingmanSfs 3 1).aemeasurable,
      markedKingmanSfs_covariance (by decide) (by decide) (by decide) (by decide) θ,
      fuSigma_three_one_one]
    norm_num
    ring
  · rw [← covariance_self (measurable_markedKingmanSfs 3 2).aemeasurable,
      markedKingmanSfs_covariance (by decide) (by decide) (by decide) (by decide) θ,
      fuSigma_three_two_two]
    norm_num
    ring
  · rw [markedKingmanSfs_covariance (by decide) (by decide) (by decide) (by decide) θ,
      fuSigma_three_one_two]
    norm_num
    ring

/-- Source: kingman1982, sec. 1; fu1995, eq. (1)–(5). -/
theorem markedKingmanThreeSfs_folded_variance (θ : ℝ≥0) :
    variance (fun x => markedKingmanSfs 3 1 x + markedKingmanSfs 3 2 x) (markedKingmanLaw 3 θ) =
      3 * (θ : ℝ) / 2 + 5 * (θ : ℝ) ^ 2 / 4 := by
  have h := markedKingman_linear_sfs_variance 3 (fun _ => 1) θ
  have hs : Icc 1 (3 - 1 : ℕ) = {1, 2} := by decide
  have hf : fuSigma 3 2 1 = 1 / 4 := (fuSigma_comm 3 2 1).trans fuSigma_three_one_two
  rw [hs] at h
  simp only [one_mul, one_pow] at h
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide),
    sum_singleton, fuSigma_three_one_one, fuSigma_three_one_two, hf, fuSigma_three_two_two] at h
  push_cast at h
  rw [h]
  ring

end Rhone.Statistics
