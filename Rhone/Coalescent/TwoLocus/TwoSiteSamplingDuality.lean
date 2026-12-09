/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.TwoSiteTestFunctions

/-! # Linked and distinct-copy sampling duality at two sites -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.WFTwoLocusDual

open Finset Rhone.Dynamics Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD
open scoped Matrix

def twoSiteSamplingTest {M : ℕ} : Fin 2 → AlleleCounts M 4 → ℝ :=
  ![fun a => (countGametes M a).x11, fun a =>
    let g := countGametes M a
    ((M : ℝ) * (g.pA * g.pB) - g.x11) / ((M : ℝ) - 1)]

def twoSiteSamplingMatrix (M : ℕ) : Matrix (AlleleCounts M 4) (Fin 2) ℝ :=
  fun a u => twoSiteSamplingTest u a

private theorem samplingExpectation_rawCountFeatures (M : ℕ) (g : Gametes ℝ) (ht : g.total = 1)
    (i : Fin 14) :
    samplingExpectation M g (fun b => rawCountFeatures M b i) = rawMomentFormula M g i := by
  rw [sampling_expectation_allocation]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (allocation_raw_moments M g ht) i

private theorem samplingExpectation_div (M : ℕ) (g : Gametes ℝ)
    (f : AlleleCounts M 4 → ℝ) (d : ℝ) :
    samplingExpectation M g (fun b => f b / d) = samplingExpectation M g f / d := by
  unfold samplingExpectation
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => (mul_div_assoc _ _ _).symm

private theorem samplingExpectation_sub (M : ℕ) (g : Gametes ℝ)
    (f h : AlleleCounts M 4 → ℝ) :
    samplingExpectation M g (fun b => f b - h b) =
      samplingExpectation M g f - samplingExpectation M g h := by
  unfold samplingExpectation
  simp_rw [mul_sub, sum_sub_distrib]

private theorem twoSiteSamplingTest_linked_expectation {M : ℕ} (hM : 0 < M) (g : Gametes ℝ)
    (ht : g.total = 1) :
    samplingExpectation M g (twoSiteSamplingTest 0) = g.x11 := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  change samplingExpectation M g (fun b => rawCountFeatures M b 3 / M) = g.x11
  rw [samplingExpectation_div, samplingExpectation_rawCountFeatures M g ht]
  change (M : ℝ) * g.x11 / M = g.x11
  field_simp

private theorem twoSiteSamplingTest_split_expectation {M : ℕ} (hM : 2 ≤ M) (g : Gametes ℝ)
    (ht : g.total = 1) :
    samplingExpectation M g (twoSiteSamplingTest 1) = g.pA * g.pB := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  have htest : twoSiteSamplingTest (M := M) 1 = fun b =>
      (rawCountFeatures M b 6 / M - rawCountFeatures M b 3 / M) / ((M : ℝ) - 1) := by
    funext b
    simp [twoSiteSamplingTest, rawCountFeatures, rawFeatures, countGametes,
      TwoLocusSelection.fromVector, Gametes.pA, Gametes.pB]
    field_simp
  rw [htest, samplingExpectation_div, samplingExpectation_sub, samplingExpectation_div,
    samplingExpectation_div, samplingExpectation_rawCountFeatures M g ht,
    samplingExpectation_rawCountFeatures M g ht]
  change (((M : ℝ) * g.pA * g.pB * ((M : ℝ) - 1) + (M : ℝ) * g.x11) / M -
    (M : ℝ) * g.x11 / M) / ((M : ℝ) - 1) = g.pA * g.pB
  field_simp
  ring

private theorem forcedGametes_zero_mutation (r : ℝ) (g : Gametes ℝ) :
    forcedGametes r 0 g = g.recombine r := by
  unfold forcedGametes
  generalize g.recombine r = q
  cases q
  simp [independentMutation, TwoLocusSelection.fromVector, TwoLocusSelection.vector,
    Fin.sum_univ_four, firstIndex, secondIndex, MutationModels.pimTransition]

theorem twoSiteSamplingMatrix_step {M : ℕ} (hM : 2 ≤ M) (r : ℝ) :
    countMatrix M r 0 * twoSiteSamplingMatrix M =
      twoSiteSamplingMatrix M * (twoSiteT M r).transpose := by
  have hM0 : 0 < M := by omega
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM0)
  have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  ext a u
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change samplingExpectation M (forcedGametes r 0 (countGametes M a)) (twoSiteSamplingTest u) =
    ∑ v : Fin 2, twoSiteSamplingTest v a * twoSiteT M r u v
  rw [forcedGametes_zero_mutation]
  have ht := count_gametes_total M hM0 a
  have htr := Gametes.total_recombine r ht
  have hu : u.val = 0 ∨ u.val = 1 := by omega
  rcases hu with hu | hu
  · have he : u = 0 := Fin.ext hu
    subst u
    rw [twoSiteSamplingTest_linked_expectation hM0 _ htr]
    simp [Fin.sum_univ_two, twoSiteT, twoSiteSamplingTest, Gametes.recombine]
    field_simp
    ring
  · have he : u = 1 := Fin.ext hu
    subst u
    rw [twoSiteSamplingTest_split_expectation hM _ htr, Gametes.recombine_pA r ht,
      Gametes.recombine_pB r ht]
    simp [Fin.sum_univ_two, twoSiteT, twoSiteSamplingTest]
    field_simp
    ring

private theorem twoSiteSamplingMatrix_pow {M : ℕ} (hM : 2 ≤ M) (r : ℝ) (t : ℕ) :
    countMatrix M r 0 ^ t * twoSiteSamplingMatrix M =
      twoSiteSamplingMatrix M * ((twoSiteT M r) ^ t).transpose := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_assoc, twoSiteSamplingMatrix_step hM, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← Matrix.transpose_mul, ← pow_succ']

theorem twoSiteSampling_duality {M : ℕ} (hM : 2 ≤ M) (r : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts M 4) :
    ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * twoSiteSamplingTest u b =
      ∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * twoSiteSamplingTest v a := by
  have h := congrFun (congrFun (twoSiteSamplingMatrix_pow hM r t) a) u
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  change ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * twoSiteSamplingTest u b =
    ∑ v : Fin 2, _ at h
  rw [h]
  exact sum_congr rfl fun v _ => mul_comm _ _

end Rhone.Coalescent.WFTwoLocusDual
