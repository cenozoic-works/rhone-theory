/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.TwoSiteSamplingNormalization

/-! # Finite two-site sampling duality: model cases, count scale, and split-step defect -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.WFTwoLocusDual

open Finset Rhone.Dynamics Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD
open scoped Matrix

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
theorem twoSiteH_eq_literalScaled {M : ℕ} (hM : 2 ≤ M) (u : Fin 2) (a : AlleleCounts M 4) :
    twoSiteH u a = literalScaledTwoSiteTest (M : ℝ) u a := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : (M : ℝ) ≠ 0 := by linarith
  fin_cases u
  · change (a.val 0 : ℝ) = (M : ℝ) * ((a.val 0 : ℝ) / M)
    exact (mul_div_cancel₀ _ hm).symm
  · change ((M : ℝ) * (((a.val 0 : ℝ) + a.val 1) / M) * (((a.val 0 : ℝ) + a.val 2) / M) -
        a.val 0) / ((M : ℝ) - 1) =
      ((M : ℝ) * (((a.val 0 : ℝ) / M + a.val 1 / M) * ((a.val 0 : ℝ) / M + a.val 2 / M)) -
        (M : ℝ) * ((a.val 0 : ℝ) / M)) / ((M : ℝ) - 1)
    field_simp

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem literalScaledTwoSite_split_defect {M : ℕ} (hM : 2 ≤ M) (r c : ℝ)
    (a : AlleleCounts M 4) :
    (∑ b : AlleleCounts M 4, countMatrix M r 0 a b * literalScaledTwoSiteTest c 1 b) -
      (∑ v : Fin 2, twoSiteT M r 1 v * literalScaledTwoSiteTest c v a) =
        (1 - c) * ((countGametes M a).recombine r).x11 / ((M : ℝ) - 1) := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : (M : ℝ) ≠ 0 := by linarith
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  have hsplit : ∀ b : AlleleCounts M 4,
      literalScaledTwoSiteTest c 1 b =
        twoSiteSamplingTest 1 b + ((1 - c) / ((M : ℝ) - 1)) * twoSiteSamplingTest 0 b := by
    intro b
    change ((M : ℝ) * ((countGametes M b).pA * (countGametes M b).pB) -
        c * (countGametes M b).x11) / ((M : ℝ) - 1) =
      ((M : ℝ) * ((countGametes M b).pA * (countGametes M b).pB) -
        (countGametes M b).x11) / ((M : ℝ) - 1) +
      ((1 - c) / ((M : ℝ) - 1)) * (countGametes M b).x11
    ring
  have h0 := twoSiteSampling_duality hM r 1 0 a
  have h1 := twoSiteSampling_duality hM r 1 1 a
  rw [pow_one, pow_one] at h0 h1
  have hfwd :
      ∑ b : AlleleCounts M 4, countMatrix M r 0 a b * literalScaledTwoSiteTest c 1 b =
        (∑ v : Fin 2, twoSiteT M r 1 v * twoSiteSamplingTest v a) +
          ((1 - c) / ((M : ℝ) - 1)) *
            (∑ v : Fin 2, twoSiteT M r 0 v * twoSiteSamplingTest v a) := by
    simp_rw [hsplit, mul_add]
    rw [Finset.sum_add_distrib, h1]
    congr 1
    rw [← h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfwd]
  simp [Fin.sum_univ_two, twoSiteT, twoSiteSamplingTest, literalScaledTwoSiteTest,
    Gametes.recombine]
  field_simp
  ring

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem literalScaledTwoSite_split_iff {M : ℕ} (hM : 2 ≤ M) (r c : ℝ)
    (a : AlleleCounts M 4)
    (h : ((countGametes M a).recombine r).x11 ≠ 0) :
    (∑ b : AlleleCounts M 4, countMatrix M r 0 a b * literalScaledTwoSiteTest c 1 b) =
      (∑ v : Fin 2, twoSiteT M r 1 v * literalScaledTwoSiteTest c v a) ↔ c = 1 := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  rw [← sub_eq_zero, literalScaledTwoSite_split_defect hM, div_eq_zero_iff,
    or_iff_left hm1, mul_eq_zero, or_iff_left h, sub_eq_zero, eq_comm]

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem twoSiteLiteral_linked_defect {M : ℕ} (hM : 2 ≤ M) (r : ℝ)
    (a : AlleleCounts M 4) :
    (∑ b : AlleleCounts M 4, countMatrix M r 0 a b * twoSiteH 0 b) -
      (∑ v : Fin 2, twoSiteT M r 0 v * twoSiteH v a) =
        r * ((M : ℝ) - 1) * ((countGametes M a).pA * (countGametes M a).pB) := by
  simp_rw [twoSiteH_eq_literalScaled hM]
  exact literalScaledTwoSite_linked_defect hM r (M : ℝ) a

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem twoSiteLiteral_split_defect {M : ℕ} (hM : 2 ≤ M) (r : ℝ)
    (a : AlleleCounts M 4) :
    (∑ b : AlleleCounts M 4, countMatrix M r 0 a b * twoSiteH 1 b) -
      (∑ v : Fin 2, twoSiteT M r 1 v * twoSiteH v a) =
        -((countGametes M a).recombine r).x11 := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [twoSiteH_eq_literalScaled hM]
  rw [literalScaledTwoSite_split_defect hM r (M : ℝ) a]
  have hneg : (1 : ℝ) - M = -((M : ℝ) - 1) := by ring
  rw [hneg, neg_mul, neg_div, mul_div_cancel_left₀ _ hm1]

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem twoSiteLiteral_witness_lhs :
    ∑ b : AlleleCounts 4 4, ((countMatrix 4 (1 / 3) 0) ^ 1) witnessZ b * twoSiteH 0 b = 1 := by
  have e : ∀ b : AlleleCounts 4 4, ((countMatrix 4 (1 / 3) 0) ^ 1) witnessZ b * twoSiteH 0 b =
      samplingKernel 4 (forcedGametes (1 / 3) 0 (countGametes 4 witnessZ)) b *
        ((b.val 0 : ℕ) : ℝ) := by
    intro b
    simp [countMatrix, forcedCountKernel, twoSiteH, twoSiteHL]
  simp_rw [e]
  rw [samplingKernel_first_moment, witness_forced_vector]
  · norm_num
  · rw [witness_forced_vector]; simp

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem twoSiteLiteral_witness_rhs :
    ∑ V : Fin 2, ((twoSiteT 4 (1 / 3)) ^ 1) 0 V * twoSiteH V witnessZ = 3 / 4 := by
  simp [Fin.sum_univ_two, twoSiteT, twoSiteH, twoSiteHL, twoSiteHS, witnessZ]
  norm_num

/-- A second allele-count state for the normalization check: two copies each of `AB` and `ab`. -/
def witnessZ2002 : AlleleCounts 4 4 :=
  ⟨![2, 0, 0, 2], by simp [Finset.mem_piAntidiag, Fin.sum_univ_four]⟩

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem twoSiteLiteral_witness2002_rhs :
    ∑ V : Fin 2, ((twoSiteT 4 (1 / 3)) ^ 1) 0 V * twoSiteH V witnessZ2002 = 17 / 12 := by
  simp [Fin.sum_univ_two, twoSiteT, twoSiteH, twoSiteHL, twoSiteHS, witnessZ2002]
  norm_num

/-- Normalization check for the two-site sampling duality (durrett2008, sec. 8.2, Lemma 8.1): with
the raw count of the linked gamete in place of its frequency, the one-step identity against
`twoSiteT` fails by the stated defect. Durrett's lemma uses frequencies; the correctly normalized
duality is `twoSiteSampling_duality`. -/
theorem twoSiteLiteral_witness2002_lhs :
    ∑ b : AlleleCounts 4 4,
      ((countMatrix 4 (1 / 3) 0) ^ 1) witnessZ2002 b * twoSiteH 0 b = 5 / 3 := by
  have hd := twoSiteLiteral_linked_defect (M := 4) (by norm_num) (1 / 3) witnessZ2002
  have hr := twoSiteLiteral_witness2002_rhs
  rw [pow_one] at hr ⊢
  have hpg : (countGametes 4 witnessZ2002).pA * (countGametes 4 witnessZ2002).pB = 1 / 4 := by
    simp [countGametes, TwoLocusSelection.fromVector, Gametes.pA, Gametes.pB, witnessZ2002]
    norm_num
  rw [hr, hpg] at hd
  linarith

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
theorem twoSiteLiteral_diploid_duality_fails :
    ¬ (∀ (N : ℕ) (_ : 1 ≤ N) (r : ℝ) (_ : 0 < r) (_ : r ≤ 1 / 2) (t : ℕ) (U : Fin 2)
        (z : AlleleCounts (2 * N) 4),
      ∑ b : AlleleCounts (2 * N) 4, ((countMatrix (2 * N) r 0) ^ t) z b * twoSiteH U b =
        ∑ V : Fin 2, ((twoSiteT (2 * N) r) ^ t) U V * twoSiteH V z) := by
  intro h
  have h1 := h 2 (by norm_num) (1 / 3) (by norm_num) (by norm_num) 1 0 witnessZ
  rw [twoSiteLiteral_witness_lhs, twoSiteLiteral_witness_rhs] at h1
  norm_num at h1

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, p. 322. -/
def twoSiteCountTest {M : ℕ} : Fin 2 → AlleleCounts M 4 → ℝ :=
  ![fun a => (a.val 0 : ℝ), fun a =>
    (((a.val 0 : ℝ) + a.val 1) * ((a.val 0 : ℝ) + a.val 2) - a.val 0) / ((M : ℝ) - 1)]

private theorem twoSiteCountTest_eq {M : ℕ} (hM : 2 ≤ M) (u : Fin 2) (a : AlleleCounts M 4) :
    twoSiteCountTest u a = (M : ℝ) * twoSiteSamplingTest u a := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  fin_cases u
  · simp [twoSiteCountTest, twoSiteSamplingTest, countGametes, TwoLocusSelection.fromVector,
      Gametes.pA, Gametes.pB]
    field_simp
  · simp [twoSiteCountTest, twoSiteSamplingTest, countGametes, TwoLocusSelection.fromVector,
      Gametes.pA, Gametes.pB]
    field_simp

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, p. 322. -/
theorem twoSiteCount_duality_haploid {M : ℕ} (hM : 2 ≤ M) (r : ℝ) (t : ℕ) (u : Fin 2)
    (a : AlleleCounts M 4) :
    ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * twoSiteCountTest u b =
      ∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * twoSiteCountTest v a := by
  simp_rw [twoSiteCountTest_eq hM]
  exact twoSiteSampling_scaled_duality hM r (M : ℝ) t u a

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, p. 322. -/
theorem twoSiteCount_duality_diploid {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (t : ℕ) (u : Fin 2)
    (a : AlleleCounts (2 * N) 4) :
    ∑ b : AlleleCounts (2 * N) 4, ((countMatrix (2 * N) r 0) ^ t) a b * twoSiteCountTest u b =
      ∑ v : Fin 2, ((twoSiteT (2 * N) r) ^ t) u v * twoSiteCountTest v a :=
  twoSiteCount_duality_haploid (by omega) r t u a

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
theorem duality_pairs_wf_haploid_recombination {M : ℕ} (hM : 2 ≤ M) (r : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts M 4) :
    ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * twoSiteSamplingTest u b =
      ∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * twoSiteSamplingTest v a :=
  twoSiteSampling_duality hM r t u a

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
theorem duality_pairs_wf_haploid_multilocus {M : ℕ} (hM : 2 ≤ M) (r : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts M 4) :
    ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * twoSiteSamplingTest u b =
      ∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * twoSiteSamplingTest v a :=
  twoSiteSampling_duality hM r t u a

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
theorem duality_pairs_wf_diploid_recombination {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts (2 * N) 4) :
    ∑ b : AlleleCounts (2 * N) 4, ((countMatrix (2 * N) r 0) ^ t) a b * twoSiteSamplingTest u b =
      ∑ v : Fin 2, ((twoSiteT (2 * N) r) ^ t) u v * twoSiteSamplingTest v a :=
  twoSiteSampling_duality (by omega) r t u a

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
theorem duality_pairs_wf_diploid_multilocus {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts (2 * N) 4) :
    ∑ b : AlleleCounts (2 * N) 4, ((countMatrix (2 * N) r 0) ^ t) a b * twoSiteSamplingTest u b =
      ∑ v : Fin 2, ((twoSiteT (2 * N) r) ^ t) u v * twoSiteSamplingTest v a :=
  twoSiteSampling_duality (by omega) r t u a

end Rhone.Coalescent.WFTwoLocusDual
