/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure

/-! # Patterson f-statistics, unbiased finite-sample estimation, and anytime betting tests -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Rhone.Statistics.Differentiation.PattersonF

open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section BinomialMoments

noncomputable def sampleFreq (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (k : ℝ) / (n : ℝ)

noncomputable def unbiasedHalfHet (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))

noncomputable def hetCorrection (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  sampleFreq n k * (1 - sampleFreq n k) / ((n : ℝ) - 1)

theorem sampleFreq_mem_unit {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    0 ≤ sampleFreq n k ∧ sampleFreq n k ≤ 1 := by
  unfold sampleFreq
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn0.le, ?_⟩
  rw [div_le_one hn0]
  exact_mod_cast Nat.le_of_lt_succ k.2

theorem hetCorrection_eq_unbiasedHalfHet_div {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    hetCorrection n k = unbiasedHalfHet n k / (n : ℝ) := by
  unfold hetCorrection unbiasedHalfHet sampleFreq
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]

theorem sampleFreq_sq_sub_hetCorrection {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    sampleFreq n k ^ 2 - hetCorrection n k =
    (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  unfold hetCorrection sampleFreq
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]
  ring

theorem sum_binomProb_sampleFreq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1), sampleFreq n k * binomProb n k p = p :=
  sum_binomProb_first_moment hn p

theorem sum_binomProb_second_moment {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1),
      ((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * binomProb n k p = p ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((k : ℝ) * ((k : ℝ) - 1) /
      (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) * binomProb (m + 2) k p)]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  rw [Finset.sum_range_succ']
  have hzero1 :
      (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) /
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) *
        binomProb (m + 2) (0 + 1) p = 0 := by
    norm_num
  rw [hzero1, add_zero]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) /
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) *
        binomProb (m + 2) (j + 2) p) =
      p ^ 2 * binomProb m j p := by
    intro j _
    unfold binomProb
    have hchoose1 : ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
        (Nat.choose (m + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m + 1) (j + 1)
    have hchoose2 : ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) =
        (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    have hchoose : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) =
        (Nat.choose (m + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      calc
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)
          = ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) := by ring
        _ = ((m + 2 : ℕ) : ℝ) * ((Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              rw [hchoose2]
        _ = (((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) * ((j + 1 : ℕ) : ℝ) := by
              ring
        _ = (Nat.choose (m + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
              rw [hchoose1]
    have hsub : m + 2 - (j + 2) = m - j := by omega
    have hpow : p ^ (j + 2) = p ^ j * p ^ 2 := by rw [pow_add]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1 : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
      have : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this]
      positivity
    have hj1 : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hm1eq : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, hpow]
    field_simp [hm2, hm1]
    rw [hj1, hm1eq]
    linear_combination p ^ j * p ^ 2 * (1 - p) ^ (m - j) * hchoose.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    sum_binomProb, mul_one]

theorem sum_binomProb_unbiasedHalfHet {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1), unbiasedHalfHet n k * binomProb n k p = p * (1 - p) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsplit : ∀ k : Fin (n + 1),
      unbiasedHalfHet n k * binomProb n k p =
      ((k : ℝ) / (n : ℝ)) * binomProb n k p -
      ((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * binomProb n k p := by
    intro k
    unfold unbiasedHalfHet
    field_simp [hn0, hn1]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, sum_binomProb_first_moment (by omega) p,
    sum_binomProb_second_moment hn p]
  ring

theorem sum_binomProb_hetCorrection {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1), hetCorrection n k * binomProb n k p = p * (1 - p) / (n : ℝ) := by
  have hrew : ∀ k : Fin (n + 1),
      hetCorrection n k * binomProb n k p =
      (unbiasedHalfHet n k * binomProb n k p) / (n : ℝ) := by
    intro k
    rw [hetCorrection_eq_unbiasedHalfHet_div hn k, div_mul_eq_mul_div]
  simp_rw [hrew]
  rw [← Finset.sum_div, sum_binomProb_unbiasedHalfHet hn p]

theorem sum_binomProb_sampleFreq_sq_sub_het {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ k : Fin (n + 1), (sampleFreq n k ^ 2 - hetCorrection n k) * binomProb n k p = p ^ 2 := by
  simp_rw [sampleFreq_sq_sub_hetCorrection hn]
  exact sum_binomProb_second_moment hn p

end BinomialMoments

section PattersonDefinitionsAndUnbiasedness

noncomputable def f2Pop (pA pB : ℝ) : ℝ :=
  (pA - pB) ^ 2

noncomputable def f3Pop (pC pA pB : ℝ) : ℝ :=
  (pC - pA) * (pC - pB)

noncomputable def f4Pop (pA pB pC pD : ℝ) : ℝ :=
  (pA - pB) * (pC - pD)

noncomputable def f2Hat (nA nB : ℕ) (kA : Fin (nA + 1)) (kB : Fin (nB + 1)) : ℝ :=
  (sampleFreq nA kA - sampleFreq nB kB) ^ 2 - hetCorrection nA kA - hetCorrection nB kB

noncomputable def f3Hat (nC nA nB : ℕ)
    (kC : Fin (nC + 1)) (kA : Fin (nA + 1)) (kB : Fin (nB + 1)) : ℝ :=
  (sampleFreq nC kC - sampleFreq nA kA) * (sampleFreq nC kC - sampleFreq nB kB) -
    hetCorrection nC kC

noncomputable def f4Hat (nA nB nC nD : ℕ)
    (kA : Fin (nA + 1)) (kB : Fin (nB + 1)) (kC : Fin (nC + 1)) (kD : Fin (nD + 1)) : ℝ :=
  (sampleFreq nA kA - sampleFreq nB kB) * (sampleFreq nC kC - sampleFreq nD kD)

private lemma sum_mul_factor₂ {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, ∑ b : β, f a * g b) = (∑ a : α, f a) * (∑ b : β, g b) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_mul_factor₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a * g b * h c) =
    (∑ a : α, f a) * (∑ b : β, g b) * (∑ c : γ, h c) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_mul_factor₂]

private lemma sum_mul_factor₄ {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) (k : δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a * g b * h c * k d) =
    (∑ a : α, f a) * (∑ b : β, g b) * (∑ c : γ, h c) * (∑ d : δ, k d) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_mul_factor₃]

theorem f2Hat_unbiased {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) (pA pB : ℝ) :
    ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1),
      f2Hat nA nB kA kB * (binomProb nA kA pA * binomProb nB kB pB) =
    f2Pop pA pB := by
  have hsplit : ∀ (kA : Fin (nA + 1)) (kB : Fin (nB + 1)),
      f2Hat nA nB kA kB * (binomProb nA kA pA * binomProb nB kB pB) =
      ((sampleFreq nA kA ^ 2 - hetCorrection nA kA) * binomProb nA kA pA) *
          binomProb nB kB pB -
      2 * ((sampleFreq nA kA * binomProb nA kA pA) * (sampleFreq nB kB * binomProb nB kB pB)) +
      binomProb nA kA pA *
          ((sampleFreq nB kB ^ 2 - hetCorrection nB kB) * binomProb nB kB pB) := by
    intro kA kB
    unfold f2Hat
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [sum_binomProb_sampleFreq_sq_sub_het hnA, sum_binomProb_sampleFreq_sq_sub_het hnB,
    sum_binomProb_sampleFreq (by omega : 1 ≤ nA),
    sum_binomProb_sampleFreq (by omega : 1 ≤ nB), sum_binomProb]
  unfold f2Pop
  ring

theorem f3Hat_unbiased {nC nA nB : ℕ} (hnC : 2 ≤ nC) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (pC pA pB : ℝ) :
    ∑ kC : Fin (nC + 1), ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1),
      f3Hat nC nA nB kC kA kB *
        (binomProb nC kC pC * binomProb nA kA pA * binomProb nB kB pB) =
    f3Pop pC pA pB := by
  have hsplit : ∀ (kC : Fin (nC + 1)) (kA : Fin (nA + 1)) (kB : Fin (nB + 1)),
      f3Hat nC nA nB kC kA kB *
        (binomProb nC kC pC * binomProb nA kA pA * binomProb nB kB pB) =
      ((sampleFreq nC kC ^ 2 - hetCorrection nC kC) * binomProb nC kC pC) *
          binomProb nA kA pA * binomProb nB kB pB -
      (sampleFreq nC kC * binomProb nC kC pC) *
          (sampleFreq nA kA * binomProb nA kA pA) * binomProb nB kB pB -
      (sampleFreq nC kC * binomProb nC kC pC) *
          binomProb nA kA pA * (sampleFreq nB kB * binomProb nB kB pB) +
      binomProb nC kC pC *
          (sampleFreq nA kA * binomProb nA kA pA) * (sampleFreq nB kB * binomProb nB kB pB) := by
    intro kC kA kB
    unfold f3Hat
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃]
  simp_rw [sum_binomProb_sampleFreq_sq_sub_het hnC,
    sum_binomProb_sampleFreq (by omega : 1 ≤ nC),
    sum_binomProb_sampleFreq hnA, sum_binomProb_sampleFreq hnB, sum_binomProb]
  unfold f3Pop
  ring

theorem f4Hat_unbiased {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (pA pB pC pD : ℝ) :
    ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1), ∑ kC : Fin (nC + 1), ∑ kD : Fin (nD + 1),
      f4Hat nA nB nC nD kA kB kC kD *
        (binomProb nA kA pA * binomProb nB kB pB * binomProb nC kC pC * binomProb nD kD pD) =
    f4Pop pA pB pC pD := by
  have hsplit : ∀ (kA : Fin (nA + 1)) (kB : Fin (nB + 1))
      (kC : Fin (nC + 1)) (kD : Fin (nD + 1)),
      f4Hat nA nB nC nD kA kB kC kD *
        (binomProb nA kA pA * binomProb nB kB pB * binomProb nC kC pC * binomProb nD kD pD) =
      (sampleFreq nA kA * binomProb nA kA pA) * binomProb nB kB pB *
          (sampleFreq nC kC * binomProb nC kC pC) * binomProb nD kD pD -
      (sampleFreq nA kA * binomProb nA kA pA) * binomProb nB kB pB *
          binomProb nC kC pC * (sampleFreq nD kD * binomProb nD kD pD) -
      binomProb nA kA pA * (sampleFreq nB kB * binomProb nB kB pB) *
          (sampleFreq nC kC * binomProb nC kC pC) * binomProb nD kD pD +
      binomProb nA kA pA * (sampleFreq nB kB * binomProb nB kB pB) *
          binomProb nC kC pC * (sampleFreq nD kD * binomProb nD kD pD) := by
    intro kA kB kC kD
    unfold f4Hat
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_mul_factor₄, sum_mul_factor₄, sum_mul_factor₄, sum_mul_factor₄]
  rw [sum_binomProb_sampleFreq hnA, sum_binomProb_sampleFreq hnB,
    sum_binomProb_sampleFreq hnC, sum_binomProb_sampleFreq hnD,
    sum_binomProb, sum_binomProb, sum_binomProb, sum_binomProb]
  unfold f4Pop
  ring

end PattersonDefinitionsAndUnbiasedness

section AlgebraicIdentitiesAndTrees

theorem f2Pop_nonneg (pA pB : ℝ) : 0 ≤ f2Pop pA pB :=
  sq_nonneg (pA - pB)

theorem f2Pop_symm (pA pB : ℝ) : f2Pop pA pB = f2Pop pB pA := by
  unfold f2Pop
  ring

theorem f2Pop_self (p : ℝ) : f2Pop p p = 0 := by
  unfold f2Pop
  ring

theorem f3_eq_half_f2 (pC pA pB : ℝ) :
    f3Pop pC pA pB = (f2Pop pC pA + f2Pop pC pB - f2Pop pA pB) / 2 := by
  unfold f3Pop f2Pop
  ring

theorem f4_eq_half_f2 (pA pB pC pD : ℝ) :
    f4Pop pA pB pC pD = (f2Pop pA pD + f2Pop pB pC - f2Pop pA pC - f2Pop pB pD) / 2 := by
  unfold f4Pop f2Pop
  ring

theorem f4_swap_left (pA pB pC pD : ℝ) :
    f4Pop pB pA pC pD = -f4Pop pA pB pC pD := by
  unfold f4Pop
  ring

theorem f4_swap_right (pA pB pC pD : ℝ) :
    f4Pop pA pB pD pC = -f4Pop pA pB pC pD := by
  unfold f4Pop
  ring

theorem f4_swap_pairs (pA pB pC pD : ℝ) :
    f4Pop pC pD pA pB = f4Pop pA pB pC pD := by
  unfold f4Pop
  ring

theorem f4_cyclic_sum_zero (pA pB pC pD : ℝ) :
    f4Pop pA pB pC pD + f4Pop pA pC pD pB + f4Pop pA pD pB pC = 0 := by
  unfold f4Pop
  ring

inductive FourLeaf
  | A
  | B
  | C
  | D
  deriving DecidableEq, Repr

structure UnadmixedFourTree where
  vA : ℝ
  vB : ℝ
  vC : ℝ
  vD : ℝ
  vI : ℝ
  vA_nonneg : 0 ≤ vA
  vB_nonneg : 0 ≤ vB
  vC_nonneg : 0 ≤ vC
  vD_nonneg : 0 ≤ vD
  vI_nonneg : 0 ≤ vI

def treeF2 (T : UnadmixedFourTree) : FourLeaf → FourLeaf → ℝ
  | .A, .A => 0
  | .B, .B => 0
  | .C, .C => 0
  | .D, .D => 0
  | .A, .B | .B, .A => T.vA + T.vB
  | .C, .D | .D, .C => T.vC + T.vD
  | .A, .C | .C, .A => T.vA + T.vI + T.vC
  | .A, .D | .D, .A => T.vA + T.vI + T.vD
  | .B, .C | .C, .B => T.vB + T.vI + T.vC
  | .B, .D | .D, .B => T.vB + T.vI + T.vD

noncomputable def treeF3 (T : UnadmixedFourTree) (x y z : FourLeaf) : ℝ :=
  (treeF2 T x y + treeF2 T x z - treeF2 T y z) / 2

noncomputable def treeF4 (T : UnadmixedFourTree) (w x y z : FourLeaf) : ℝ :=
  (treeF2 T w z + treeF2 T x y - treeF2 T w y - treeF2 T x z) / 2

theorem f4_eq_zero_on_unadmixed_tree (T : UnadmixedFourTree) :
    treeF4 T .A .B .C .D = 0 := by
  unfold treeF4 treeF2
  ring

theorem f4_internal_branch_on_tree (T : UnadmixedFourTree) :
    treeF4 T .A .C .B .D = T.vI ∧ 0 ≤ treeF4 T .A .C .B .D := by
  have heq : treeF4 T .A .C .B .D = T.vI := by
    unfold treeF4 treeF2
    ring
  exact ⟨heq, heq ▸ T.vI_nonneg⟩

theorem f3_nonneg_on_unadmixed_tree (T : UnadmixedFourTree) (x y z : FourLeaf) :
    0 ≤ treeF3 T x y z := by
  cases x <;> cases y <;> cases z <;> unfold treeF3 treeF2 <;>
    linarith [T.vA_nonneg, T.vB_nonneg, T.vC_nonneg, T.vD_nonneg, T.vI_nonneg]

theorem expected_f4Pop_indep_branch_zero
    {ιA ιB ιC ιD ιI : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC] [Fintype ιD] [Fintype ιI]
    (QA : Law ιA) (QB : Law ιB) (QC : Law ιC) (QD : Law ιD) (QI : Law ιI)
    (δA : ιA → ℝ) (δB : ιB → ℝ) (δC : ιC → ℝ) (δD : ιD → ℝ) (δI : ιI → ℝ)
    (hA : rejection QA δA = 0) (hB : rejection QB δB = 0)
    (hC : rejection QC δC = 0) (hD : rejection QD δD = 0)
    (p0 : ℝ) :
    ∑ a : ιA, ∑ b : ιB, ∑ c : ιC, ∑ d : ιD, ∑ e : ιI,
      QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
        f4Pop (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d) = 0 := by
  have hsplit : ∀ a b c d e,
      QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
        f4Pop (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d) =
      ((QA.mass a * δA a) * QB.mass b * (QC.mass c * δC c) * QD.mass d -
       (QA.mass a * δA a) * QB.mass b * QC.mass c * (QD.mass d * δD d) -
       QA.mass a * (QB.mass b * δB b) * (QC.mass c * δC c) * QD.mass d +
       QA.mass a * (QB.mass b * δB b) * QC.mass c * (QD.mass d * δD d)) * QI.mass e := by
    intro a b c d e
    unfold f4Pop
    ring
  simp_rw [hsplit, ← Finset.mul_sum, QI.total, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_mul_factor₄, sum_mul_factor₄, sum_mul_factor₄, sum_mul_factor₄]
  change rejection QA δA * (∑ b, QB.mass b) * rejection QC δC * (∑ d, QD.mass d) -
    rejection QA δA * (∑ b, QB.mass b) * (∑ c, QC.mass c) * rejection QD δD -
    (∑ a, QA.mass a) * rejection QB δB * rejection QC δC * (∑ d, QD.mass d) +
    (∑ a, QA.mass a) * rejection QB δB * (∑ c, QC.mass c) * rejection QD δD = 0
  rw [hA, hB, hC, hD]
  ring

theorem expected_f4Pop_indep_branch_internal
    {ιA ιB ιC ιD ιI : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC] [Fintype ιD] [Fintype ιI]
    (QA : Law ιA) (QB : Law ιB) (QC : Law ιC) (QD : Law ιD) (QI : Law ιI)
    (δA : ιA → ℝ) (δB : ιB → ℝ) (δC : ιC → ℝ) (δD : ιD → ℝ) (δI : ιI → ℝ)
    (hA : rejection QA δA = 0) (hB : rejection QB δB = 0)
    (hC : rejection QC δC = 0) (hD : rejection QD δD = 0) (hI : rejection QI δI = 0)
    (p0 : ℝ) :
    (∑ a : ιA, ∑ b : ιB, ∑ c : ιC, ∑ d : ιD, ∑ e : ιI,
      QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
        f4Pop (p0 + δA a) (p0 + δI e + δC c) (p0 + δB b) (p0 + δI e + δD d)) =
      rejection QI (fun e => (δI e) ^ 2) ∧
    0 ≤ rejection QI (fun e => (δI e) ^ 2) := by
  have hnonneg : 0 ≤ rejection QI (fun e => (δI e) ^ 2) := by
    unfold rejection
    exact Finset.sum_nonneg fun e _ => mul_nonneg (QI.nonneg e) (sq_nonneg _)
  refine ⟨?_, hnonneg⟩
  have hinner : ∀ a b c d,
      ∑ e : ιI,
        QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
          f4Pop (p0 + δA a) (p0 + δI e + δC c) (p0 + δB b) (p0 + δI e + δD d) =
      QA.mass a * QB.mass b * QC.mass c * QD.mass d *
        ((δA a - δC c) * (δB b - δD d) + rejection QI (fun e => (δI e) ^ 2)) := by
    intro a b c d
    have hpt : ∀ e : ιI,
        QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
          f4Pop (p0 + δA a) (p0 + δI e + δC c) (p0 + δB b) (p0 + δI e + δD d) =
        QA.mass a * QB.mass b * QC.mass c * QD.mass d *
          (((δA a - δC c) * (δB b - δD d)) * QI.mass e -
           ((δA a - δC c) + (δB b - δD d)) * (QI.mass e * δI e) +
           QI.mass e * (δI e) ^ 2) := by
      intro e
      unfold f4Pop
      ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, QI.total]
    change QA.mass a * QB.mass b * QC.mass c * QD.mass d *
      ((δA a - δC c) * (δB b - δD d) * 1 -
       ((δA a - δC c) + (δB b - δD d)) * rejection QI δI +
       rejection QI (fun e => (δI e) ^ 2)) = _
    rw [hI]
    ring
  simp_rw [hinner]
  have hsplit : ∀ a b c d,
      QA.mass a * QB.mass b * QC.mass c * QD.mass d *
        ((δA a - δC c) * (δB b - δD d) + rejection QI (fun e => (δI e) ^ 2)) =
      (QA.mass a * δA a) * (QB.mass b * δB b) * QC.mass c * QD.mass d -
      (QA.mass a * δA a) * QB.mass b * QC.mass c * (QD.mass d * δD d) -
      QA.mass a * (QB.mass b * δB b) * (QC.mass c * δC c) * QD.mass d +
      QA.mass a * QB.mass b * (QC.mass c * δC c) * (QD.mass d * δD d) +
      rejection QI (fun e => (δI e) ^ 2) *
        (QA.mass a * QB.mass b * QC.mass c * QD.mass d) := by
    intro a b c d
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃]
  change rejection QA δA * rejection QB δB * (∑ c, QC.mass c) * (∑ d, QD.mass d) -
    rejection QA δA * (∑ b, QB.mass b) * (∑ c, QC.mass c) * rejection QD δD -
    (∑ a, QA.mass a) * rejection QB δB * rejection QC δC * (∑ d, QD.mass d) +
    (∑ a, QA.mass a) * (∑ b, QB.mass b) * rejection QC δC * rejection QD δD +
    rejection QI (fun e => (δI e) ^ 2) *
      ((∑ a, QA.mass a) * (∑ b, QB.mass b) * (∑ c, QC.mass c) * (∑ d, QD.mass d)) = _
  rw [hA, hB, hC, hD, QA.total, QB.total, QC.total, QD.total]
  ring

theorem expected_f3Pop_indep_branch
    {ιC ιA ιB : Type*} [Fintype ιC] [Fintype ιA] [Fintype ιB]
    (QC : Law ιC) (QA : Law ιA) (QB : Law ιB)
    (δC : ιC → ℝ) (δA : ιA → ℝ) (δB : ιB → ℝ)
    (hC : rejection QC δC = 0) (hA : rejection QA δA = 0) (hB : rejection QB δB = 0)
    (p0 : ℝ) :
    (∑ c : ιC, ∑ a : ιA, ∑ b : ιB,
      QC.mass c * QA.mass a * QB.mass b *
        f3Pop (p0 + δC c) (p0 + δA a) (p0 + δB b)) =
      rejection QC (fun c => (δC c) ^ 2) ∧
    0 ≤ rejection QC (fun c => (δC c) ^ 2) := by
  have hnonneg : 0 ≤ rejection QC (fun c => (δC c) ^ 2) := by
    unfold rejection
    exact Finset.sum_nonneg fun c _ => mul_nonneg (QC.nonneg c) (sq_nonneg _)
  refine ⟨?_, hnonneg⟩
  have hsplit : ∀ c a b,
      QC.mass c * QA.mass a * QB.mass b * f3Pop (p0 + δC c) (p0 + δA a) (p0 + δB b) =
      (QC.mass c * (δC c) ^ 2) * QA.mass a * QB.mass b -
      (QC.mass c * δC c) * (QA.mass a * δA a) * QB.mass b -
      (QC.mass c * δC c) * QA.mass a * (QB.mass b * δB b) +
      QC.mass c * (QA.mass a * δA a) * (QB.mass b * δB b) := by
    intro c a b
    unfold f3Pop
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃, sum_mul_factor₃]
  change rejection QC (fun c => (δC c) ^ 2) * (∑ a, QA.mass a) * (∑ b, QB.mass b) -
    rejection QC δC * rejection QA δA * (∑ b, QB.mass b) -
    rejection QC δC * (∑ a, QA.mass a) * rejection QB δB +
    (∑ c, QC.mass c) * rejection QA δA * rejection QB δB = _
  rw [hC, hA, hB, QA.total, QB.total, QC.total]
  ring

theorem expected_f4Pop_markovTree_zero
    {ιA ιB ιI ιC ιD : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιI] [Fintype ιC] [Fintype ιD]
    (QABI : Law (ιA × ιB × ιI))
    (KC : ιI → Law ιC) (KD : ιI → Law ιD)
    (pA : ιA → ℝ) (pB : ιB → ℝ) (pI : ιI → ℝ) (pC : ιC → ℝ) (pD : ιD → ℝ)
    (hC : ∀ e : ιI, rejection (KC e) pC = pI e)
    (hD : ∀ e : ιI, rejection (KD e) pD = pI e) :
    ∑ abi : ιA × ιB × ιI, ∑ c : ιC, ∑ d : ιD,
      QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
        f4Pop (pA abi.1) (pB abi.2.1) (pC c) (pD d) = 0 := by
  have hinner : ∀ abi : ιA × ιB × ιI,
      (∑ c : ιC, ∑ d : ιD,
        QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
          f4Pop (pA abi.1) (pB abi.2.1) (pC c) (pD d)) = 0 := by
    intro abi
    have hsplit : ∀ c d,
        QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
          f4Pop (pA abi.1) (pB abi.2.1) (pC c) (pD d) =
        QABI.mass abi * (pA abi.1 - pB abi.2.1) *
          (((KC abi.2.2).mass c * pC c) * (KD abi.2.2).mass d -
           (KC abi.2.2).mass c * ((KD abi.2.2).mass d * pD d)) := by
      intro c d
      unfold f4Pop
      ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_mul_factor₂]
    change QABI.mass abi * (pA abi.1 - pB abi.2.1) *
      (rejection (KC abi.2.2) pC * (∑ d, (KD abi.2.2).mass d) -
       (∑ c, (KC abi.2.2).mass c) * rejection (KD abi.2.2) pD) = 0
    rw [hC abi.2.2, hD abi.2.2, (KC abi.2.2).total, (KD abi.2.2).total]
    ring
  simp_rw [hinner, Finset.sum_const_zero]

end AlgebraicIdentitiesAndTrees

section AdmixtureF3AndDriftMasking

noncomputable def f3Admixed (α c f2AB : ℝ) : ℝ :=
  c - α * (1 - α) * f2AB

theorem f3_admixed_exact {ιAB ιC : Type*} [Fintype ιAB] [Fintype ιC]
    (QAB : Law ιAB) (QC : Law ιC)
    (pA' pB' : ιAB → ℝ) (δC : ιC → ℝ) (α c : ℝ)
    (hmean : rejection QC δC = 0)
    (hvar : rejection QC (fun k => (δC k) ^ 2) = c) :
    ∑ ab : ιAB, ∑ k : ιC,
      QAB.mass ab * QC.mass k *
        f3Pop (α * pA' ab + (1 - α) * pB' ab + δC k) (pA' ab) (pB' ab) =
    f3Admixed α c (rejection QAB (fun ab => f2Pop (pA' ab) (pB' ab))) := by
  have hsplit : ∀ ab k,
      QAB.mass ab * QC.mass k *
        f3Pop (α * pA' ab + (1 - α) * pB' ab + δC k) (pA' ab) (pB' ab) =
      QAB.mass ab * (QC.mass k * (δC k) ^ 2) -
      (α * (1 - α)) * ((QAB.mass ab * f2Pop (pA' ab) (pB' ab)) * QC.mass k) +
      (2 * α - 1) * ((QAB.mass ab * (pA' ab - pB' ab)) * (QC.mass k * δC k)) := by
    intro ab k
    unfold f3Pop f2Pop
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  change (∑ ab, QAB.mass ab) * rejection QC (fun k => (δC k) ^ 2) -
    α * (1 - α) * (rejection QAB (fun ab => f2Pop (pA' ab) (pB' ab)) * (∑ k, QC.mass k)) +
    (2 * α - 1) * ((∑ ab, QAB.mass ab * (pA' ab - pB' ab)) * rejection QC δC) = _
  rw [QAB.total, QC.total, hmean, hvar]
  unfold f3Admixed
  ring

theorem f3_neg_iff_drift_lt (α c f2AB : ℝ) :
    f3Admixed α c f2AB < 0 ↔ c < α * (1 - α) * f2AB := by
  unfold f3Admixed
  constructor <;> intro h <;> linarith

theorem f3_admixture_masked_by_drift :
    let α : ℝ := 1 / 2
    let f2AB : ℝ := 1 / 5
    let c : ℝ := 1 / 10
    0 < α ∧ α < 1 ∧ 0 < f2AB ∧ 0 < f3Admixed α c f2AB := by
  unfold f3Admixed
  norm_num

end AdmixtureF3AndDriftMasking

section F4RatioEstimator

noncomputable def f4Ratio (num den : ℝ) : ℝ :=
  num / den

theorem f4Pop_admixed_linear (pA pO pB pC α : ℝ) :
    f4Pop pA pO (α * pB + (1 - α) * pC) pC = α * f4Pop pA pO pB pC := by
  unfold f4Pop
  ring

theorem f4Ratio_eq_alpha {pA pO pB pC α : ℝ} (hden : f4Pop pA pO pB pC ≠ 0) :
    f4Ratio (f4Pop pA pO (α * pB + (1 - α) * pC) pC) (f4Pop pA pO pB pC) = α := by
  unfold f4Ratio
  rw [f4Pop_admixed_linear, mul_div_cancel_right₀ _ hden]

theorem expected_f4Pop_admixed_drift {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (Q : Law ι) (QX : Law ιX)
    (pA pO pB pC : ι → ℝ) (δX : ιX → ℝ) (α : ℝ)
    (hmean : rejection QX δX = 0) :
    ∑ ω : ι, ∑ k : ιX,
      Q.mass ω * QX.mass k *
        f4Pop (pA ω) (pO ω) (α * pB ω + (1 - α) * pC ω + δX k) (pC ω) =
    α * rejection Q (fun ω => f4Pop (pA ω) (pO ω) (pB ω) (pC ω)) := by
  have hsplit : ∀ ω k,
      Q.mass ω * QX.mass k *
        f4Pop (pA ω) (pO ω) (α * pB ω + (1 - α) * pC ω + δX k) (pC ω) =
      α * ((Q.mass ω * f4Pop (pA ω) (pO ω) (pB ω) (pC ω)) * QX.mass k) +
      (Q.mass ω * (pA ω - pO ω)) * (QX.mass k * δX k) := by
    intro ω k
    unfold f4Pop
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change α * (rejection Q (fun ω => f4Pop (pA ω) (pO ω) (pB ω) (pC ω)) * (∑ k, QX.mass k)) +
    (∑ ω, Q.mass ω * (pA ω - pO ω)) * rejection QX δX = _
  rw [QX.total, hmean]
  ring

theorem f4Ratio_expected_eq_alpha {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (Q : Law ι) (QX : Law ιX)
    (pA pO pB pC : ι → ℝ) (δX : ιX → ℝ) (α : ℝ)
    (hmean : rejection QX δX = 0)
    (hden : rejection Q (fun ω => f4Pop (pA ω) (pO ω) (pB ω) (pC ω)) ≠ 0) :
    f4Ratio
      (∑ ω : ι, ∑ k : ιX,
        Q.mass ω * QX.mass k *
          f4Pop (pA ω) (pO ω) (α * pB ω + (1 - α) * pC ω + δX k) (pC ω))
      (rejection Q (fun ω => f4Pop (pA ω) (pO ω) (pB ω) (pC ω))) = α := by
  unfold f4Ratio
  rw [expected_f4Pop_admixed_drift Q QX pA pO pB pC δX α hmean,
    mul_div_cancel_right₀ _ hden]

end F4RatioEstimator

section BettingAndBallConfidenceSet

abbrev FourPopObs (nA nB nC nD : ℕ) :=
  Fin (nA + 1) × Fin (nB + 1) × Fin (nC + 1) × Fin (nD + 1)

noncomputable def f4Score (nA nB nC nD : ℕ) (obs : FourPopObs nA nB nC nD) : ℝ :=
  f4Hat nA nB nC nD obs.1 obs.2.1 obs.2.2.1 obs.2.2.2

theorem abs_f4Score_le_one {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (obs : FourPopObs nA nB nC nD) :
    |f4Score nA nB nC nD obs| ≤ 1 := by
  unfold f4Score f4Hat
  have hA := sampleFreq_mem_unit hnA obs.1
  have hB := sampleFreq_mem_unit hnB obs.2.1
  have hC := sampleFreq_mem_unit hnC obs.2.2.1
  have hD := sampleFreq_mem_unit hnD obs.2.2.2
  have hAB : |sampleFreq nA obs.1 - sampleFreq nB obs.2.1| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hCD : |sampleFreq nC obs.2.2.1 - sampleFreq nD obs.2.2.2| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul]
  calc
    |sampleFreq nA obs.1 - sampleFreq nB obs.2.1| *
        |sampleFreq nC obs.2.2.1 - sampleFreq nD obs.2.2.2|
      ≤ 1 * 1 := mul_le_mul hAB hCD (abs_nonneg _) (by norm_num)
    _ = 1 := mul_one 1

noncomputable def fourPopBinomLaw (nA nB nC nD : ℕ) (pA pB pC pD : ℝ)
    (hpA : 0 ≤ pA ∧ pA ≤ 1) (hpB : 0 ≤ pB ∧ pB ≤ 1)
    (hpC : 0 ≤ pC ∧ pC ≤ 1) (hpD : 0 ≤ pD ∧ pD ≤ 1) :
    Law (FourPopObs nA nB nC nD) where
  mass obs :=
    binomProb nA obs.1.1 pA * binomProb nB obs.2.1.1 pB *
      binomProb nC obs.2.2.1.1 pC * binomProb nD obs.2.2.2.1 pD
  nonneg obs := by
    have hA := binomProb_nonneg (n := nA) (i := obs.1.1) hpA.1 hpA.2
    have hB := binomProb_nonneg (n := nB) (i := obs.2.1.1) hpB.1 hpB.2
    have hC := binomProb_nonneg (n := nC) (i := obs.2.2.1.1) hpC.1 hpC.2
    have hD := binomProb_nonneg (n := nD) (i := obs.2.2.2.1) hpD.1 hpD.2
    positivity
  total := by
    simp_rw [Fintype.sum_prod_type]
    rw [sum_mul_factor₄, sum_binomProb, sum_binomProb, sum_binomProb, sum_binomProb]
    ring

theorem rejection_fourPopBinomLaw {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (pA pB pC pD : ℝ)
    (hpA : 0 ≤ pA ∧ pA ≤ 1) (hpB : 0 ≤ pB ∧ pB ≤ 1)
    (hpC : 0 ≤ pC ∧ pC ≤ 1) (hpD : 0 ≤ pD ∧ pD ≤ 1) :
    rejection (fourPopBinomLaw nA nB nC nD pA pB pC pD hpA hpB hpC hpD)
      (f4Score nA nB nC nD) = f4Pop pA pB pC pD := by
  unfold rejection fourPopBinomLaw f4Score
  simp_rw [Fintype.sum_prod_type]
  have hcomm :
      (∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1), ∑ kC : Fin (nC + 1), ∑ kD : Fin (nD + 1),
        binomProb nA kA pA * binomProb nB kB pB * binomProb nC kC pC * binomProb nD kD pD *
          f4Hat nA nB nC nD kA kB kC kD) =
      ∑ kA : Fin (nA + 1), ∑ kB : Fin (nB + 1), ∑ kC : Fin (nC + 1), ∑ kD : Fin (nD + 1),
        f4Hat nA nB nC nD kA kB kC kD *
          (binomProb nA kA pA * binomProb nB kB pB * binomProb nC kC pC * binomProb nD kD pD) := by
    refine Finset.sum_congr rfl fun kA _ => Finset.sum_congr rfl fun kB _ =>
      Finset.sum_congr rfl fun kC _ => Finset.sum_congr rfl fun kD _ => mul_comm _ _
  rw [hcomm]
  exact f4Hat_unbiased hnA hnB hnC hnD pA pB pC pD

private lemma sum_comm₅ {α β₁ β₂ β₃ β₄ β₅ : Type*}
    [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄] [Fintype β₅]
    (f : α → β₁ → β₂ → β₃ → β₄ → β₅ → ℝ) :
    (∑ x : α, ∑ a : β₁, ∑ b : β₂, ∑ c : β₃, ∑ d : β₄, ∑ e : β₅, f x a b c d e) =
    ∑ a : β₁, ∑ b : β₂, ∑ c : β₃, ∑ d : β₄, ∑ e : β₅, ∑ x : α, f x a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

noncomputable def indepBranchFourPopLaw
    {ιA ιB ιC ιD ιI : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC] [Fintype ιD] [Fintype ιI]
    (nA nB nC nD : ℕ)
    (QA : Law ιA) (QB : Law ιB) (QC : Law ιC) (QD : Law ιD) (QI : Law ιI)
    (δA : ιA → ℝ) (δB : ιB → ℝ) (δC : ιC → ℝ) (δD : ιD → ℝ) (δI : ιI → ℝ) (p0 : ℝ)
    (hpA : ∀ a, 0 ≤ p0 + δA a ∧ p0 + δA a ≤ 1)
    (hpB : ∀ b, 0 ≤ p0 + δB b ∧ p0 + δB b ≤ 1)
    (hpC : ∀ c e, 0 ≤ p0 + δI e + δC c ∧ p0 + δI e + δC c ≤ 1)
    (hpD : ∀ d e, 0 ≤ p0 + δI e + δD d ∧ p0 + δI e + δD d ≤ 1) :
    Law (FourPopObs nA nB nC nD) where
  mass obs :=
    ∑ a : ιA, ∑ b : ιB, ∑ c : ιC, ∑ d : ιD, ∑ e : ιI,
      QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
        (fourPopBinomLaw nA nB nC nD
          (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d)
          (hpA a) (hpB b) (hpC c e) (hpD d e)).mass obs
  nonneg obs := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
      Finset.sum_nonneg fun e _ => ?_
    have hA := QA.nonneg a
    have hB := QB.nonneg b
    have hC := QC.nonneg c
    have hD := QD.nonneg d
    have hI := QI.nonneg e
    have hM := (fourPopBinomLaw nA nB nC nD
      (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d)
      (hpA a) (hpB b) (hpC c e) (hpD d e)).nonneg obs
    positivity
  total := by
    rw [sum_comm₅]
    have hinner : ∀ a b c d e,
        (∑ obs : FourPopObs nA nB nC nD,
          QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
            (fourPopBinomLaw nA nB nC nD
              (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d)
              (hpA a) (hpB b) (hpC c e) (hpD d e)).mass obs) =
        QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e := by
      intro a b c d e
      rw [← Finset.mul_sum, (fourPopBinomLaw _ _ _ _ _ _ _ _ _ _ _ _).total, mul_one]
    simp_rw [hinner, ← Finset.mul_sum, QI.total, mul_one]
    rw [sum_mul_factor₄, QA.total, QB.total, QC.total, QD.total]
    ring

theorem rejection_indepBranchFourPopLaw_eq_zero
    {ιA ιB ιC ιD ιI : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC] [Fintype ιD] [Fintype ιI]
    {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (QA : Law ιA) (QB : Law ιB) (QC : Law ιC) (QD : Law ιD) (QI : Law ιI)
    (δA : ιA → ℝ) (δB : ιB → ℝ) (δC : ιC → ℝ) (δD : ιD → ℝ) (δI : ιI → ℝ) (p0 : ℝ)
    (hpA : ∀ a, 0 ≤ p0 + δA a ∧ p0 + δA a ≤ 1)
    (hpB : ∀ b, 0 ≤ p0 + δB b ∧ p0 + δB b ≤ 1)
    (hpC : ∀ c e, 0 ≤ p0 + δI e + δC c ∧ p0 + δI e + δC c ≤ 1)
    (hpD : ∀ d e, 0 ≤ p0 + δI e + δD d ∧ p0 + δI e + δD d ≤ 1)
    (hA : rejection QA δA = 0) (hB : rejection QB δB = 0)
    (hC : rejection QC δC = 0) (hD : rejection QD δD = 0) :
    rejection
      (indepBranchFourPopLaw nA nB nC nD QA QB QC QD QI δA δB δC δD δI p0
        hpA hpB hpC hpD)
      (f4Score nA nB nC nD) = 0 := by
  unfold rejection indepBranchFourPopLaw
  simp_rw [Finset.sum_mul]
  rw [sum_comm₅]
  have hinner : ∀ a b c d e,
      (∑ obs : FourPopObs nA nB nC nD,
        QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
          (fourPopBinomLaw nA nB nC nD
            (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d)
            (hpA a) (hpB b) (hpC c e) (hpD d e)).mass obs *
          f4Score nA nB nC nD obs) =
      QA.mass a * QB.mass b * QC.mass c * QD.mass d * QI.mass e *
        f4Pop (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d) := by
    intro a b c d e
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    change QA.mass a * (QB.mass b * (QC.mass c * (QD.mass d * (QI.mass e *
      rejection (fourPopBinomLaw nA nB nC nD
        (p0 + δA a) (p0 + δB b) (p0 + δI e + δC c) (p0 + δI e + δD d)
        (hpA a) (hpB b) (hpC c e) (hpD d e)) (f4Score nA nB nC nD))))) = _
    rw [rejection_fourPopBinomLaw hnA hnB hnC hnD]
  simp_rw [hinner]
  exact expected_f4Pop_indep_branch_zero QA QB QC QD QI δA δB δC δD δI hA hB hC hD p0

private lemma sum_comm₃ {α β₁ β₂ β₃ : Type*}
    [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (f : α → β₁ → β₂ → β₃ → ℝ) :
    (∑ x : α, ∑ a : β₁, ∑ b : β₂, ∑ c : β₃, f x a b c) =
    ∑ a : β₁, ∑ b : β₂, ∑ c : β₃, ∑ x : α, f x a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

noncomputable def markovTreeFourPopLaw
    {ιA ιB ιI ιC ιD : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιI] [Fintype ιC] [Fintype ιD]
    (nA nB nC nD : ℕ)
    (QABI : Law (ιA × ιB × ιI))
    (KC : ιI → Law ιC) (KD : ιI → Law ιD)
    (pA : ιA → ℝ) (pB : ιB → ℝ) (pC : ιC → ℝ) (pD : ιD → ℝ)
    (hpA : ∀ a, 0 ≤ pA a ∧ pA a ≤ 1)
    (hpB : ∀ b, 0 ≤ pB b ∧ pB b ≤ 1)
    (hpC : ∀ c, 0 ≤ pC c ∧ pC c ≤ 1)
    (hpD : ∀ d, 0 ≤ pD d ∧ pD d ≤ 1) :
    Law (FourPopObs nA nB nC nD) where
  mass obs :=
    ∑ abi : ιA × ιB × ιI, ∑ c : ιC, ∑ d : ιD,
      QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
        (fourPopBinomLaw nA nB nC nD
          (pA abi.1) (pB abi.2.1) (pC c) (pD d)
          (hpA abi.1) (hpB abi.2.1) (hpC c) (hpD d)).mass obs
  nonneg obs := by
    refine Finset.sum_nonneg fun abi _ => Finset.sum_nonneg fun c _ =>
      Finset.sum_nonneg fun d _ => ?_
    have hABI := QABI.nonneg abi
    have hC := (KC abi.2.2).nonneg c
    have hD := (KD abi.2.2).nonneg d
    have hM := (fourPopBinomLaw nA nB nC nD
      (pA abi.1) (pB abi.2.1) (pC c) (pD d)
      (hpA abi.1) (hpB abi.2.1) (hpC c) (hpD d)).nonneg obs
    positivity
  total := by
    rw [sum_comm₃]
    have hinner : ∀ abi c d,
        (∑ obs : FourPopObs nA nB nC nD,
          QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
            (fourPopBinomLaw nA nB nC nD
              (pA abi.1) (pB abi.2.1) (pC c) (pD d)
              (hpA abi.1) (hpB abi.2.1) (hpC c) (hpD d)).mass obs) =
        QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d := by
      intro abi c d
      rw [← Finset.mul_sum, (fourPopBinomLaw _ _ _ _ _ _ _ _ _ _ _ _).total, mul_one]
    simp_rw [hinner]
    have hsumD : ∀ abi c,
        (∑ d : ιD, QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d) =
        QABI.mass abi * (KC abi.2.2).mass c := by
      intro abi c
      rw [← Finset.mul_sum, (KD abi.2.2).total, mul_one]
    simp_rw [hsumD]
    have hsumC : ∀ abi,
        (∑ c : ιC, QABI.mass abi * (KC abi.2.2).mass c) = QABI.mass abi := by
      intro abi
      rw [← Finset.mul_sum, (KC abi.2.2).total, mul_one]
    simp_rw [hsumC]
    exact QABI.total

theorem rejection_markovTreeFourPopLaw_eq_zero
    {ιA ιB ιI ιC ιD : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιI] [Fintype ιC] [Fintype ιD]
    {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (QABI : Law (ιA × ιB × ιI))
    (KC : ιI → Law ιC) (KD : ιI → Law ιD)
    (pA : ιA → ℝ) (pB : ιB → ℝ) (pI : ιI → ℝ) (pC : ιC → ℝ) (pD : ιD → ℝ)
    (hpA : ∀ a, 0 ≤ pA a ∧ pA a ≤ 1)
    (hpB : ∀ b, 0 ≤ pB b ∧ pB b ≤ 1)
    (hpC : ∀ c, 0 ≤ pC c ∧ pC c ≤ 1)
    (hpD : ∀ d, 0 ≤ pD d ∧ pD d ≤ 1)
    (hC : ∀ e : ιI, rejection (KC e) pC = pI e)
    (hD : ∀ e : ιI, rejection (KD e) pD = pI e) :
    rejection
      (markovTreeFourPopLaw nA nB nC nD QABI KC KD pA pB pC pD hpA hpB hpC hpD)
      (f4Score nA nB nC nD) = 0 := by
  unfold rejection markovTreeFourPopLaw
  simp_rw [Finset.sum_mul]
  rw [sum_comm₃]
  have hinner : ∀ abi c d,
      (∑ obs : FourPopObs nA nB nC nD,
        QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
          (fourPopBinomLaw nA nB nC nD
            (pA abi.1) (pB abi.2.1) (pC c) (pD d)
            (hpA abi.1) (hpB abi.2.1) (hpC c) (hpD d)).mass obs *
          f4Score nA nB nC nD obs) =
      QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d *
        f4Pop (pA abi.1) (pB abi.2.1) (pC c) (pD d) := by
    intro abi c d
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    change QABI.mass abi * ((KC abi.2.2).mass c * ((KD abi.2.2).mass d *
      rejection (fourPopBinomLaw nA nB nC nD
        (pA abi.1) (pB abi.2.1) (pC c) (pD d)
        (hpA abi.1) (hpB abi.2.1) (hpC c) (hpD d)) (f4Score nA nB nC nD))) = _
    rw [rejection_fourPopBinomLaw hnA hnB hnC hnD]
  simp_rw [hinner]
  exact expected_f4Pop_markovTree_zero QABI KC KD pA pB pI pC pD hC hD

noncomputable def f4BettingProcess (nA nB nC nD : ℕ) (lam : ℝ) :
    ℕ → (ℕ → FourPopObs nA nB nC nD) → ℝ :=
  bettingProcess (f4Score nA nB nC nD) lam

noncomputable def f4BettingTestSupermartingale {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (Q : Law (FourPopObs nA nB nC nD))
    (hnull : rejection Q (f4Score nA nB nC nD) = 0)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration (FourPopObs nA nB nC nD))
      (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (f4Score nA nB nC nD) lam
    (fun obs => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_f4Score_le_one hnA hnB hnC hnD obs))
    (by rw [hnull, mul_zero])

noncomputable def f4BettingFiniteEValue {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (Q : Law (FourPopObs nA nB nC nD))
    (hnull : rejection Q (f4Score nA nB nC nD) = 0)
    {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (f4Score nA nB nC nD) lam L
    (fun obs => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_f4Score_le_one hnA hnB hnC hnD obs))
    (by rw [hnull, mul_zero])

theorem f4Betting_composite_null_valid {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (Q : Law (FourPopObs nA nB nC nD))
    (hnull : rejection Q (f4Score nA nB nC nD) = 0)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ f4BettingProcess nA nB nC nD lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → FourPopObs nA nB nC nD) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ f4BettingProcess nA nB nC nD lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (f4Score nA nB nC nD) lam L) = 1) := by
  let M := f4BettingTestSupermartingale hnA hnB hnC hnD Q hnull hlam
  exact ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα,
    fun L => bettingProcess_finite_expect_eq_one Q (f4Score nA nB nC nD) lam L hnull⟩

theorem f4Betting_unadmixed_tree_null_valid
    {ιA ιB ιC ιD ιI : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC] [Fintype ιD] [Fintype ιI]
    {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (QA : Law ιA) (QB : Law ιB) (QC : Law ιC) (QD : Law ιD) (QI : Law ιI)
    (δA : ιA → ℝ) (δB : ιB → ℝ) (δC : ιC → ℝ) (δD : ιD → ℝ) (δI : ιI → ℝ) (p0 : ℝ)
    (hpA : ∀ a, 0 ≤ p0 + δA a ∧ p0 + δA a ≤ 1)
    (hpB : ∀ b, 0 ≤ p0 + δB b ∧ p0 + δB b ≤ 1)
    (hpC : ∀ c e, 0 ≤ p0 + δI e + δC c ∧ p0 + δI e + δC c ≤ 1)
    (hpD : ∀ d e, 0 ≤ p0 + δI e + δD d ∧ p0 + δI e + δD d ≤ 1)
    (hA : rejection QA δA = 0) (hB : rejection QB δB = 0)
    (hC : rejection QC δC = 0) (hD : rejection QD δD = 0)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := indepBranchFourPopLaw nA nB nC nD QA QB QC QD QI δA δB δC δD δI p0
      hpA hpB hpC hpD
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ f4BettingProcess nA nB nC nD lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → FourPopObs nA nB nC nD) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ f4BettingProcess nA nB nC nD lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (f4Score nA nB nC nD) lam L) = 1) :=
  f4Betting_composite_null_valid hnA hnB hnC hnD _
    (rejection_indepBranchFourPopLaw_eq_zero hnA hnB hnC hnD
      QA QB QC QD QI δA δB δC δD δI p0 hpA hpB hpC hpD hA hB hC hD)
    hlam

theorem f4Betting_markovTree_null_valid
    {ιA ιB ιI ιC ιD : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιI] [Fintype ιC] [Fintype ιD]
    {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (QABI : Law (ιA × ιB × ιI))
    (KC : ιI → Law ιC) (KD : ιI → Law ιD)
    (pA : ιA → ℝ) (pB : ιB → ℝ) (pI : ιI → ℝ) (pC : ιC → ℝ) (pD : ιD → ℝ)
    (hpA : ∀ a, 0 ≤ pA a ∧ pA a ≤ 1)
    (hpB : ∀ b, 0 ≤ pB b ∧ pB b ≤ 1)
    (hpC : ∀ c, 0 ≤ pC c ∧ pC c ≤ 1)
    (hpD : ∀ d, 0 ≤ pD d ∧ pD d ≤ 1)
    (hC : ∀ e : ιI, rejection (KC e) pC = pI e)
    (hD : ∀ e : ιI, rejection (KD e) pD = pI e)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := markovTreeFourPopLaw nA nB nC nD QABI KC KD pA pB pC pD hpA hpB hpC hpD
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ f4BettingProcess nA nB nC nD lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → FourPopObs nA nB nC nD) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ f4BettingProcess nA nB nC nD lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (f4Score nA nB nC nD) lam L) = 1) :=
  f4Betting_composite_null_valid hnA hnB hnC hnD _
    (rejection_markovTreeFourPopLaw_eq_zero hnA hnB hnC hnD
      QABI KC KD pA pB pI pC pD hpA hpB hpC hpD hC hD)
    hlam

theorem f4Betting_pos_log_growth {nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (Q : Law (FourPopObs nA nB nC nD))
    (hμ : rejection Q (f4Score nA nB nC nD) ≠ 0) :
    let μ := rejection Q (f4Score nA nB nC nD)
    let lam := μ / 2
    |lam| ≤ 1 ∧
    (∀ obs, 0 < 1 + lam * f4Score nA nB nC nD obs) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun obs => Real.log (1 + lam * f4Score nA nB nC nD obs)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (f4Score nA nB nC nD) lam L ω)) := by
  intro μ lam
  have hZ : ∀ obs, |f4Score nA nB nC nD obs| ≤ 1 :=
    abs_f4Score_le_one hnA hnB hnC hnD
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ
  have hlam : |lam| ≤ 1 := by
    have hμ_abs : |μ| ≤ 1 := abs_rejection_le_one Q hZ
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hlam, fun obs => (hkelly.1 obs).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def f4ScoreRat (nA nB nC nD kA kB kC kD : ℕ) : ℚ :=
  ((kA : ℚ) / (nA : ℚ) - (kB : ℚ) / (nB : ℚ)) *
    ((kC : ℚ) / (nC : ℚ) - (kD : ℚ) / (nD : ℚ))

theorem f4ScoreRat_cast (nA nB nC nD : ℕ) (obs : FourPopObs nA nB nC nD) :
    (f4ScoreRat nA nB nC nD obs.1.1 obs.2.1.1 obs.2.2.1.1 obs.2.2.2.1 : ℝ) =
    f4Score nA nB nC nD obs := by
  unfold f4ScoreRat f4Score f4Hat sampleFreq
  push_cast
  rfl

def evalF4BettingRat (lam : ℚ) (scores : List ℚ) : RatInterval :=
  evalBettingWealthRat (scores.map fun z => (lam, RatInterval.point z))

theorem evalF4BettingRat_mem (lam : ℚ) (scores : List ℚ) :
    (evalF4BettingRat lam scores).containsReal
      (scores.map fun (z : ℚ) => 1 + (lam : ℝ) * (z : ℝ)).prod := by
  unfold evalF4BettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (scores.map fun z => (lam, RatInterval.point z))
        (scores.map fun (z : ℚ) => (z : ℝ)) =
      scores.map fun (z : ℚ) => 1 + (lam : ℝ) * (z : ℝ) := by
    induction scores with
    | nil => rfl
    | cons z rest ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction scores with
  | nil => exact List.Forall₂.nil
  | cons z rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalF4BettingRat_ofFn_mem {L nA nB nC nD : ℕ} (lam : ℚ)
    (obs : Fin L → FourPopObs nA nB nC nD) :
    (evalF4BettingRat lam
      (List.ofFn fun t => f4ScoreRat nA nB nC nD
        (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)).containsReal
      (bettingFiniteVal (f4Score nA nB nC nD) (lam : ℝ) L obs) := by
  unfold evalF4BettingRat bettingFiniteVal
  rw [List.map_ofFn]
  refine evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point
      (f4ScoreRat nA nB nC nD (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)))
    (fun t => f4Score nA nB nC nD (obs t))
    (fun t => ?_)
  rw [← f4ScoreRat_cast nA nB nC nD (obs t)]
  exact RatInterval.point_mem _

theorem f4Betting_computable_ball_confidence_set_sound {L nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (P : Law (Fin L → FourPopObs nA nB nC nD))
    (Q : Law (FourPopObs nA nB nC nD))
    (hnull : rejection Q (f4Score nA nB nC nD) = 0)
    {lam : ℚ} (hlam : |lam| ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalF4BettingRat lam
          (List.ofFn fun t => f4ScoreRat nA nB nC nD
            (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalF4BettingRat lam
          (List.ofFn fun t => f4ScoreRat nA nB nC nD
            (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)) = true) ≤ (α : ℝ) := by
  have hlamR : |(lam : ℝ)| ≤ 1 := by exact_mod_cast hlam
  let E := f4BettingFiniteEValue hnA hnB hnC hnD Q hnull hlamR L
  exact computable_ball_confidence_set_sound
    (Θ := Unit)
    (fun _ => E.val)
    (fun _ obs => evalF4BettingRat lam
      (List.ofFn fun t => f4ScoreRat nA nB nC nD
        (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1))
    P (iid Q L) (θ := ())
    (fun obs => evalF4BettingRat_ofFn_mem lam obs)
    E.nonneg E.expect_le_one hα hTV

theorem f4Betting_unadmixed_tree_ball_confidence_set_sound
    {ιA ιB ιC ιD ιI : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC] [Fintype ιD] [Fintype ιI]
    {L nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (QA : Law ιA) (QB : Law ιB) (QC : Law ιC) (QD : Law ιD) (QI : Law ιI)
    (δA : ιA → ℝ) (δB : ιB → ℝ) (δC : ιC → ℝ) (δD : ιD → ℝ) (δI : ιI → ℝ) (p0 : ℝ)
    (hpA : ∀ a, 0 ≤ p0 + δA a ∧ p0 + δA a ≤ 1)
    (hpB : ∀ b, 0 ≤ p0 + δB b ∧ p0 + δB b ≤ 1)
    (hpC : ∀ c e, 0 ≤ p0 + δI e + δC c ∧ p0 + δI e + δC c ≤ 1)
    (hpD : ∀ d e, 0 ≤ p0 + δI e + δD d ∧ p0 + δI e + δD d ≤ 1)
    (hA : rejection QA δA = 0) (hB : rejection QB δB = 0)
    (hC : rejection QC δC = 0) (hD : rejection QD δD = 0)
    (P : Law (Fin L → FourPopObs nA nB nC nD))
    {lam : ℚ} (hlam : |lam| ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P
      (iid (indepBranchFourPopLaw nA nB nC nD QA QB QC QD QI δA δB δC δD δI p0
        hpA hpB hpC hpD) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalF4BettingRat lam
          (List.ofFn fun t => f4ScoreRat nA nB nC nD
            (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalF4BettingRat lam
          (List.ofFn fun t => f4ScoreRat nA nB nC nD
            (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)) = true) ≤ (α : ℝ) :=
  f4Betting_computable_ball_confidence_set_sound hnA hnB hnC hnD P _
    (rejection_indepBranchFourPopLaw_eq_zero hnA hnB hnC hnD
      QA QB QC QD QI δA δB δC δD δI p0 hpA hpB hpC hpD hA hB hC hD)
    hlam hα hTV

theorem f4Betting_markovTree_ball_confidence_set_sound
    {ιA ιB ιI ιC ιD : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιI] [Fintype ιC] [Fintype ιD]
    {L nA nB nC nD : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC) (hnD : 1 ≤ nD)
    (QABI : Law (ιA × ιB × ιI))
    (KC : ιI → Law ιC) (KD : ιI → Law ιD)
    (pA : ιA → ℝ) (pB : ιB → ℝ) (pI : ιI → ℝ) (pC : ιC → ℝ) (pD : ιD → ℝ)
    (hpA : ∀ a, 0 ≤ pA a ∧ pA a ≤ 1)
    (hpB : ∀ b, 0 ≤ pB b ∧ pB b ≤ 1)
    (hpC : ∀ c, 0 ≤ pC c ∧ pC c ≤ 1)
    (hpD : ∀ d, 0 ≤ pD d ∧ pD d ≤ 1)
    (hC : ∀ e : ιI, rejection (KC e) pC = pI e)
    (hD : ∀ e : ιI, rejection (KD e) pD = pI e)
    (P : Law (Fin L → FourPopObs nA nB nC nD))
    {lam : ℚ} (hlam : |lam| ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P
      (iid (markovTreeFourPopLaw nA nB nC nD QABI KC KD pA pB pC pD hpA hpB hpC hpD) L) ≤
      (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalF4BettingRat lam
          (List.ofFn fun t => f4ScoreRat nA nB nC nD
            (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalF4BettingRat lam
          (List.ofFn fun t => f4ScoreRat nA nB nC nD
            (obs t).1.1 (obs t).2.1.1 (obs t).2.2.1.1 (obs t).2.2.2.1)) = true) ≤ (α : ℝ) :=
  f4Betting_computable_ball_confidence_set_sound hnA hnB hnC hnD P _
    (rejection_markovTreeFourPopLaw_eq_zero hnA hnB hnC hnD
      QABI KC KD pA pB pI pC pD hpA hpB hpC hpD hC hD)
    hlam hα hTV

theorem markovTree_fixation_nondegenerate_witness :
    ∃ (QABI : Law (Fin 2 × Fin 2 × Fin 3))
      (KC KD : Fin 3 → Law (Fin 2))
      (pA pB pC pD : Fin 2 → ℝ) (pI : Fin 3 → ℝ)
      (hpA : ∀ a, 0 ≤ pA a ∧ pA a ≤ 1)
      (hpB : ∀ b, 0 ≤ pB b ∧ pB b ≤ 1)
      (hpC : ∀ c, 0 ≤ pC c ∧ pC c ≤ 1)
      (hpD : ∀ d, 0 ≤ pD d ∧ pD d ≤ 1),
      (∀ e : Fin 3, rejection (KC e) pC = pI e) ∧
      (∀ e : Fin 3, rejection (KD e) pD = pI e) ∧
      (pI 0 = 0 ∧ pI 1 = 1 / 2 ∧ pI 2 = 1) ∧
      (∀ e : Fin 3, 0 < ∑ a : Fin 2, ∑ b : Fin 2, QABI.mass (a, b, e)) ∧
      (∀ c : Fin 2, 0 < (KC 0).mass c → pC c = 0) ∧
      (∀ c : Fin 2, 0 < (KC 2).mass c → pC c = 1) ∧
      (∀ d : Fin 2, 0 < (KD 0).mass d → pD d = 0) ∧
      (∀ d : Fin 2, 0 < (KD 2).mass d → pD d = 1) ∧
      (0 < ∑ abi : Fin 2 × Fin 2 × Fin 3, ∑ c : Fin 2,
        QABI.mass abi * (KC abi.2.2).mass c * (pC c - pI abi.2.2) ^ 2) ∧
      (0 < ∑ abi : Fin 2 × Fin 2 × Fin 3, ∑ d : Fin 2,
        QABI.mass abi * (KD abi.2.2).mass d * (pD d - pI abi.2.2) ^ 2) ∧
      (∃ abi : Fin 2 × Fin 2 × Fin 3, ∃ c d : Fin 2,
        0 < QABI.mass abi * (KC abi.2.2).mass c * (KD abi.2.2).mass d ∧
        pC c ≠ pI abi.2.2 ∧ pD d ≠ pI abi.2.2 ∧
        f4Pop (pA abi.1) (pB abi.2.1) (pC c) (pD d) ≠ 0) ∧
      (∀ {nA nB nC nD : ℕ}, 1 ≤ nA → 1 ≤ nB → 1 ≤ nC → 1 ≤ nD →
        rejection
          (markovTreeFourPopLaw nA nB nC nD QABI KC KD pA pB pC pD hpA hpB hpC hpD)
          (f4Score nA nB nC nD) = 0) := by
  let pBin : Fin 2 → ℝ := fun x => (x : ℝ)
  let pTri : Fin 3 → ℝ := fun e => (e : ℝ) / 2
  have hpBin : ∀ x : Fin 2, 0 ≤ pBin x ∧ pBin x ≤ 1 := by
    intro x
    fin_cases x <;> simp [pBin]
  let QABI : Law (Fin 2 × Fin 2 × Fin 3) :=
    { mass := fun _ => 1 / 12
      nonneg := fun _ => by norm_num
      total := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin] }
  let K : Fin 3 → Law (Fin 2) := fun e =>
    { mass := fun x => if x = 0 then 1 - pTri e else pTri e
      nonneg := fun x => by
        fin_cases e <;> fin_cases x <;> simp [pTri]
        norm_num
      total := by
        fin_cases e <;> simp [Fin.sum_univ_two, pTri] }
  have hmean : ∀ e : Fin 3, rejection (K e) pBin = pTri e := by
    intro e
    unfold rejection
    fin_cases e <;> simp [K, pBin, pTri, Fin.sum_univ_two]
  have hvar :
      0 < ∑ abi : Fin 2 × Fin 2 × Fin 3, ∑ c : Fin 2,
        QABI.mass abi * (K abi.2.2).mass c * (pBin c - pTri abi.2.2) ^ 2 := by
    simp_rw [Fintype.sum_prod_type]
    simp [QABI, K, pBin, pTri, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  refine ⟨QABI, K, K, pBin, pBin, pBin, pBin, pTri, hpBin, hpBin, hpBin, hpBin,
    hmean, hmean, ?_, ?_, ?_, ?_, ?_, ?_, hvar, hvar, ?_, ?_⟩
  · simp [pTri]
  · intro e
    simp [QABI]
  · intro c hc
    fin_cases c <;> simp [K, pBin, pTri] at hc ⊢
  · intro c hc
    fin_cases c <;> simp [K, pBin, pTri] at hc ⊢
  · intro d hd
    fin_cases d <;> simp [K, pBin, pTri] at hd ⊢
  · intro d hd
    fin_cases d <;> simp [K, pBin, pTri] at hd ⊢
  · refine ⟨(1, 0, 1), 1, 0, ?_, ?_, ?_, ?_⟩
    · simp [QABI, K, pTri]
      norm_num
    · simp [pBin, pTri]
    · simp [pBin, pTri]
    · simp [f4Pop, pBin]
  · intro nA nB nC nD hnA hnB hnC hnD
    exact rejection_markovTreeFourPopLaw_eq_zero hnA hnB hnC hnD
      QABI K K pBin pBin pTri pBin pBin hpBin hpBin hpBin hpBin hmean hmean

theorem witness_f4_betting_rejects_treeness :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalF4BettingRat 1
        [ f4ScoreRat 4 4 4 4 4 0 4 0,
          f4ScoreRat 4 4 4 4 3 0 4 0,
          f4ScoreRat 4 4 4 4 4 0 3 0,
          f4ScoreRat 4 4 4 4 3 1 3 1,
          f4ScoreRat 4 4 4 4 4 0 4 0,
          f4ScoreRat 4 4 4 4 3 0 4 0,
          f4ScoreRat 4 4 4 4 2 2 3 1,
          f4ScoreRat 4 4 4 4 4 0 4 0 ]) = true := by
  decide +kernel

end BettingAndBallConfidenceSet

end Rhone.Statistics.Differentiation.PattersonF
