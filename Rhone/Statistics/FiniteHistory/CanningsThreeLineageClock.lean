/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Rhone.MarkovChain.WrightFisher.OffspringFactorialMoment
public import Rhone.Statistics.FiniteHistory.EffectiveSizeImpossibility

/-! # Exact 3-lineage Cannings ancestral Markov chain and matched-clock SFS witnesses -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.FiniteHistory.CanningsThreeLineageClock

open Finset Filter Topology
open Rhone.MarkovChain
open Rhone.Statistics.FiniteHistory.EffectiveSizeImpossibility

theorem cast_descFactorial_two (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    simp [Nat.descFactorial_succ]
    ring

theorem cast_descFactorial_three (n : ℕ) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      simp [Nat.descFactorial_succ]
      ring

private theorem descFactorial_two_pos {N : ℕ} (hN : 2 ≤ N) :
    (0 : ℝ) < (N.descFactorial 2 : ℝ) := by
  rw [cast_descFactorial_two]
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

private theorem descFactorial_three_pos {N : ℕ} (hN : 3 ≤ N) :
    (0 : ℝ) < (N.descFactorial 3 : ℝ) := by
  rw [cast_descFactorial_three]
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h3 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  positivity

def pairCoalProb {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  (∑ ω, M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 2 : ℝ)) / (N.descFactorial 2 : ℝ)

def tripleCoalProb {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  (∑ ω, M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 3 : ℝ)) / (N.descFactorial 3 : ℝ)

def binaryFromThreeProb {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  3 * (∑ ω, M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k,
    ((M.ν ω k).descFactorial 2 : ℝ) * (M.ν ω l : ℝ)) / (N.descFactorial 3 : ℝ)

def stayThreeProb {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  (∑ ω, M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
    (M.ν ω k : ℝ) * (M.ν ω l : ℝ) * (M.ν ω m : ℝ)) / (N.descFactorial 3 : ℝ)

private theorem sum_erase_eq_sub {N : ℕ} (f : Fin N → ℝ) (k : Fin N) :
    ∑ l ∈ univ.erase k, f l = (∑ l : Fin N, f l) - f k := by
  have h := Finset.add_sum_erase (univ : Finset (Fin N)) f (mem_univ k)
  linarith

private theorem sum_erase_erase_eq_sub {N : ℕ} (f : Fin N → ℝ) {k l : Fin N}
    (hl : l ∈ (univ : Finset (Fin N)).erase k) :
    ∑ m ∈ (univ.erase k).erase l, f m = (∑ m : Fin N, f m) - f k - f l := by
  have h1 := Finset.add_sum_erase (univ.erase k) f hl
  have h2 := sum_erase_eq_sub f k
  linarith

private theorem offspring_binary_sum_identity {N : ℕ} (v : Fin N → ℕ)
    (hv : ∑ k : Fin N, v k = N) :
    ∑ k : Fin N, ∑ l ∈ univ.erase k, ((v k).descFactorial 2 : ℝ) * (v l : ℝ) =
      ((N : ℝ) - 2) * (∑ k : Fin N, ((v k).descFactorial 2 : ℝ)) -
        ∑ k : Fin N, ((v k).descFactorial 3 : ℝ) := by
  have hvR : ∑ k : Fin N, (v k : ℝ) = (N : ℝ) := by exact_mod_cast hv
  have hterm : ∀ k : Fin N,
      ∑ l ∈ univ.erase k, ((v k).descFactorial 2 : ℝ) * (v l : ℝ) =
        ((N : ℝ) - 2) * ((v k).descFactorial 2 : ℝ) - ((v k).descFactorial 3 : ℝ) := by
    intro k
    rw [← Finset.mul_sum, sum_erase_eq_sub (fun l => (v l : ℝ)) k, hvR]
    rw [cast_descFactorial_two, cast_descFactorial_three]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem offspring_partition_identity {N : ℕ} (v : Fin N → ℕ)
    (hv : ∑ k : Fin N, v k = N) :
    (∑ k : Fin N, ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
        (v k : ℝ) * (v l : ℝ) * (v m : ℝ)) +
      3 * (∑ k : Fin N, ∑ l ∈ univ.erase k, ((v k).descFactorial 2 : ℝ) * (v l : ℝ)) +
      (∑ k : Fin N, ((v k).descFactorial 3 : ℝ)) =
      (N.descFactorial 3 : ℝ) := by
  have hvR : ∑ k : Fin N, (v k : ℝ) = (N : ℝ) := by exact_mod_cast hv
  set S2 : ℝ := ∑ k : Fin N, (v k : ℝ) ^ 2
  set S3 : ℝ := ∑ k : Fin N, (v k : ℝ) ^ 3
  have h3 : ∑ k : Fin N, ((v k).descFactorial 3 : ℝ) = S3 - 3 * S2 + 2 * (N : ℝ) := by
    have ht : ∀ k : Fin N,
        ((v k).descFactorial 3 : ℝ) = (v k : ℝ) ^ 3 - 3 * (v k : ℝ) ^ 2 + 2 * (v k : ℝ) := by
      intro k
      rw [cast_descFactorial_three]
      ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hvR]
    rfl
  have h2 : ∑ k : Fin N, ((v k).descFactorial 2 : ℝ) = S2 - (N : ℝ) := by
    have ht : ∀ k : Fin N, ((v k).descFactorial 2 : ℝ) = (v k : ℝ) ^ 2 - (v k : ℝ) := by
      intro k
      rw [cast_descFactorial_two]
      ring
    simp_rw [ht, Finset.sum_sub_distrib, hvR]
    rfl
  have hbin : ∑ k : Fin N, ∑ l ∈ univ.erase k, ((v k).descFactorial 2 : ℝ) * (v l : ℝ) =
      ((N : ℝ) - 2) * (S2 - (N : ℝ)) - (S3 - 3 * S2 + 2 * (N : ℝ)) := by
    rw [offspring_binary_sum_identity v hv, h2, h3]
  have hstay : ∑ k : Fin N, ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
      (v k : ℝ) * (v l : ℝ) * (v m : ℝ) =
      (N : ℝ) ^ 3 - 3 * (N : ℝ) * S2 + 2 * S3 := by
    have hinner : ∀ k : Fin N, ∀ l ∈ (univ : Finset (Fin N)).erase k,
        ∑ m ∈ (univ.erase k).erase l, (v k : ℝ) * (v l : ℝ) * (v m : ℝ) =
          (N : ℝ) * (v k : ℝ) * (v l : ℝ) - (v k : ℝ) ^ 2 * (v l : ℝ) -
            (v k : ℝ) * (v l : ℝ) ^ 2 := by
      intro k l hl
      rw [← Finset.mul_sum, sum_erase_erase_eq_sub (fun m => (v m : ℝ)) hl, hvR]
      ring
    have hmid : ∀ k : Fin N,
        ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
          (v k : ℝ) * (v l : ℝ) * (v m : ℝ) =
          ((N : ℝ) ^ 2 * (v k : ℝ) - (N : ℝ) * (v k : ℝ) ^ 2) -
            ((N : ℝ) * (v k : ℝ) ^ 2 - (v k : ℝ) ^ 3) -
            ((v k : ℝ) * S2 - (v k : ℝ) ^ 3) := by
      intro k
      rw [Finset.sum_congr rfl (hinner k)]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_erase_eq_sub (fun l => (v l : ℝ)) k, hvR]
      rw [sum_erase_eq_sub (fun l => (v l : ℝ) ^ 2) k]
      ring
    simp_rw [hmid, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hvR]
    ring
  rw [hstay, hbin, h3, cast_descFactorial_three]
  ring

theorem binaryFromThreeProb_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) :
    binaryFromThreeProb M = 3 * (pairCoalProb M - tripleCoalProb M) := by
  unfold binaryFromThreeProb pairCoalProb tripleCoalProb
  have hsum :
      ∑ ω, M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k,
          ((M.ν ω k).descFactorial 2 : ℝ) * (M.ν ω l : ℝ) =
        ((N : ℝ) - 2) * (∑ ω, M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 2 : ℝ)) -
          ∑ ω, M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 3 : ℝ) := by
    have hterm : ∀ ω,
        M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k,
            ((M.ν ω k).descFactorial 2 : ℝ) * (M.ν ω l : ℝ) =
          ((N : ℝ) - 2) * (M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 2 : ℝ)) -
            M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 3 : ℝ) := by
      intro ω
      rw [offspring_binary_sum_identity (M.ν ω) (M.sum_ν ω)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]
  have hd2 : (N.descFactorial 2 : ℝ) ≠ 0 := ne_of_gt (descFactorial_two_pos (by omega))
  have hd3 : (N.descFactorial 3 : ℝ) ≠ 0 := ne_of_gt (descFactorial_three_pos hN)
  have hrel : (N.descFactorial 3 : ℝ) = (N.descFactorial 2 : ℝ) * ((N : ℝ) - 2) := by
    rw [cast_descFactorial_two, cast_descFactorial_three]
  rw [hrel] at hd3 ⊢
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hd2, hN2]

theorem threeLineage_probs_sum_one {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) :
    stayThreeProb M + binaryFromThreeProb M + tripleCoalProb M = 1 := by
  unfold stayThreeProb binaryFromThreeProb tripleCoalProb
  have hd3 : (N.descFactorial 3 : ℝ) ≠ 0 := ne_of_gt (descFactorial_three_pos hN)
  rw [← add_div, ← add_div, div_eq_one_iff_eq hd3]
  have hcomb :
      (∑ ω, M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
          (M.ν ω k : ℝ) * (M.ν ω l : ℝ) * (M.ν ω m : ℝ)) +
        3 * (∑ ω, M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k,
          ((M.ν ω k).descFactorial 2 : ℝ) * (M.ν ω l : ℝ)) +
        (∑ ω, M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 3 : ℝ)) =
        ∑ ω, M.w ω * (N.descFactorial 3 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hp := offspring_partition_identity (M.ν ω) (M.sum_ν ω)
    calc
      M.w ω * (∑ k : Fin N, ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
            (M.ν ω k : ℝ) * (M.ν ω l : ℝ) * (M.ν ω m : ℝ)) +
          3 * (M.w ω * ∑ k : Fin N, ∑ l ∈ univ.erase k,
            ((M.ν ω k).descFactorial 2 : ℝ) * (M.ν ω l : ℝ)) +
          M.w ω * ∑ k : Fin N, ((M.ν ω k).descFactorial 3 : ℝ) =
          M.w ω * ((∑ k : Fin N, ∑ l ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase l,
              (M.ν ω k : ℝ) * (M.ν ω l : ℝ) * (M.ν ω m : ℝ)) +
            3 * (∑ k : Fin N, ∑ l ∈ univ.erase k,
              ((M.ν ω k).descFactorial 2 : ℝ) * (M.ν ω l : ℝ)) +
            (∑ k : Fin N, ((M.ν ω k).descFactorial 3 : ℝ))) := by ring
      _ = M.w ω * (N.descFactorial 3 : ℝ) := by rw [hp]
  rw [hcomb, ← Finset.sum_mul, M.sum_w, one_mul]

theorem stayThreeProb_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) :
    stayThreeProb M = 1 - 3 * pairCoalProb M + 2 * tripleCoalProb M := by
  have h1 := threeLineage_probs_sum_one M hN
  have h2 := binaryFromThreeProb_eq M hN
  linarith

theorem pairCoalProb_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    0 ≤ pairCoalProb M := by
  unfold pairCoalProb
  apply div_nonneg
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (M.w_nonneg ω)
      (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)
  · exact Nat.cast_nonneg _

theorem tripleCoalProb_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    0 ≤ tripleCoalProb M := by
  unfold tripleCoalProb
  apply div_nonneg
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (M.w_nonneg ω)
      (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)
  · exact Nat.cast_nonneg _

theorem binaryFromThreeProb_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    0 ≤ binaryFromThreeProb M := by
  unfold binaryFromThreeProb
  apply div_nonneg
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (M.w_nonneg ω)
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact Nat.cast_nonneg _

theorem stayThreeProb_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    0 ≤ stayThreeProb M := by
  unfold stayThreeProb
  apply div_nonneg
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (M.w_nonneg ω)
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun m _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · exact Nat.cast_nonneg _

theorem tripleCoalProb_le_pairCoalProb {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) :
    tripleCoalProb M ≤ pairCoalProb M := by
  have hb := binaryFromThreeProb_nonneg M
  rw [binaryFromThreeProb_eq M hN] at hb
  linarith

theorem pairCoalProb_le_one {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) :
    pairCoalProb M ≤ 1 := by
  have hs := stayThreeProb_nonneg M
  rw [stayThreeProb_eq M hN] at hs
  have hle := tripleCoalProb_le_pairCoalProb M hN
  linarith

def ancestralMatrix3 {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     pairCoalProb M, 1 - pairCoalProb M, 0;
     tripleCoalProb M, binaryFromThreeProb M, stayThreeProb M]

theorem ancestralMatrix3_isStochastic {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) :
    (∀ i j : Fin 3, 0 ≤ ancestralMatrix3 M i j) ∧
    (∀ i : Fin 3, ∑ j : Fin 3, ancestralMatrix3 M i j = 1) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · simp [ancestralMatrix3]
    · simp [ancestralMatrix3]
    · simp [ancestralMatrix3]
    · simpa [ancestralMatrix3] using pairCoalProb_nonneg M
    · simpa [ancestralMatrix3] using pairCoalProb_le_one M hN
    · simp [ancestralMatrix3]
    · simpa [ancestralMatrix3] using tripleCoalProb_nonneg M
    · simpa [ancestralMatrix3] using binaryFromThreeProb_nonneg M
    · simpa [ancestralMatrix3] using stayThreeProb_nonneg M
  · intro i
    fin_cases i
    · simp [Fin.sum_univ_three, ancestralMatrix3]
    · simp [Fin.sum_univ_three, ancestralMatrix3]
    · have h := threeLineage_probs_sum_one M hN
      have h2 : ∑ j : Fin 3, ancestralMatrix3 M 2 j =
          tripleCoalProb M + binaryFromThreeProb M + stayThreeProb M := by
        simp [Fin.sum_univ_three, ancestralMatrix3]
      change ∑ j : Fin 3, ancestralMatrix3 M 2 j = 1
      linarith

private theorem ancestralMatrix3_pow_diag {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (t : ℕ) :
    (ancestralMatrix3 M ^ t) 1 2 = 0 ∧
    (ancestralMatrix3 M ^ t) 1 1 = (1 - pairCoalProb M) ^ t ∧
    (ancestralMatrix3 M ^ t) 2 2 = (stayThreeProb M) ^ t := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    obtain ⟨ih12, ih11, ih22⟩ := ih
    have h01 : ancestralMatrix3 M 0 1 = 0 := by simp [ancestralMatrix3]
    have h02 : ancestralMatrix3 M 0 2 = 0 := by simp [ancestralMatrix3]
    have h11 : ancestralMatrix3 M 1 1 = 1 - pairCoalProb M := by simp [ancestralMatrix3]
    have h12 : ancestralMatrix3 M 1 2 = 0 := by simp [ancestralMatrix3]
    have h22 : ancestralMatrix3 M 2 2 = stayThreeProb M := by simp [ancestralMatrix3]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, h02, h12, ih12]
      ring
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, h01, h11, ih11, ih12]
      ring
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, h02, h12, h22, ih22]
      ring

theorem ancestralMatrix3_pow_11 {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (t : ℕ) :
    (ancestralMatrix3 M ^ t) 1 1 = (1 - pairCoalProb M) ^ t :=
  (ancestralMatrix3_pow_diag M t).2.1

theorem ancestralMatrix3_pow_22 {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (t : ℕ) :
    (ancestralMatrix3 M ^ t) 2 2 = (stayThreeProb M) ^ t :=
  (ancestralMatrix3_pow_diag M t).2.2

def markovExpectedT2 {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  ∑' t : ℕ, (ancestralMatrix3 M ^ t) 1 1

def markovExpectedT3 {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  ∑' t : ℕ, (ancestralMatrix3 M ^ t) 2 2

def markovProb3To2 {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) : ℝ :=
  ∑' t : ℕ, (ancestralMatrix3 M ^ t) 2 2 * (ancestralMatrix3 M) 2 1

def markovExpectedPi {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) (μ : ℝ) : ℝ :=
  2 * μ * markovExpectedT2 M

def markovExpectedXi1 {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) (μ : ℝ) : ℝ :=
  μ * (3 * markovExpectedT3 M + markovProb3To2 M * markovExpectedT2 M)

theorem markovExpectedT2_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) (hc : 0 < pairCoalProb M) :
    markovExpectedT2 M = 1 / pairCoalProb M := by
  unfold markovExpectedT2
  simp_rw [ancestralMatrix3_pow_11]
  have h0 : 0 ≤ 1 - pairCoalProb M := by linarith [pairCoalProb_le_one M hN]
  have h1 : 1 - pairCoalProb M < 1 := by linarith
  rw [tsum_geometric_of_lt_one h0 h1, sub_sub_cancel, one_div]

theorem markovExpectedT3_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) (hc : 0 < pairCoalProb M) :
    markovExpectedT3 M = 1 / (3 * pairCoalProb M - 2 * tripleCoalProb M) := by
  unfold markovExpectedT3
  simp_rw [ancestralMatrix3_pow_22]
  have h0 : 0 ≤ stayThreeProb M := stayThreeProb_nonneg M
  have h1 : stayThreeProb M < 1 := by
    rw [stayThreeProb_eq M hN]
    linarith [tripleCoalProb_le_pairCoalProb M hN]
  rw [tsum_geometric_of_lt_one h0 h1, stayThreeProb_eq M hN, one_div]
  congr 1
  ring

theorem markovProb3To2_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) (hc : 0 < pairCoalProb M) :
    markovProb3To2 M =
      3 * (pairCoalProb M - tripleCoalProb M) /
        (3 * pairCoalProb M - 2 * tripleCoalProb M) := by
  unfold markovProb3To2
  have h21 : ancestralMatrix3 M 2 1 = binaryFromThreeProb M := by simp [ancestralMatrix3]
  simp_rw [h21]
  rw [tsum_mul_right]
  change markovExpectedT3 M * binaryFromThreeProb M = _
  rw [markovExpectedT3_eq M hN hc, binaryFromThreeProb_eq M hN]
  ring

theorem markovExpectedPi_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) (hc : 0 < pairCoalProb M) (μ : ℝ) :
    markovExpectedPi M μ = 2 * μ / pairCoalProb M := by
  unfold markovExpectedPi
  rw [markovExpectedT2_eq M hN hc]
  ring

theorem cannings_threeLineage_sfs_ratio_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) (hc : 0 < pairCoalProb M) {μ : ℝ} (hμ : μ ≠ 0) :
    markovExpectedXi1 M μ / markovExpectedPi M μ =
      1 + (tripleCoalProb M / pairCoalProb M) /
        (2 * (3 - 2 * (tripleCoalProb M / pairCoalProb M))) := by
  unfold markovExpectedXi1 markovExpectedPi
  rw [markovExpectedT2_eq M hN hc, markovExpectedT3_eq M hN hc, markovProb3To2_eq M hN hc]
  have hle : tripleCoalProb M ≤ pairCoalProb M := tripleCoalProb_le_pairCoalProb M hN
  have hcne : pairCoalProb M ≠ 0 := ne_of_gt hc
  have hden1 : 3 * pairCoalProb M - 2 * tripleCoalProb M ≠ 0 := by linarith
  have hden2 : 3 - 2 * (tripleCoalProb M / pairCoalProb M) ≠ 0 := by
    have hdiv : tripleCoalProb M / pairCoalProb M ≤ 1 := (div_le_one hc).mpr hle
    linarith
  field_simp [hcne, hμ, hden1, hden2]
  ring

theorem cannings_threeLineage_sfs_ratio_eq_sfsRatioOfD {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 3 ≤ N) (hc : 0 < pairCoalProb M) {μ : ℝ} (hμ : μ ≠ 0) :
    markovExpectedXi1 M μ / markovExpectedPi M μ =
      sfsRatioOfD (tripleCoalProb M / pairCoalProb M) :=
  cannings_threeLineage_sfs_ratio_eq M hN hc hμ

def lazyWFCannings (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    CanningsModel N (Option (Fin N → Fin N)) where
  w
    | none => 1 - p
    | some ω => p * (wfModel N).w ω
  ν
    | none => fun _ => 1
    | some ω => wfOffspring N ω
  w_nonneg
    | none => by linarith
    | some ω => mul_nonneg hp0 ((wfModel N).w_nonneg ω)
  sum_w := by
    rw [Fintype.sum_option, ← Finset.mul_sum, (wfModel N).sum_w]
    ring
  sum_ν
    | none => by simp
    | some ω => (wfModel N).sum_ν ω
  exchangeable σ f := by
    rw [Fintype.sum_option, Fintype.sum_option]
    congr 1
    have h1 : ∀ ω : Fin N → Fin N,
        p * (wfModel N).w ω * f (fun k => wfOffspring N ω (σ k)) =
          p * ((wfModel N).w ω * f (fun k => (wfModel N).ν ω (σ k))) := by
      intro ω
      rw [mul_assoc]
      rfl
    have h2 : ∀ ω : Fin N → Fin N,
        p * (wfModel N).w ω * f (wfOffspring N ω) =
          p * ((wfModel N).w ω * f ((wfModel N).ν ω)) := by
      intro ω
      rw [mul_assoc]
      rfl
    simp_rw [h1, h2, ← Finset.mul_sum]
    rw [(wfModel N).exchangeable σ f]

private theorem lazyWFCannings_sum_descFactorial (N j : ℕ) (hj : 2 ≤ j)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x, (lazyWFCannings N p hp0 hp1).w x *
        ∑ k : Fin N, (((lazyWFCannings N p hp0 hp1).ν x k).descFactorial j : ℝ) =
      p * (N : ℝ) * ((N.descFactorial j : ℝ) / (N : ℝ) ^ j) := by
  rw [Fintype.sum_option]
  have h1desc : (1 : ℕ).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  have hnone : (1 - p) * ∑ k : Fin N, ((1 : ℕ).descFactorial j : ℝ) = 0 := by
    simp [h1desc]
  change (1 - p) * ∑ k : Fin N, ((1 : ℕ).descFactorial j : ℝ) +
      ∑ ω, (p * (wfModel N).w ω) * ∑ k : Fin N, ((wfOffspring N ω k).descFactorial j : ℝ) = _
  rw [hnone, zero_add]
  have hre : ∑ ω, (p * (wfModel N).w ω) * ∑ k : Fin N, ((wfOffspring N ω k).descFactorial j : ℝ) =
      p * ∑ k : Fin N, ∑ ω, (wfModel N).w ω * (((wfModel N).ν ω k).descFactorial j : ℝ) := by
    calc
      ∑ ω, (p * (wfModel N).w ω) * ∑ k : Fin N, ((wfOffspring N ω k).descFactorial j : ℝ) =
          ∑ ω, p * ∑ k : Fin N, (wfModel N).w ω * (((wfModel N).ν ω k).descFactorial j : ℝ) :=
        Finset.sum_congr rfl fun ω _ => by rw [mul_assoc, Finset.mul_sum]; rfl
      _ = p * ∑ ω, ∑ k : Fin N, (wfModel N).w ω * (((wfModel N).ν ω k).descFactorial j : ℝ) := by
        rw [← Finset.mul_sum]
      _ = p * ∑ k : Fin N, ∑ ω, (wfModel N).w ω * (((wfModel N).ν ω k).descFactorial j : ℝ) := by
        rw [Finset.sum_comm]
  rw [hre]
  simp_rw [wfModel_sum_w_descFactorial]
  simp [nsmul_eq_mul, mul_assoc]

theorem lazyWFCannings_pairCoalProb {N : ℕ} (hN : 2 ≤ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pairCoalProb (lazyWFCannings N p hp0 hp1) = p / (N : ℝ) := by
  unfold pairCoalProb
  rw [lazyWFCannings_sum_descFactorial N 2 (by omega) p hp0 hp1]
  have hd2 : (N.descFactorial 2 : ℝ) ≠ 0 := ne_of_gt (descFactorial_two_pos hN)
  have hNne : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    exact_mod_cast Nat.ne_of_gt this
  field_simp [hd2, hNne]

theorem lazyWFCannings_tripleCoalProb {N : ℕ} (hN : 3 ≤ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tripleCoalProb (lazyWFCannings N p hp0 hp1) = p / (N : ℝ) ^ 2 := by
  unfold tripleCoalProb
  rw [lazyWFCannings_sum_descFactorial N 3 (by omega) p hp0 hp1]
  have hd3 : (N.descFactorial 3 : ℝ) ≠ 0 := ne_of_gt (descFactorial_three_pos hN)
  have hNne : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    exact_mod_cast Nat.ne_of_gt this
  field_simp [hd3, hNne]

theorem lazyWFCannings_sfs_ratio {N : ℕ} (hN : 3 ≤ N)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {μ : ℝ} (hμ : μ ≠ 0) :
    markovExpectedXi1 (lazyWFCannings N p (le_of_lt hp0) hp1) μ /
      markovExpectedPi (lazyWFCannings N p (le_of_lt hp0) hp1) μ =
      1 + 1 / (2 * (3 * (N : ℝ) - 2)) := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hc : 0 < pairCoalProb (lazyWFCannings N p (le_of_lt hp0) hp1) := by
    rw [lazyWFCannings_pairCoalProb (by omega) (le_of_lt hp0) hp1]
    exact div_pos hp0 hNpos
  rw [cannings_threeLineage_sfs_ratio_eq _ hN hc hμ,
    lazyWFCannings_pairCoalProb (by omega) (le_of_lt hp0) hp1,
    lazyWFCannings_tripleCoalProb hN (le_of_lt hp0) hp1]
  have hD : (p / (N : ℝ) ^ 2) / (p / (N : ℝ)) = 1 / (N : ℝ) := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp [hpne, hNne]
  rw [hD]
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hden1 : 3 - 2 * (1 / (N : ℝ)) ≠ 0 := by
    have hle : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by linarith)
    linarith
  have hden2 : 3 * (N : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hNne, hden1, hden2]

def sweepstakesOffspring (N m : ℕ) (σ : Equiv.Perm (Fin N)) (k : Fin N) : ℕ :=
  if (σ k).val = 0 then m else if (σ k).val ≤ N - m then 1 else 0

theorem sum_sweepstakesOffspring {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    ∑ k : Fin N, sweepstakesOffspring N m σ k = N := by
  unfold sweepstakesOffspring
  rw [Equiv.sum_comp σ (fun i : Fin N =>
    if i.val = 0 then m else if i.val ≤ N - m then 1 else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if i = 0 then m else if i ≤ N - m then 1 else 0) N]
  have hsplit : ∀ i : ℕ,
      (if i = 0 then m else if i ≤ N - m then 1 else 0) =
        (if i = 0 then m else 0) + (if 0 < i ∧ i ≤ N - m then 1 else 0) := by
    intro i
    by_cases h0 : i = 0
    · simp [h0]
    · have hp : 0 < i := Nat.pos_of_ne_zero h0
      simp [h0, hp]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hzero : ∑ i ∈ Finset.range N, (if i = 0 then m else 0) = m := by
    rw [Finset.sum_ite_eq']
    simp [show 0 < N by omega]
  have hones : ∑ i ∈ Finset.range N, (if 0 < i ∧ i ≤ N - m then 1 else 0) = N - m := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range N).filter (fun i => 0 < i ∧ i ≤ N - m) =
        Finset.Icc 1 (N - m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [hzero, hones]
  omega

def sweepstakesCannings (N m : ℕ) (hm : 3 ≤ m) (hmN : m ≤ N) :
    CanningsModel N (Option (Equiv.Perm (Fin N))) where
  w
    | none => 1 - 1 / (N : ℝ)
    | some _ => (1 / (N : ℝ)) / (Nat.factorial N : ℝ)
  ν
    | none => fun _ => 1
    | some σ => sweepstakesOffspring N m σ
  w_nonneg
    | none => by
      have hNR : (3 : ℝ) ≤ (N : ℝ) := by
        have : 3 ≤ N := le_trans hm hmN
        exact_mod_cast this
      have hle : 1 / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    | some _ => by positivity
  sum_w := by
    rw [Fintype.sum_option]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp [hfac]
    ring
  sum_ν
    | none => by simp
    | some σ => sum_sweepstakesOffspring (by omega) hmN σ
  exchangeable τ f := by
    rw [Fintype.sum_option, Fintype.sum_option]
    congr 1
    have hcomp : ∀ σ : Equiv.Perm (Fin N),
        (fun k => sweepstakesOffspring N m σ (τ k)) =
          sweepstakesOffspring N m (σ * τ) := by
      intro σ
      funext k
      rw [sweepstakesOffspring, sweepstakesOffspring, Equiv.Perm.mul_apply]
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ => ((1 / (N : ℝ)) / (Nat.factorial N : ℝ)) * f (sweepstakesOffspring N m σ))

private theorem sweepstakesOffspring_sum_descFactorial {N m j : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hj : 2 ≤ j) (σ : Equiv.Perm (Fin N)) :
    ∑ k : Fin N, ((sweepstakesOffspring N m σ k).descFactorial j : ℝ) =
      (m.descFactorial j : ℝ) := by
  unfold sweepstakesOffspring
  rw [Equiv.sum_comp σ (fun i : Fin N =>
    ((if i.val = 0 then m else if i.val ≤ N - m then 1 else 0).descFactorial j : ℝ))]
  have hNpos : 0 < N := by omega
  let i0 : Fin N := ⟨0, hNpos⟩
  rw [Finset.sum_eq_single i0]
  · simp [i0]
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have h0desc : (0 : ℕ).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h1desc : (1 : ℕ).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp [h0desc, h1desc]
  · intro h
    exact absurd (Finset.mem_univ i0) h

private theorem sweepstakesCannings_sum_descFactorial {N m j : ℕ}
    (hm : 3 ≤ m) (hmN : m ≤ N) (hj : 2 ≤ j) :
    ∑ x, (sweepstakesCannings N m hm hmN).w x *
        ∑ k : Fin N, (((sweepstakesCannings N m hm hmN).ν x k).descFactorial j : ℝ) =
      (1 / (N : ℝ)) * (m.descFactorial j : ℝ) := by
  rw [Fintype.sum_option]
  have h1desc : (1 : ℕ).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  have hnone : (1 - 1 / (N : ℝ)) * ∑ k : Fin N, ((1 : ℕ).descFactorial j : ℝ) = 0 := by
    simp [h1desc]
  change (1 - 1 / (N : ℝ)) * ∑ k : Fin N, ((1 : ℕ).descFactorial j : ℝ) +
      ∑ σ : Equiv.Perm (Fin N), ((1 / (N : ℝ)) / (Nat.factorial N : ℝ)) *
        ∑ k : Fin N, ((sweepstakesOffspring N m σ k).descFactorial j : ℝ) = _
  rw [hnone, zero_add]
  simp_rw [sweepstakesOffspring_sum_descFactorial (by omega) hmN hj]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp [hfac]

theorem sweepstakesCannings_pairCoalProb {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    pairCoalProb (sweepstakesCannings N m hm hmN) =
      (1 / (N : ℝ)) * ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  unfold pairCoalProb
  rw [sweepstakesCannings_sum_descFactorial hm hmN (by omega),
    cast_descFactorial_two, cast_descFactorial_two]

theorem sweepstakesCannings_tripleCoalProb {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    tripleCoalProb (sweepstakesCannings N m hm hmN) =
      (1 / (N : ℝ)) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  unfold tripleCoalProb
  rw [sweepstakesCannings_sum_descFactorial hm hmN (by omega),
    cast_descFactorial_three, cast_descFactorial_three]

theorem sweepstakesCannings_sfs_ratio {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N)
    {μ : ℝ} (hμ : μ ≠ 0) :
    markovExpectedXi1 (sweepstakesCannings N m hm hmN) μ /
      markovExpectedPi (sweepstakesCannings N m hm hmN) μ =
      1 + ((m : ℝ) - 2) / (2 * (3 * (N : ℝ) - 2 * (m : ℝ) - 2)) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hN : 3 ≤ N := le_trans hm hmN
  have hc : 0 < pairCoalProb (sweepstakesCannings N m hm hmN) := by
    rw [sweepstakesCannings_pairCoalProb hm hmN]
    have h1 : (0 : ℝ) < (m : ℝ) := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (N : ℝ) := by linarith
    have h4 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  rw [cannings_threeLineage_sfs_ratio_eq _ hN hc hμ,
    sweepstakesCannings_pairCoalProb hm hmN,
    sweepstakesCannings_tripleCoalProb hm hmN]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hD :
      ((1 / (N : ℝ)) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) /
        ((1 / (N : ℝ)) * ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) =
        ((m : ℝ) - 2) / ((N : ℝ) - 2) := by
    field_simp [hm0, hm1, hN0, hN1, hN2]
  rw [hD]
  have hden2 : 3 * (N : ℝ) - 2 * (m : ℝ) - 2 ≠ 0 := by linarith
  have hden1 : 3 - 2 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) ≠ 0 := by
    have hle : ((m : ℝ) - 2) / ((N : ℝ) - 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  field_simp [hN2, hden1, hden2]
  ring

def matchedLazyWF (N : ℕ) (hN : 3 ≤ N) :
    CanningsModel N (Option (Fin N → Fin N)) :=
  lazyWFCannings N
    (lazyWFActivity N (max 3 (N / 2)))
    (le_of_lt (lazyWFActivity_pos_le_one (by omega) (by omega)).1)
    (lazyWFActivity_pos_le_one (by omega) (by omega)).2

def matchedSweepstakes (N : ℕ) (hN : 3 ≤ N) :
    CanningsModel N (Option (Equiv.Perm (Fin N))) :=
  sweepstakesCannings N (max 3 (N / 2)) (by omega) (by omega)

theorem matchedLazyWF_pairCoalProb_eq_matchedSweepstakes (N : ℕ) (hN : 3 ≤ N) :
    pairCoalProb (matchedLazyWF N hN) = pairCoalProb (matchedSweepstakes N hN) := by
  unfold matchedLazyWF matchedSweepstakes
  rw [lazyWFCannings_pairCoalProb (by omega), sweepstakesCannings_pairCoalProb]
  unfold lazyWFActivity
  ring

theorem real_cannings_equal_clock_different_sfs {N : ℕ} (hN : 3 ≤ N) {μ : ℝ} (hμ : μ ≠ 0) :
    let m := max 3 (N / 2)
    let A := matchedLazyWF N hN
    let B := matchedSweepstakes N hN
    pairCoalProb A = pairCoalProb B ∧
    markovExpectedT2 A = markovExpectedT2 B ∧
    markovExpectedPi A μ = markovExpectedPi B μ ∧
    markovExpectedXi1 A μ / markovExpectedPi A μ = 1 + 1 / (2 * (3 * (N : ℝ) - 2)) ∧
    markovExpectedXi1 B μ / markovExpectedPi B μ =
      1 + ((m : ℝ) - 2) / (2 * (3 * (N : ℝ) - 2 * (m : ℝ) - 2)) ∧
    markovExpectedXi1 A μ / markovExpectedPi A μ <
      markovExpectedXi1 B μ / markovExpectedPi B μ := by
  dsimp only
  set m := max 3 (N / 2)
  have hm3 : 3 ≤ m := by omega
  have hmN : m ≤ N := by omega
  have hact := lazyWFActivity_pos_le_one hm3 hmN
  have hclk : pairCoalProb (matchedLazyWF N hN) = pairCoalProb (matchedSweepstakes N hN) :=
    matchedLazyWF_pairCoalProb_eq_matchedSweepstakes N hN
  have hcA : 0 < pairCoalProb (matchedLazyWF N hN) := by
    unfold matchedLazyWF
    rw [lazyWFCannings_pairCoalProb (by omega)]
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    exact div_pos hact.1 hNpos
  have hcB : 0 < pairCoalProb (matchedSweepstakes N hN) := by
    rw [← hclk]
    exact hcA
  have hT2 : markovExpectedT2 (matchedLazyWF N hN) =
      markovExpectedT2 (matchedSweepstakes N hN) := by
    rw [markovExpectedT2_eq _ hN hcA, markovExpectedT2_eq _ hN hcB, hclk]
  have hPi : markovExpectedPi (matchedLazyWF N hN) μ =
      markovExpectedPi (matchedSweepstakes N hN) μ := by
    unfold markovExpectedPi
    rw [hT2]
  have hRatioA :
      markovExpectedXi1 (matchedLazyWF N hN) μ /
        markovExpectedPi (matchedLazyWF N hN) μ =
        1 + 1 / (2 * (3 * (N : ℝ) - 2)) :=
    lazyWFCannings_sfs_ratio hN hact.1 hact.2 hμ
  have hRatioB :
      markovExpectedXi1 (matchedSweepstakes N hN) μ /
        markovExpectedPi (matchedSweepstakes N hN) μ =
        1 + ((m : ℝ) - 2) / (2 * (3 * (N : ℝ) - 2 * (m : ℝ) - 2)) :=
    sweepstakesCannings_sfs_ratio hm3 hmN hμ
  refine ⟨hclk, hT2, hPi, hRatioA, hRatioB, ?_⟩
  rw [hRatioA, hRatioB]
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hdenA : (0 : ℝ) < 2 * (3 * (N : ℝ) - 2) := by linarith
  have hdenB : (0 : ℝ) < 2 * (3 * (N : ℝ) - 2 * (m : ℝ) - 2) := by linarith
  rw [add_lt_add_iff_left, div_lt_div_iff₀ hdenA hdenB]
  nlinarith

def matchedLazyWFSfsRatio (μ : ℝ) (N : ℕ) : ℝ :=
  if hN : 3 ≤ N then
    markovExpectedXi1 (matchedLazyWF N hN) μ / markovExpectedPi (matchedLazyWF N hN) μ
  else 0

def matchedSweepstakesSfsRatio (μ : ℝ) (N : ℕ) : ℝ :=
  if hN : 3 ≤ N then
    markovExpectedXi1 (matchedSweepstakes N hN) μ /
      markovExpectedPi (matchedSweepstakes N hN) μ
  else 0

private theorem tendsto_inv_nat :
    Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem tendsto_half_nat_div :
    Tendsto (fun N : ℕ => ((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 / 2)) := by
  have hlow : Tendsto (fun N : ℕ => (1 : ℝ) / 2 - (1 / 2) * ((1 : ℝ) / (N : ℝ)))
      atTop (nhds (1 / 2)) := by
    have h : Tendsto (fun N : ℕ => (1 : ℝ) / 2 - (1 / 2) * ((1 : ℝ) / (N : ℝ)))
        atTop (nhds ((1 : ℝ) / 2 - (1 / 2) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_nat)
    simpa using h
  have hhigh : Tendsto (fun _ : ℕ => (1 : ℝ) / 2) atTop (nhds (1 / 2)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · refine Filter.eventually_atTop.2 ⟨6, fun N hN => ?_⟩
    have hmax : max 3 (N / 2) = N / 2 := by omega
    rw [hmax]
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hnat : N - 1 ≤ 2 * (N / 2) := by omega
    have hreal : (N : ℝ) - 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    have hdiv : ((N : ℝ) - 1) / (2 * (N : ℝ)) ≤ ((N / 2 : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      nlinarith
    have heq : (1 : ℝ) / 2 - (1 / 2) * ((1 : ℝ) / (N : ℝ)) =
        ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hNne]
    linarith
  · refine Filter.eventually_atTop.2 ⟨6, fun N hN => ?_⟩
    have hmax : max 3 (N / 2) = N / 2 := by omega
    rw [hmax]
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hnat : 2 * (N / 2) ≤ N := by omega
    have hreal : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    linarith

theorem real_cannings_sfs_ratio_limits {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (matchedLazyWFSfsRatio μ) atTop (nhds 1) ∧
    Tendsto (matchedSweepstakesSfsRatio μ) atTop (nhds (9 / 8)) := by
  constructor
  · have hlim :
        Tendsto (fun N : ℕ => 1 + ((1 : ℝ) / (N : ℝ)) /
          (2 * (3 - 2 * ((1 : ℝ) / (N : ℝ))))) atTop (nhds 1) := by
      have hnum : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) := tendsto_inv_nat
      have hden : Tendsto (fun N : ℕ => 2 * (3 - 2 * ((1 : ℝ) / (N : ℝ)))) atTop
          (nhds (2 * (3 - 2 * (0 : ℝ)))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_nat))
      have hq := hnum.div hden (by norm_num)
      have ha : Tendsto (fun N : ℕ => 1 + ((1 : ℝ) / (N : ℝ)) /
            (2 * (3 - 2 * ((1 : ℝ) / (N : ℝ)))))
          atTop (nhds (1 + 0 / (2 * (3 - 2 * (0 : ℝ))))) :=
        tendsto_const_nhds.add hq
      simpa using ha
    refine hlim.congr' (Filter.eventually_atTop.2 ⟨3, fun N hN => ?_⟩)
    unfold matchedLazyWFSfsRatio
    rw [dite_eq_left hN, (real_cannings_equal_clock_different_sfs hN hμ).2.2.2.1]
    have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNne : (N : ℝ) ≠ 0 := by linarith
    have hden1 : 3 - 2 * ((1 : ℝ) / (N : ℝ)) ≠ 0 := by
      have hle : (1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hden2 : 3 * (N : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hNne, hden1, hden2]
  · have hlim :
        Tendsto (fun N : ℕ =>
          1 + (((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ) - 2 * ((1 : ℝ) / (N : ℝ))) /
            (2 * (3 - 2 * (((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ)) -
              2 * ((1 : ℝ) / (N : ℝ))))) atTop (nhds (9 / 8)) := by
      have hnum : Tendsto (fun N : ℕ =>
          ((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ) - 2 * ((1 : ℝ) / (N : ℝ)))
          atTop (nhds ((1 : ℝ) / 2 - 2 * 0)) :=
        tendsto_half_nat_div.sub (tendsto_const_nhds.mul tendsto_inv_nat)
      have hden : Tendsto (fun N : ℕ =>
          2 * (3 - 2 * (((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ)) -
            2 * ((1 : ℝ) / (N : ℝ))))
          atTop (nhds (2 * (3 - 2 * ((1 : ℝ) / 2) - 2 * 0))) :=
        tendsto_const_nhds.mul
          ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_half_nat_div)).sub
            (tendsto_const_nhds.mul tendsto_inv_nat))
      have hq := hnum.div hden (by norm_num)
      have ha : Tendsto (fun N : ℕ =>
            1 + (((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ) - 2 * ((1 : ℝ) / (N : ℝ))) /
              (2 * (3 - 2 * (((max 3 (N / 2) : ℕ) : ℝ) / (N : ℝ)) -
                2 * ((1 : ℝ) / (N : ℝ)))))
          atTop (nhds ((1 : ℝ) + ((1 : ℝ) / 2 - 2 * 0) /
            (2 * (3 - 2 * ((1 : ℝ) / 2) - 2 * 0)))) :=
        tendsto_const_nhds.add hq
      have hval : (1 : ℝ) + ((1 : ℝ) / 2 - 2 * 0) /
          (2 * (3 - 2 * ((1 : ℝ) / 2) - 2 * 0)) = 9 / 8 := by norm_num
      rwa [hval] at ha
    refine hlim.congr' (Filter.eventually_atTop.2 ⟨3, fun N hN => ?_⟩)
    unfold matchedSweepstakesSfsRatio
    rw [dite_eq_left hN, (real_cannings_equal_clock_different_sfs hN hμ).2.2.2.2.1]
    set m := max 3 (N / 2)
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m ≤ N by omega)
    have hNne : (N : ℝ) ≠ 0 := by linarith
    have hden1 : 3 - 2 * ((m : ℝ) / (N : ℝ)) - 2 * ((1 : ℝ) / (N : ℝ)) ≠ 0 := by
      have h1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hmN
      have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hden2 : 3 * (N : ℝ) - 2 * (m : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hNne, hden1, hden2]

theorem real_cannings_witness_N10 {μ : ℝ} (hμ : μ ≠ 0) :
    let A := matchedLazyWF 10 (by omega)
    let B := matchedSweepstakes 10 (by omega)
    pairCoalProb A = 1 / 45 ∧
    pairCoalProb B = 1 / 45 ∧
    markovExpectedXi1 A μ / markovExpectedPi A μ = 57 / 56 ∧
    markovExpectedXi1 B μ / markovExpectedPi B μ = 13 / 12 := by
  dsimp only
  have h := real_cannings_equal_clock_different_sfs (N := 10) (by omega) hμ
  have hclkA : pairCoalProb (matchedLazyWF 10 (by omega)) = 1 / 45 := by
    unfold matchedLazyWF
    rw [lazyWFCannings_pairCoalProb (by omega)]
    unfold lazyWFActivity
    norm_num
  refine ⟨hclkA, h.1.symm.trans hclkA, ?_, ?_⟩
  · rw [h.2.2.2.1]
    norm_num
  · rw [h.2.2.2.2.1]
    norm_num

theorem real_cannings_witness_N100 {μ : ℝ} (hμ : μ ≠ 0) :
    let A := matchedLazyWF 100 (by omega)
    let B := matchedSweepstakes 100 (by omega)
    pairCoalProb A = 49 / 19800 ∧
    pairCoalProb B = 49 / 19800 ∧
    markovExpectedXi1 A μ / markovExpectedPi A μ = 597 / 596 ∧
    markovExpectedXi1 B μ / markovExpectedPi B μ = 37 / 33 := by
  dsimp only
  have h := real_cannings_equal_clock_different_sfs (N := 100) (by omega) hμ
  have hclkA : pairCoalProb (matchedLazyWF 100 (by omega)) = 49 / 19800 := by
    unfold matchedLazyWF
    rw [lazyWFCannings_pairCoalProb (by omega)]
    unfold lazyWFActivity
    norm_num
  refine ⟨hclkA, h.1.symm.trans hclkA, ?_, ?_⟩
  · rw [h.2.2.2.1]
    norm_num
  · rw [h.2.2.2.2.1]
    norm_num

end Rhone.Statistics.FiniteHistory.CanningsThreeLineageClock
