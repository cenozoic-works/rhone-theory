/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WFAllocationLD
public import Rhone.MarkovChain.WFSamplingLDMoments
public import Rhone.MarkovChain.ClosedHitting

/-! # Positive recombination strictly increases diploid Hill–Robertson fixation

In the four-haplotype additive diploid Wright–Fisher chain (`AB, Ab, aB, ab`) with
viability `W_{ij} = 1 + s (c_i + c_j)` and crossover probability `r ∈ [0, 1/2]`:
- The focal allele frequency `p = x_AB + x_aB` is a submartingale with expected drift
  `s * G / (1 + 2 s (p_A + p_B))`, where `G = x_AB x_Ab + 2 x_AB x_ab + x_aB x_ab ≥ 0`.
- From full repulsion `(0, N, N, 0)` (`p = 1/2`), complete linkage (`r = 0`) yields
  focal fixation probability identically `1/2`, matching Durrett (2008), eq. (8.12).
- For every diploid census `N ≥ 1`, every `s > 0`, and every `r ∈ (0, 1/2]`, two steps
  already push `E[p_2] > 1/2`, so focal fixation strictly exceeds `1/2`.

This refutes carrying the zero-recombination formula unchanged to positive recombination
in the finite diploid recombination and multilocus regimes.

Source: durrett2008, §8.2–§8.3, eq. (8.12), pp. 322–336;
burger2013_migration_selection, §7.2, eq. (7.10). -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset Filter MeasureTheory Topology
open Rhone.Dynamics Rhone.Dynamics.TwoLocusSelection Rhone.MarkovChain.WFAllocationLD

/-- Number of favoured alleles carried by each two-locus haplotype `(AB, Ab, aB, ab)`. -/
def additiveHapScore : Fin 4 → ℝ := ![2, 1, 1, 0]

/-- Additive equal-effect two-locus diploid viability matrix `W_{ij} = 1 + s (c_i + c_j)`. -/
def additiveDiploidFitness (s : ℝ) (i j : Fin 4) : ℝ :=
  1 + s * (additiveHapScore i + additiveHapScore j)

/-- Nonnegative coupling polynomial `G(g) = p_B (1 - p_B) + D = x11 x12 + 2 x11 x22 + x21 x22`. -/
def diploidCoupling (g : Gametes ℝ) : ℝ :=
  g.x11 * g.x12 + 2 * g.x11 * g.x22 + g.x21 * g.x22

private theorem additiveDiploidFitness_symm (s : ℝ) (i j : Fin 4) :
    additiveDiploidFitness s i j = additiveDiploidFitness s j i := by
  unfold additiveDiploidFitness
  ring

private theorem additiveDiploidFitness_nonneg {s : ℝ} (hs : 0 ≤ s) (i j : Fin 4) :
    0 ≤ additiveDiploidFitness s i j := by
  unfold additiveDiploidFitness additiveHapScore
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

private theorem additiveDiploidFitness_marginal (s : ℝ) (g : Gametes ℝ) (ht : g.total = 1)
    (i : Fin 4) :
    marginalFit (additiveDiploidFitness s) (vector g) i =
      1 + s * (additiveHapScore i + g.pA + g.pB) := by
  have hx : g.x22 = 1 - g.x11 - g.x12 - g.x21 := by
    unfold Gametes.total at ht; linarith
  fin_cases i <;>
    simp [marginalFit, Fin.sum_univ_four, additiveDiploidFitness, additiveHapScore,
      vector, Gametes.pA, Gametes.pB, hx] <;> ring

private theorem additiveDiploidFitness_mean (s : ℝ) (g : Gametes ℝ) (ht : g.total = 1) :
    multiMeanFit (additiveDiploidFitness s) (vector g) = 1 + 2 * s * (g.pA + g.pB) := by
  have hx : g.x22 = 1 - g.x11 - g.x12 - g.x21 := by
    unfold Gametes.total at ht; linarith
  rw [multiMeanFit, Fin.sum_univ_four]
  simp_rw [additiveDiploidFitness_marginal s g ht]
  simp [additiveHapScore, vector, Gametes.pA, Gametes.pB, hx]
  ring

private theorem additiveDiploidFitness_mean_pos {s : ℝ} (hs : 0 ≤ s) {g : Gametes ℝ}
    (hg : ∀ i, 0 ≤ vector g i) (ht : g.total = 1) :
    0 < multiMeanFit (additiveDiploidFitness s) (vector g) := by
  rw [additiveDiploidFitness_mean s g ht]
  have h0 : 0 ≤ g.x11 := hg 0
  have h1 : 0 ≤ g.x12 := hg 1
  have h2 : 0 ≤ g.x21 := hg 2
  have hpA : 0 ≤ g.pA := add_nonneg h0 h1
  have hpB : 0 ≤ g.pB := add_nonneg h0 h2
  nlinarith

private theorem diploidCoupling_nonneg {g : Gametes ℝ} (hg : ∀ i, 0 ≤ vector g i) :
    0 ≤ diploidCoupling g := by
  have h0 : 0 ≤ g.x11 := hg 0
  have h1 : 0 ≤ g.x12 := hg 1
  have h2 : 0 ≤ g.x21 := hg 2
  have h3 : 0 ≤ g.x22 := hg 3
  unfold diploidCoupling
  positivity

/-- One-generation focal allele frequency under additive diploid selection and recombination. -/
theorem additiveDiploidStep_pB {s : ℝ} (hs : 0 ≤ s) (r : ℝ) {g : Gametes ℝ}
    (hg : ∀ i, 0 ≤ vector g i) (ht : g.total = 1) :
    (TwoLocusSelection.step (additiveDiploidFitness s) r g).pB =
      g.pB + s * diploidCoupling g / (1 + 2 * s * (g.pA + g.pB)) := by
  rw [(step_alleles (additiveDiploidFitness s) r g).2]
  have hpos : 0 < multiMeanFit (additiveDiploidFitness s) (vector g) :=
    additiveDiploidFitness_mean_pos hs hg ht
  have hmean := additiveDiploidFitness_mean s g ht
  have hx : g.x22 = 1 - g.x11 - g.x12 - g.x21 := by
    unfold Gametes.total at ht; linarith
  have hden : 1 + 2 * s * (g.pA + g.pB) ≠ 0 := by linarith
  simp only [Gametes.pA, Gametes.pB] at hden
  simp only [selected, fromVector, Gametes.pB, multiSelStep,
    additiveDiploidFitness_marginal s g ht, hmean]
  simp only [vector, additiveHapScore, Matrix.cons_val_zero,
    Matrix.cons_val, diploidCoupling, Gametes.pA, hx]
  rw [← add_div, div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  ring

/-- Next-generation gamete probabilities in the additive recombining diploid model. -/
noncomputable def diploidRecombGametes (M : ℕ) (s r : ℝ) (a : AlleleCounts M 4) :
    Gametes ℝ :=
  TwoLocusSelection.step (additiveDiploidFitness s) r (countGametes M a)

private theorem countGametes_nonneg (M : ℕ) (a : AlleleCounts M 4) (i : Fin 4) :
    0 ≤ vector (countGametes M a) i := by
  fin_cases i <;> exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The next-generation gamete vector lies on the 4-haplotype probability simplex. -/
theorem diploidRecombGametes_dist {M : ℕ} (hM : 0 < M) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (a : AlleleCounts M 4) :
    (∀ i, 0 ≤ vector (diploidRecombGametes M s r a) i) ∧
      (diploidRecombGametes M s r a).total = 1 := by
  have hg := countGametes_nonneg M a
  have ht := count_gametes_total M hM a
  refine step_simplex (additiveDiploidFitness s) r (countGametes M a) hg ht
    (additiveDiploidFitness_nonneg hs) (additiveDiploidFitness_symm s) ?_ hr0 hr1
    (additiveDiploidFitness_mean_pos hs hg ht)
  simp [additiveDiploidFitness, additiveHapScore]
  norm_num

/-- Four-haplotype additive diploid Wright–Fisher Markov chain with recombination `r`. -/
noncomputable def diploidTwoLocusChain (N : ℕ) (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) : FinChain (AlleleCounts (2 * N) 4) where
  P a b := samplingKernel (2 * N) (diploidRecombGametes (2 * N) s r a) b
  nonneg a b :=
    let hd := diploidRecombGametes_dist (by omega) hs hr0 hr1 a
    (sampling_kernel_distribution (2 * N) _ hd.1 hd.2).1 b
  row_sum a :=
    let hd := diploidRecombGametes_dist (by omega) hs hr0 hr1 a
    (sampling_kernel_distribution (2 * N) _ hd.1 hd.2).2

/-- Focal allele (`B`) frequency `(n_AB + n_aB) / M` of a four-haplotype count state. -/
noncomputable def focalAlleleFreq {M : ℕ} (a : AlleleCounts M 4) : ℝ :=
  ((a.val 0 : ℝ) + (a.val 2 : ℝ)) / M

private theorem focalAlleleFreq_eq_pB {M : ℕ} (a : AlleleCounts M 4) :
    focalAlleleFreq a = (countGametes M a).pB := by
  unfold focalAlleleFreq countGametes fromVector Gametes.pB
  simp [add_div]

private theorem focalAlleleFreq_mem {M : ℕ} (hM : 0 < M) (a : AlleleCounts M 4) :
    focalAlleleFreq a ∈ Set.Icc (0 : ℝ) 1 := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨by unfold focalAlleleFreq; positivity, ?_⟩
  unfold focalAlleleFreq
  rw [div_le_one hMR]
  have hsum := a.sum_real
  norm_num [Fin.sum_univ_four] at hsum
  have h1 : (0 : ℝ) ≤ a.val 1 := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ a.val 3 := Nat.cast_nonneg _
  linarith

private theorem allocation_marginal_general (M : ℕ) (g : Gametes ℝ) (ht : g.total = 1)
    (t : Fin M) (l : Fin 4) :
    (∑ ω : Fin M → Fin 4, if ω t = l then allocationWeight M g ω else 0) =
      vector g l := by
  classical
  let p : Fin 4 → ℝ := vector g
  let f : Fin M → Fin 4 → ℝ := fun i c =>
    if i = t then (if c = l then p c else 0) else p c
  have hp : (∑ c : Fin 4, p c) = 1 := by
    simpa [p, vector, Fin.sum_univ_four, Gametes.total, add_assoc] using ht
  have hprod (ω : Fin M → Fin 4) :
      (∏ i : Fin M, f i (ω i)) = if ω t = l then allocationWeight M g ω else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (ω i)) (mem_univ t)]
    have her : (∏ i ∈ Finset.univ.erase t, f i (ω i)) =
        ∏ i ∈ Finset.univ.erase t, p (ω i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [f, ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [her]
    by_cases hω : ω t = l
    · simpa [f, hω, p, allocationWeight] using
        Finset.mul_prod_erase Finset.univ (fun i => p (ω i)) (mem_univ t)
    · simp [f, hω]
  have hf (i : Fin M) : (∑ c : Fin 4, f i c) = if i = t then p l else 1 := by
    by_cases hi : i = t
    · subst i; simp [f]
    · simp [f, hi, hp]
  calc
    _ = ∑ ω : Fin M → Fin 4, ∏ i : Fin M, f i (ω i) :=
      Finset.sum_congr rfl fun ω _ => (hprod ω).symm
    _ = ∏ i : Fin M, ∑ c : Fin 4, f i c := (Fintype.prod_sum f).symm
    _ = p l := by simp_rw [hf]; simp

private theorem samplingExpectation_coord (M : ℕ) (g : Gametes ℝ) (ht : g.total = 1)
    (l : Fin 4) :
    samplingExpectation M g (fun b => (b.val l : ℝ)) = M * vector g l := by
  have hcount (ω : Fin M → Fin 4) :
      ((wfAlleleAllocationCounts M 4 ω).val l : ℝ) =
        ∑ t : Fin M, if ω t = l then (1 : ℝ) else 0 := by
    have hn : (wfAlleleAllocationCounts M 4 ω).val l =
        ∑ t : Fin M, if ω t = l then 1 else 0 := by
      rw [wfAlleleAllocationCounts_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hn
  calc
    _ = ∑ ω : Fin M → Fin 4, allocationWeight M g ω *
          ((wfAlleleAllocationCounts M 4 ω).val l : ℝ) :=
      sampling_expectation_allocation M g _
    _ = ∑ t : Fin M, ∑ ω : Fin M → Fin 4,
          if ω t = l then allocationWeight M g ω else 0 := by
      simp_rw [hcount, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
    _ = ∑ _t : Fin M, vector g l :=
      Finset.sum_congr rfl fun t _ => allocation_marginal_general M g ht t l
    _ = M * vector g l := by simp

/-- Exact one-generation expected focal frequency in the recombining diploid chain. -/
theorem diploidTwoLocusChain_expect_focalFreq {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (a : AlleleCounts (2 * N) 4) :
    (diploidTwoLocusChain N hN hs hr0 hr1).expect focalAlleleFreq a =
      focalAlleleFreq a +
        s * diploidCoupling (countGametes (2 * N) a) /
          (1 + 2 * s * ((countGametes (2 * N) a).pA + (countGametes (2 * N) a).pB)) := by
  have hM : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) hN
  let g' := diploidRecombGametes (2 * N) s r a
  have hgt : g'.total = 1 := (diploidRecombGametes_dist (by omega) hs hr0 hr1 a).2
  have hexp : (diploidTwoLocusChain N hN hs hr0 hr1).expect focalAlleleFreq a = g'.pB := by
    change samplingExpectation (2 * N) g' focalAlleleFreq = g'.pB
    unfold samplingExpectation focalAlleleFreq
    have hsplit : (∑ b : AlleleCounts (2 * N) 4,
        samplingKernel (2 * N) g' b * (((b.val 0 : ℝ) + (b.val 2 : ℝ)) / (2 * N : ℕ))) =
        (samplingExpectation (2 * N) g' (fun b => (b.val 0 : ℝ)) +
          samplingExpectation (2 * N) g' (fun b => (b.val 2 : ℝ))) / (2 * N : ℕ) := by
      unfold samplingExpectation
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun b _ => ?_
      ring
    rw [hsplit, samplingExpectation_coord (2 * N) g' hgt 0,
      samplingExpectation_coord (2 * N) g' hgt 2]
    have hpb : g'.pB = vector g' 0 + vector g' 2 := rfl
    rw [hpb]
    field_simp [hM.ne']
  rw [hexp, focalAlleleFreq_eq_pB]
  exact additiveDiploidStep_pB hs r (countGametes_nonneg (2 * N) a)
    (count_gametes_total (2 * N) (by omega) a)

/-- Focal allele frequency is subharmonic for every `s ≥ 0` and `r ∈ [0, 1/2]`. -/
theorem diploidTwoLocusChain_focalFreq_subharmonic {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (a : AlleleCounts (2 * N) 4) :
    focalAlleleFreq a ≤ (diploidTwoLocusChain N hN hs hr0 hr1).expect focalAlleleFreq a := by
  rw [diploidTwoLocusChain_expect_focalFreq hN hs hr0 hr1 a]
  have hg := countGametes_nonneg (2 * N) a
  have ht := count_gametes_total (2 * N) (by omega) a
  have hc := diploidCoupling_nonneg hg
  have hden := additiveDiploidFitness_mean_pos hs hg ht
  rw [additiveDiploidFitness_mean s _ ht] at hden
  have hterm : 0 ≤ s * diploidCoupling (countGametes (2 * N) a) /
      (1 + 2 * s * ((countGametes (2 * N) a).pA + (countGametes (2 * N) a).pB)) :=
    div_nonneg (mul_nonneg hs hc) hden.le
  linarith

/-- Full repulsion state `(0, N, N, 0)` with equal `Ab` and `aB` counts. -/
def diploidFullRepulsionState (N : ℕ) : AlleleCounts (2 * N) 4 :=
  ⟨![0, N, N, 0], Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_four]; omega, by simp⟩⟩

/-- State `(1, 0, 0, 2N - 1)` carrying one double-beneficial `AB` and `2N - 1` `ab` copies. -/
def singleRecombState (N : ℕ) (hN : 0 < N) : AlleleCounts (2 * N) 4 :=
  ⟨![1, 0, 0, 2 * N - 1],
    Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_four]; omega, by simp⟩⟩

private theorem focalAlleleFreq_fullRepulsion {N : ℕ} (hN : 0 < N) :
    focalAlleleFreq (diploidFullRepulsionState N) = 1 / 2 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold focalAlleleFreq diploidFullRepulsionState
  simp [Nat.cast_mul]
  field_simp [hNr]

private theorem diploidRecombGametes_fullRepulsion {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    diploidRecombGametes (2 * N) s r (diploidFullRepulsionState N) =
      ⟨r / 4, (2 - r) / 4, (2 - r) / 4, r / 4⟩ := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcg : countGametes (2 * N) (diploidFullRepulsionState N) = ⟨0, 1 / 2, 1 / 2, 0⟩ := by
    unfold countGametes diploidFullRepulsionState fromVector
    congr 1 <;> simp [Nat.cast_mul] <;> field_simp [hNr]
  unfold diploidRecombGametes
  rw [hcg]
  have hden : 1 + 2 * s ≠ 0 := by linarith
  unfold TwoLocusSelection.step fromVector
  congr 1 <;>
    simp [vector, marginalFit, multiMeanFit, Fin.sum_univ_four,
      additiveDiploidFitness, additiveHapScore, TwoLocusSelection.sign, Gametes.D] <;>
    field_simp [hden] <;> ring

private theorem fullRepulsion_jump_singleRecomb_pos {N : ℕ} (hN : 0 < N)
    {s r : ℝ} (hs : 0 ≤ s) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    0 < (diploidTwoLocusChain N hN hs hr0.le hr1).P
      (diploidFullRepulsionState N) (singleRecombState N hN) := by
  change 0 < samplingKernel (2 * N)
    (diploidRecombGametes (2 * N) s r (diploidFullRepulsionState N)) (singleRecombState N hN)
  rw [diploidRecombGametes_fullRepulsion hN hs r]
  let g0 : Gametes ℝ := ⟨r / 4, (2 - r) / 4, (2 - r) / 4, r / 4⟩
  let ω0 : Fin (2 * N) → Fin 4 := fun t => if t.val = 0 then 0 else 3
  have hω0 : wfAlleleAllocationCounts (2 * N) 4 ω0 = singleRecombState N hN := by
    apply Subtype.ext
    funext l
    rw [wfAlleleAllocationCounts_apply]
    fin_cases l
    · have hflt : (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 0) = {⟨0, by omega⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ω0]
        constructor
        · intro ht
          by_cases h0 : t.val = 0
          · exact Fin.ext h0
          · simp [h0] at ht
        · intro ht
          subst ht
          simp
      change (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 0).card = 1
      rw [hflt, Finset.card_singleton]
    · have hflt : (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 1) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, ω0]
        split_ifs <;> decide
      change (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 1).card = 0
      rw [hflt, Finset.card_empty]
    · have hflt : (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 2) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, ω0]
        split_ifs <;> decide
      change (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 2).card = 0
      rw [hflt, Finset.card_empty]
    · have hflt : (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 3) =
          Finset.univ.erase ⟨0, by omega⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ω0]
        constructor
        · intro ht
          refine ⟨fun h => ?_, trivial⟩
          subst h; simp at ht
        · rintro ⟨h, _⟩
          have hne : t.val ≠ 0 := fun hv => h (Fin.ext hv)
          simp [hne]
      change (Finset.univ.filter fun t : Fin (2 * N) => ω0 t = 3).card = 2 * N - 1
      rw [hflt, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hwt : 0 < allocationWeight (2 * N) g0 ω0 := by
    unfold allocationWeight
    refine Finset.prod_pos fun t _ => ?_
    dsimp only [ω0, g0, vector]
    split_ifs <;> simp <;> linarith
  have hterm : 0 < if wfAlleleAllocationCounts (2 * N) 4 ω0 = singleRecombState N hN
      then allocationWeight (2 * N) g0 ω0 else 0 := by
    rw [ite_eq_left hω0]
    exact hwt
  unfold samplingKernel
  refine hterm.trans_le (Finset.single_le_sum
    (f := fun ω => if wfAlleleAllocationCounts (2 * N) 4 ω = singleRecombState N hN
      then allocationWeight (2 * N) g0 ω else 0)
    (fun ω _ => ?_) (mem_univ ω0))
  split_ifs
  · refine Finset.prod_nonneg fun t _ => ?_
    have : ∀ i, 0 ≤ vector g0 i := by
      intro i; fin_cases i <;> simp [g0, vector] <;> linarith
    exact this (ω t)
  · exact le_rfl

/-- Two generations from full repulsion push expected focal frequency strictly above `1/2`. -/
theorem diploidTwoLocusChain_expect2_fullRepulsion_gt_half {N : ℕ} (hN : 0 < N)
    {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    (1 / 2 : ℝ) < (diploidTwoLocusChain N hN hs.le hr0.le hr1).expectN 2
      focalAlleleFreq (diploidFullRepulsionState N) := by
  let C := diploidTwoLocusChain N hN hs.le hr0.le hr1
  let x0 := diploidFullRepulsionState N
  let y0 := singleRecombState N hN
  have h1 : C.expect focalAlleleFreq x0 = 1 / 2 := by
    rw [diploidTwoLocusChain_expect_focalFreq hN hs.le hr0.le hr1 x0,
      focalAlleleFreq_fullRepulsion hN]
    have hcg : diploidCoupling (countGametes (2 * N) x0) = 0 := by
      unfold diploidCoupling countGametes fromVector x0 diploidFullRepulsionState
      simp
    rw [hcg]
    ring
  have h2 : C.expectN 2 focalAlleleFreq x0 =
      C.expect focalAlleleFreq x0 +
        ∑ y, C.P x0 y * (C.expect focalAlleleFreq y - focalAlleleFreq y) := by
    rw [C.expectN_succ, C.expectN_one, C.expect_apply, C.expect_apply, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => by ring
  have hterm_nn (y : AlleleCounts (2 * N) 4) :
      0 ≤ C.P x0 y * (C.expect focalAlleleFreq y - focalAlleleFreq y) :=
    mul_nonneg (C.nonneg x0 y)
      (sub_nonneg.mpr (diploidTwoLocusChain_focalFreq_subharmonic hN hs.le hr0.le hr1 y))
  have hy0_drift : 0 < C.expect focalAlleleFreq y0 - focalAlleleFreq y0 := by
    rw [diploidTwoLocusChain_expect_focalFreq hN hs.le hr0.le hr1 y0]
    have hM : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) hN
    have h2N : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * N - 1 by omega)
    have hcpos : 0 < diploidCoupling (countGametes (2 * N) y0) := by
      unfold diploidCoupling countGametes fromVector y0 singleRecombState
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.cast_one, Nat.cast_zero, zero_div]
      have h1_pos : (0 : ℝ) < (1 : ℝ) / (2 * N : ℕ) := div_pos zero_lt_one hM
      have h3_pos : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) / (2 * N : ℕ) := div_pos h2N hM
      nlinarith [mul_pos h1_pos h3_pos]
    have hden := additiveDiploidFitness_mean_pos hs.le
      (countGametes_nonneg (2 * N) y0) (count_gametes_total (2 * N) (by omega) y0)
    rw [additiveDiploidFitness_mean s _ (count_gametes_total (2 * N) (by omega) y0)] at hden
    have hpos : 0 < s * diploidCoupling (countGametes (2 * N) y0) /
        (1 + 2 * s * ((countGametes (2 * N) y0).pA + (countGametes (2 * N) y0).pB)) :=
      div_pos (mul_pos hs hcpos) hden
    linarith
  have hy0_term : 0 < C.P x0 y0 * (C.expect focalAlleleFreq y0 - focalAlleleFreq y0) :=
    mul_pos (fullRepulsion_jump_singleRecomb_pos hN hs.le hr0 hr1) hy0_drift
  have hsum_pos : 0 < ∑ y, C.P x0 y * (C.expect focalAlleleFreq y - focalAlleleFreq y) :=
    hy0_term.trans_le (Finset.single_le_sum (fun y _ => hterm_nn y) (mem_univ y0))
  change 1 / 2 < C.expectN 2 focalAlleleFreq x0
  linarith

/-- States where the focal allele `B` is fixed (`n_AB + n_aB = 2N`). -/
def focalFixSet (N : ℕ) : Finset (AlleleCounts (2 * N) 4) :=
  Finset.univ.filter fun a => a.val 0 + a.val 2 = 2 * N

/-- States where the focal allele `B` is lost (`n_AB + n_aB = 0`). -/
def focalLossSet (N : ℕ) : Finset (AlleleCounts (2 * N) 4) :=
  Finset.univ.filter fun a => a.val 0 + a.val 2 = 0

private def monomorphicHapState (N : ℕ) (i : Fin 4) : AlleleCounts (2 * N) 4 :=
  ⟨fun j => if j = i then 2 * N else 0,
    Finset.mem_piAntidiag.mpr ⟨by simp, by simp⟩⟩

private theorem focalFixSet_closed {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (diploidTwoLocusChain N hN hs hr0 hr1).IsClosedSet (focalFixSet N) := by
  intro a ha b hb
  have ha' : a.val 0 + a.val 2 = 2 * N := (Finset.mem_filter.mp ha).2
  have haSum := a.sum
  rw [Fin.sum_univ_four] at haSum
  have ha1 : a.val 1 = 0 := by omega
  have ha3 : a.val 3 = 0 := by omega
  have hx12 : (countGametes (2 * N) a).x12 = 0 := by
    change (a.val 1 : ℝ) / (2 * N : ℕ) = 0; simp [ha1]
  have hx22 : (countGametes (2 * N) a).x22 = 0 := by
    change (a.val 3 : ℝ) / (2 * N : ℕ) = 0; simp [ha3]
  have hg' : vector (diploidRecombGametes (2 * N) s r a) 1 = 0 ∧
      vector (diploidRecombGametes (2 * N) s r a) 3 = 0 := by
    unfold diploidRecombGametes TwoLocusSelection.step fromVector
    simp [vector, Gametes.D, hx12, hx22]
  have hb' : b.val 0 + b.val 2 ≠ 2 * N := by
    intro h; exact hb (Finset.mem_filter.mpr ⟨mem_univ b, h⟩)
  have hbSum := b.sum
  rw [Fin.sum_univ_four] at hbSum
  have hb13 : 0 < b.val 1 ∨ 0 < b.val 3 := by omega
  change samplingKernel (2 * N) (diploidRecombGametes (2 * N) s r a) b = 0
  unfold samplingKernel
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with hω
  · unfold allocationWeight
    have hex : ∃ t : Fin (2 * N), ω t = 1 ∨ ω t = 3 := by
      rcases hb13 with h1 | h3
      · rw [← hω, wfAlleleAllocationCounts_apply] at h1
        obtain ⟨t, ht⟩ := Finset.card_pos.mp h1
        exact ⟨t, Or.inl (Finset.mem_filter.mp ht).2⟩
      · rw [← hω, wfAlleleAllocationCounts_apply] at h3
        obtain ⟨t, ht⟩ := Finset.card_pos.mp h3
        exact ⟨t, Or.inr (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t, ht | ht⟩ := hex
    · exact Finset.prod_eq_zero (mem_univ t) (by rw [ht]; exact hg'.1)
    · exact Finset.prod_eq_zero (mem_univ t) (by rw [ht]; exact hg'.2)
  · rfl

private theorem focalLossSet_closed {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (diploidTwoLocusChain N hN hs hr0 hr1).IsClosedSet (focalLossSet N) := by
  intro a ha b hb
  have ha' : a.val 0 + a.val 2 = 0 := (Finset.mem_filter.mp ha).2
  have ha0 : a.val 0 = 0 := by omega
  have ha2 : a.val 2 = 0 := by omega
  have hx11 : (countGametes (2 * N) a).x11 = 0 := by
    change (a.val 0 : ℝ) / (2 * N : ℕ) = 0; simp [ha0]
  have hx21 : (countGametes (2 * N) a).x21 = 0 := by
    change (a.val 2 : ℝ) / (2 * N : ℕ) = 0; simp [ha2]
  have hg' : vector (diploidRecombGametes (2 * N) s r a) 0 = 0 ∧
      vector (diploidRecombGametes (2 * N) s r a) 2 = 0 := by
    unfold diploidRecombGametes TwoLocusSelection.step fromVector
    simp [vector, Gametes.D, hx11, hx21]
  have hb' : b.val 0 + b.val 2 ≠ 0 := by
    intro h; exact hb (Finset.mem_filter.mpr ⟨mem_univ b, h⟩)
  have hb02 : 0 < b.val 0 ∨ 0 < b.val 2 := by omega
  change samplingKernel (2 * N) (diploidRecombGametes (2 * N) s r a) b = 0
  unfold samplingKernel
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with hω
  · unfold allocationWeight
    have hex : ∃ t : Fin (2 * N), ω t = 0 ∨ ω t = 2 := by
      rcases hb02 with h0 | h2
      · rw [← hω, wfAlleleAllocationCounts_apply] at h0
        obtain ⟨t, ht⟩ := Finset.card_pos.mp h0
        exact ⟨t, Or.inl (Finset.mem_filter.mp ht).2⟩
      · rw [← hω, wfAlleleAllocationCounts_apply] at h2
        obtain ⟨t, ht⟩ := Finset.card_pos.mp h2
        exact ⟨t, Or.inr (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t, ht | ht⟩ := hex
    · exact Finset.prod_eq_zero (mem_univ t) (by rw [ht]; exact hg'.1)
    · exact Finset.prod_eq_zero (mem_univ t) (by rw [ht]; exact hg'.2)
  · rfl

private theorem focalBoundary_reaches {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (diploidTwoLocusChain N hN hs hr0 hr1).Reaches (focalFixSet N ∪ focalLossSet N) := by
  intro a
  let g' := diploidRecombGametes (2 * N) s r a
  obtain ⟨hg0, hgt⟩ := diploidRecombGametes_dist (by omega) hs hr0 hr1 a
  have hsum : (∑ i : Fin 4, vector g' i) = 1 := by
    simpa [vector, Fin.sum_univ_four, Gametes.total, add_assoc] using hgt
  have hex : ∃ i : Fin 4, 0 < vector g' i := by
    by_contra h
    push Not at h
    have hz : (∑ i : Fin 4, vector g' i) = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hg0 i)
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨1, monomorphicHapState N i, ?_, ?_⟩
  · fin_cases i <;>
      simp [focalFixSet, focalLossSet, monomorphicHapState]
  · rw [FinChain.stepN_one]
    change 0 < samplingKernel (2 * N) g' (monomorphicHapState N i)
    let ω0 : Fin (2 * N) → Fin 4 := fun _ => i
    have hω0 : wfAlleleAllocationCounts (2 * N) 4 ω0 = monomorphicHapState N i := by
      apply Subtype.ext
      funext j
      rw [wfAlleleAllocationCounts_apply]
      by_cases hji : j = i
      · subst hji; simp [ω0, monomorphicHapState]
      · simp [ω0, monomorphicHapState, hji, Ne.symm hji]
    have hwt : 0 < allocationWeight (2 * N) g' ω0 :=
      Finset.prod_pos fun _ _ => hi
    have hterm : 0 < if wfAlleleAllocationCounts (2 * N) 4 ω0 = monomorphicHapState N i
        then allocationWeight (2 * N) g' ω0 else 0 := by
      rw [ite_eq_left hω0]
      exact hwt
    unfold samplingKernel
    refine hterm.trans_le (Finset.single_le_sum
      (f := fun ω => if wfAlleleAllocationCounts (2 * N) 4 ω = monomorphicHapState N i
        then allocationWeight (2 * N) g' ω else 0)
      (fun ω _ => ?_) (mem_univ ω0))
    split_ifs
    · exact Finset.prod_nonneg fun t _ => hg0 (ω t)
    · exact le_rfl

private theorem tendsto_expectN_focalFixation {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (x : AlleleCounts (2 * N) 4) :
    Tendsto (fun n => (diploidTwoLocusChain N hN hs hr0 hr1).expectN n focalAlleleFreq x)
      atTop (𝓝 ((diploidTwoLocusChain N hN hs hr0 hr1).enterProb (focalFixSet N) x)) := by
  let C := diploidTwoLocusChain N hN hs hr0 hr1
  have hFix := focalFixSet_closed hN hs hr0 hr1
  have hLoss := focalLossSet_closed hN hs hr0 hr1
  have hDisj : Disjoint (focalFixSet N) (focalLossSet N) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha0
    have h1 := (Finset.mem_filter.mp ha1).2
    have h0 := (Finset.mem_filter.mp ha0).2
    omega
  have hReach := focalBoundary_reaches hN hs hr0 hr1
  let g : AlleleCounts (2 * N) 4 → ℝ := focalAlleleFreq - C.enterProb (focalFixSet N)
  have hM : ((2 * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * N ≠ 0 by omega)
  have hz : ∀ a ∈ focalFixSet N ∪ focalLossSet N, g a = 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h0
    · have ha1 : a.val 0 + a.val 2 = 2 * N := (Finset.mem_filter.mp h1).2
      have hf : focalAlleleFreq a = 1 := by
        unfold focalAlleleFreq
        have : (a.val 0 : ℝ) + (a.val 2 : ℝ) = (2 * N : ℕ) := by exact_mod_cast ha1
        rw [this, div_self hM]
      change focalAlleleFreq a -
        (diploidTwoLocusChain N hN hs hr0 hr1).enterProb (focalFixSet N) a = 0
      rw [hf, hFix.enterProb_of_mem h1, sub_self]
    · have ha0 : a.val 0 + a.val 2 = 0 := (Finset.mem_filter.mp h0).2
      have hf : focalAlleleFreq a = 0 := by
        unfold focalAlleleFreq
        have : (a.val 0 : ℝ) + (a.val 2 : ℝ) = 0 := by exact_mod_cast ha0
        simp [this]
      change focalAlleleFreq a -
        (diploidTwoLocusChain N hN hs hr0 hr1).enterProb (focalFixSet N) a = 0
      rw [hf, hLoss.enterProb_of_mem_of_disjoint hDisj h0, sub_self]
  have hm (a : AlleleCounts (2 * N) 4) : |g a| ≤ 1 := by
    have hf := focalAlleleFreq_mem (by omega) a
    have hl := C.enterProb_nonneg (focalFixSet N) a
    have hu := C.enterProb_le_one (focalFixSet N) a
    change |focalAlleleFreq a - C.enterProb (focalFixSet N) a| ≤ 1
    exact abs_le.mpr ⟨by linarith [hf.1], by linarith [hf.2]⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    ((hFix.union hLoss).tendsto_survival hReach x)
  intro n
  have h := C.abs_expectN_le_survival hz hm n x
  change |C.expectN n (focalAlleleFreq - C.enterProb (focalFixSet N)) x| ≤ _ at h
  rw [C.expectN_sub_fun, hFix.enterProb_isHarmonic.expectN_eq n] at h
  simpa [C, Real.norm_eq_abs] using h

private theorem expectN_mono_of_subharmonic {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) {f : S → ℝ} (hf : ∀ x, f x ≤ C.expect f x) :
    ∀ {m n : ℕ}, m ≤ n → ∀ x, C.expectN m f x ≤ C.expectN n f x := by
  have hstep : ∀ k x, C.expectN k f x ≤ C.expectN (k + 1) f x := by
    intro k
    induction k with
    | zero => intro x; simpa [FinChain.expectN_zero, FinChain.expectN_one] using hf x
    | succ k ih =>
      intro x
      rw [C.expectN_succ, C.expectN_succ, C.expect_apply, C.expect_apply]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.nonneg x y)
  intro m n hmn x
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (hstep k x)

/-- At complete linkage (`r = 0`), focal fixation from full repulsion is identically `1/2`. -/
theorem diploidTwoLocusChain_fullRepulsion_fixation_r0 {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) :
    ((diploidTwoLocusChain N hN hs le_rfl (by norm_num)).pathLaw
        (diploidFullRepulsionState N)).real {ω | ∃ t, ω t ∈ focalFixSet N} = 1 / 2 := by
  let C := diploidTwoLocusChain N hN hs le_rfl (by norm_num)
  have hFix := focalFixSet_closed hN hs le_rfl (by norm_num)
  rw [hFix.pathLaw_enter_eq_enterProb]
  let S0 : Finset (AlleleCounts (2 * N) 4) :=
    Finset.univ.filter fun a => a.val 0 = 0 ∧ a.val 3 = 0
  have hS0_closed : C.IsClosedSet S0 := by
    intro a ha b hb
    obtain ⟨ha0, ha3⟩ := (Finset.mem_filter.mp ha).2
    have hx11 : (countGametes (2 * N) a).x11 = 0 := by
      change (a.val 0 : ℝ) / (2 * N : ℕ) = 0; simp [ha0]
    have hx22 : (countGametes (2 * N) a).x22 = 0 := by
      change (a.val 3 : ℝ) / (2 * N : ℕ) = 0; simp [ha3]
    have hg' : vector (diploidRecombGametes (2 * N) s 0 a) 0 = 0 ∧
        vector (diploidRecombGametes (2 * N) s 0 a) 3 = 0 := by
      unfold diploidRecombGametes TwoLocusSelection.step fromVector
      simp [vector, hx11, hx22]
    have hb03 : 0 < b.val 0 ∨ 0 < b.val 3 := by
      by_contra h
      push Not at h
      exact hb (Finset.mem_filter.mpr ⟨mem_univ b, by omega, by omega⟩)
    change samplingKernel (2 * N) (diploidRecombGametes (2 * N) s 0 a) b = 0
    unfold samplingKernel
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with hω
    · unfold allocationWeight
      have hex : ∃ t : Fin (2 * N), ω t = 0 ∨ ω t = 3 := by
        rcases hb03 with h0 | h3
        · rw [← hω, wfAlleleAllocationCounts_apply] at h0
          obtain ⟨t, ht⟩ := Finset.card_pos.mp h0
          exact ⟨t, Or.inl (Finset.mem_filter.mp ht).2⟩
        · rw [← hω, wfAlleleAllocationCounts_apply] at h3
          obtain ⟨t, ht⟩ := Finset.card_pos.mp h3
          exact ⟨t, Or.inr (Finset.mem_filter.mp ht).2⟩
      obtain ⟨t, ht | ht⟩ := hex
      · exact Finset.prod_eq_zero (mem_univ t) (by rw [ht]; exact hg'.1)
      · exact Finset.prod_eq_zero (mem_univ t) (by rw [ht]; exact hg'.2)
    · rfl
  have hconst : ∀ n : ℕ, ∀ a ∈ S0, C.expectN n focalAlleleFreq a = focalAlleleFreq a := by
    intro n
    induction n with
    | zero => intro a _; simp [FinChain.expectN_zero]
    | succ n ih =>
      intro a ha
      rw [C.expectN_succ, C.expect_apply]
      have hsub : ∑ y, C.P a y * C.expectN n focalAlleleFreq y =
          ∑ y, C.P a y * focalAlleleFreq y := by
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ S0
        · rw [ih y hy]
        · rw [hS0_closed a ha y hy, zero_mul, zero_mul]
      rw [hsub, ← C.expect_apply, diploidTwoLocusChain_expect_focalFreq hN hs le_rfl (by norm_num)]
      obtain ⟨ha0, ha3⟩ := (Finset.mem_filter.mp ha).2
      have hc : diploidCoupling (countGametes (2 * N) a) = 0 := by
        unfold diploidCoupling countGametes fromVector
        simp [ha0, ha3]
      rw [hc]
      ring
  have hx0 : diploidFullRepulsionState N ∈ S0 := by
    simp [S0, diploidFullRepulsionState]
  have hlim := tendsto_expectN_focalFixation hN hs le_rfl (by norm_num)
    (diploidFullRepulsionState N)
  have hlim' : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop
      (𝓝 (C.enterProb (focalFixSet N) (diploidFullRepulsionState N))) :=
    hlim.congr fun n => by rw [hconst n _ hx0, focalAlleleFreq_fullRepulsion hN]
  exact tendsto_nhds_unique hlim' tendsto_const_nhds

/-- Universal positive-recombination counterexample to carrying Durrett (2008), eq. (8.12),
to positive recombination in the finite additive diploid model: for every `N ≥ 1`, `s > 0`,
and `0 < r ≤ 1/2`, focal fixation from full repulsion strictly exceeds `1/2`. -/
theorem diploidTwoLocusChain_fullRepulsion_fixation_gt_half {N : ℕ} (hN : 0 < N)
    {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    (1 / 2 : ℝ) <
      ((diploidTwoLocusChain N hN hs.le hr0.le hr1).pathLaw
        (diploidFullRepulsionState N)).real {ω | ∃ t, ω t ∈ focalFixSet N} := by
  let C := diploidTwoLocusChain N hN hs.le hr0.le hr1
  have hFix := focalFixSet_closed hN hs.le hr0.le hr1
  rw [hFix.pathLaw_enter_eq_enterProb]
  have h2 := diploidTwoLocusChain_expect2_fullRepulsion_gt_half hN hs hr0 hr1
  have hmono : ∀ᶠ n : ℕ in atTop,
      C.expectN 2 focalAlleleFreq (diploidFullRepulsionState N) ≤
        C.expectN n focalAlleleFreq (diploidFullRepulsionState N) :=
    (eventually_ge_atTop 2).mono fun n hn =>
      expectN_mono_of_subharmonic C
        (diploidTwoLocusChain_focalFreq_subharmonic hN hs.le hr0.le hr1) hn _
  have hle : C.expectN 2 focalAlleleFreq (diploidFullRepulsionState N) ≤
      C.enterProb (focalFixSet N) (diploidFullRepulsionState N) :=
    ge_of_tendsto (tendsto_expectN_focalFixation hN hs.le hr0.le hr1 _) hmono
  exact lt_of_lt_of_le h2 hle

end Rhone.MarkovChain
