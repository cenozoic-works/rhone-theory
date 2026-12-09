/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LinkedSelection.HillRobertsonHaploid
public import Rhone.MarkovChain.MultinomialAllocation
public import Rhone.MarkovChain.FixationHarmonic

/-! # Positive recombination refutes no-recombination Hill–Robertson in haploid WF chains

Two-locus haploid Wright–Fisher chain with equal additive selection `s ≥ 0` and recombination
probability `r ∈ [0, 1]` on the four-haplotype count simplex `AlleleCounts N 4`
(indexed `0 = ab`, `1 = Ab`, `2 = aB`, `3 = AB`).

Under positive selection `s > 0` and positive recombination `r ∈ (0, 1]`, the focal allele
frequency `x_A = (n_Ab + n_AB) / N` is a strict submartingale on coupling states and stays a
submartingale everywhere. Consequently, from any full-repulsion initial state `(0, a, N - a, 0)`
with `0 < a < N` (`N ≥ 2`), the exact locus-1 fixation probability strictly exceeds `a / N`,
refuting both:
1. the transcribed zero-recombination diffusion formula
   `[1 - exp(-2σ(x₁ + x₂))] / [1 - exp(-2σ)] * x₁ / (x₁ + x₂)` for every `σ ≠ 0`, and
2. the finite zero-recombination equal-effect formulas (Wright–Fisher and Moran),

all of which evaluate identically to `a / N` when `x₁ + x₂ = 1`.

At `N = 2`, `s = 1/2`, `r = 1/2`, exact rational harmonic elimination yields the concrete witness
`P(A fixes | Ab = 1, aB = 1) = 84173 / 151775 > 1 / 2`.

Source: durrett2008, §8.3, Theorems 8.14–8.15, eqs. (8.11)–(8.12), pp. 334–336;
hill_robertson1966. -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset Filter MeasureTheory
open scoped Topology

/-- Additive equal-effect haplotype fitnesses for `0 = ab`, `1 = Ab`, `2 = aB`, `3 = AB`. -/
def twoLocusFitness (s : ℝ) (l : Fin 4) : ℝ :=
  match l.val with
  | 0 => 1
  | 1 => 1 + s
  | 2 => 1 + s
  | _ => 1 + 2 * s

theorem one_le_twoLocusFitness {s : ℝ} (hs : 0 ≤ s) (l : Fin 4) :
    1 ≤ twoLocusFitness s l := by
  fin_cases l <;> simp [twoLocusFitness] <;> linarith

theorem twoLocusFitness_pos {s : ℝ} (hs : 0 ≤ s) (l : Fin 4) :
    0 < twoLocusFitness s l :=
  lt_of_lt_of_le zero_lt_one (one_le_twoLocusFitness hs l)

/-- Total viability weight of a four-haplotype population state. -/
def twoLocusTotalWeight {N : ℕ} (s : ℝ) (c : AlleleCounts N 4) : ℝ :=
  ∑ l : Fin 4, (c.val l : ℝ) * twoLocusFitness s l

theorem twoLocusTotalWeight_pos {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (c : AlleleCounts N 4) : 0 < twoLocusTotalWeight s c := by
  have hle : (N : ℝ) ≤ twoLocusTotalWeight s c := by
    rw [← c.sum_real]
    refine Finset.sum_le_sum fun l _ => ?_
    calc
      (c.val l : ℝ) = (c.val l : ℝ) * 1 := (mul_one _).symm
      _ ≤ (c.val l : ℝ) * twoLocusFitness s l :=
        mul_le_mul_of_nonneg_left (one_le_twoLocusFitness hs l) (Nat.cast_nonneg _)
  exact lt_of_lt_of_le (by exact_mod_cast hN) hle

/-- Viability-weighted parent frequencies before recombination. -/
noncomputable def twoLocusSelected {N : ℕ} (s : ℝ) (c : AlleleCounts N 4) (l : Fin 4) : ℝ :=
  (c.val l : ℝ) * twoLocusFitness s l / twoLocusTotalWeight s c

theorem twoLocusSelected_nonneg {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (c : AlleleCounts N 4) (l : Fin 4) : 0 ≤ twoLocusSelected s c l :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (twoLocusFitness_pos hs l).le)
    (twoLocusTotalWeight_pos hN hs c).le

theorem sum_twoLocusSelected {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (c : AlleleCounts N 4) : ∑ l : Fin 4, twoLocusSelected s c l = 1 := by
  unfold twoLocusSelected
  rw [← Finset.sum_div]
  exact div_self (twoLocusTotalWeight_pos hN hs c).ne'

/-- Post-selection, post-recombination offspring gamete probabilities.
With probability `1 - r` a single viability-weighted parent is cloned; with probability `r`
the two loci are drawn independently from the viability-weighted parent pool. -/
noncomputable def twoLocusGametes {N : ℕ} (s r : ℝ) (c : AlleleCounts N 4) (l : Fin 4) : ℝ :=
  let p := twoLocusSelected s c
  let pA := p 1 + p 3
  let pB := p 2 + p 3
  match l.val with
  | 0 => (1 - r) * p 0 + r * (1 - pA) * (1 - pB)
  | 1 => (1 - r) * p 1 + r * pA * (1 - pB)
  | 2 => (1 - r) * p 2 + r * (1 - pA) * pB
  | _ => (1 - r) * p 3 + r * pA * pB

theorem twoLocusGametes_nonneg {N : ℕ} (hN : 0 < N) {s r : ℝ} (hs : 0 ≤ s)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : AlleleCounts N 4) (l : Fin 4) :
    0 ≤ twoLocusGametes s r c l := by
  have hp0 := twoLocusSelected_nonneg hN hs c 0
  have hp1 := twoLocusSelected_nonneg hN hs c 1
  have hp2 := twoLocusSelected_nonneg hN hs c 2
  have hp3 := twoLocusSelected_nonneg hN hs c 3
  have hsum := sum_twoLocusSelected hN hs c
  rw [Fin.sum_univ_four] at hsum
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hpA0 : 0 ≤ twoLocusSelected s c 1 + twoLocusSelected s c 3 := by linarith
  have hpA1 : 0 ≤ 1 - (twoLocusSelected s c 1 + twoLocusSelected s c 3) := by linarith
  have hpB0 : 0 ≤ twoLocusSelected s c 2 + twoLocusSelected s c 3 := by linarith
  have hpB1 : 0 ≤ 1 - (twoLocusSelected s c 2 + twoLocusSelected s c 3) := by linarith
  fin_cases l
  · change 0 ≤ (1 - r) * twoLocusSelected s c 0 +
      r * (1 - (twoLocusSelected s c 1 + twoLocusSelected s c 3)) *
        (1 - (twoLocusSelected s c 2 + twoLocusSelected s c 3))
    positivity
  · change 0 ≤ (1 - r) * twoLocusSelected s c 1 +
      r * (twoLocusSelected s c 1 + twoLocusSelected s c 3) *
        (1 - (twoLocusSelected s c 2 + twoLocusSelected s c 3))
    positivity
  · change 0 ≤ (1 - r) * twoLocusSelected s c 2 +
      r * (1 - (twoLocusSelected s c 1 + twoLocusSelected s c 3)) *
        (twoLocusSelected s c 2 + twoLocusSelected s c 3)
    positivity
  · change 0 ≤ (1 - r) * twoLocusSelected s c 3 +
      r * (twoLocusSelected s c 1 + twoLocusSelected s c 3) *
        (twoLocusSelected s c 2 + twoLocusSelected s c 3)
    positivity

theorem sum_twoLocusGametes {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) (r : ℝ)
    (c : AlleleCounts N 4) : ∑ l : Fin 4, twoLocusGametes s r c l = 1 := by
  have hsum := sum_twoLocusSelected hN hs c
  rw [Fin.sum_univ_four] at hsum ⊢
  set p0 := twoLocusSelected s c 0
  set p1 := twoLocusSelected s c 1
  set p2 := twoLocusSelected s c 2
  set p3 := twoLocusSelected s c 3
  change ((1 - r) * p0 + r * (1 - (p1 + p3)) * (1 - (p2 + p3))) +
      ((1 - r) * p1 + r * (p1 + p3) * (1 - (p2 + p3))) +
      ((1 - r) * p2 + r * (1 - (p1 + p3)) * (p2 + p3)) +
      ((1 - r) * p3 + r * (p1 + p3) * (p2 + p3)) = 1
  linear_combination (1 - r) * hsum

theorem twoLocusGametes_focal_sum {N : ℕ} (s r : ℝ) (c : AlleleCounts N 4) :
    twoLocusGametes s r c 1 + twoLocusGametes s r c 3 =
      twoLocusSelected s c 1 + twoLocusSelected s c 3 := by
  set p1 := twoLocusSelected s c 1
  set p2 := twoLocusSelected s c 2
  set p3 := twoLocusSelected s c 3
  change ((1 - r) * p1 + r * (p1 + p3) * (1 - (p2 + p3))) +
      ((1 - r) * p3 + r * (p1 + p3) * (p2 + p3)) = p1 + p3
  ring

private theorem twoLocusGametes_focal_zero {N : ℕ} (s r : ℝ) (c : AlleleCounts N 4)
    (hz : c.val 1 + c.val 3 = 0) :
    twoLocusGametes s r c 1 = 0 ∧ twoLocusGametes s r c 3 = 0 := by
  have h1 : c.val 1 = 0 := by omega
  have h3 : c.val 3 = 0 := by omega
  have hp1 : twoLocusSelected s c 1 = 0 := by simp [twoLocusSelected, h1]
  have hp3 : twoLocusSelected s c 3 = 0 := by simp [twoLocusSelected, h3]
  constructor <;> simp [twoLocusGametes, hp1, hp3]

private theorem twoLocusGametes_focal_full {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) (r : ℝ)
    (c : AlleleCounts N 4) (hf : c.val 1 + c.val 3 = N) :
    twoLocusGametes s r c 0 = 0 ∧ twoLocusGametes s r c 2 = 0 := by
  have hsumN := c.sum
  rw [Fin.sum_univ_four] at hsumN
  have h0 : c.val 0 = 0 := by omega
  have h2 : c.val 2 = 0 := by omega
  have hp0 : twoLocusSelected s c 0 = 0 := by simp [twoLocusSelected, h0]
  have hp2 : twoLocusSelected s c 2 = 0 := by simp [twoLocusSelected, h2]
  have hsum := sum_twoLocusSelected hN hs c
  rw [Fin.sum_univ_four, hp0, hp2] at hsum
  have hpA : twoLocusSelected s c 1 + twoLocusSelected s c 3 = 1 := by linarith
  constructor <;> simp [twoLocusGametes, hp0, hp2, hpA]

/-- Two-locus haploid Wright–Fisher chain with additive equal-effect selection `s ≥ 0`
and recombination probability `r ∈ [0, 1]`. -/
noncomputable def twoLocusHaploidWFChain (N : ℕ) (hN : 0 < N) (s r : ℝ)
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : FinChain (AlleleCounts N 4) where
  P c d := (Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
    ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l
  nonneg c d := mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun l _ => pow_nonneg (twoLocusGametes_nonneg hN hs hr0 hr1 c l) _)
  row_sum c := by
    have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 4))
      (twoLocusGametes s r c) N
    rw [← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N)] at h
    calc
      (∑ d : AlleleCounts N 4,
          (Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
            ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l) =
          (∑ l : Fin 4, twoLocusGametes s r c l) ^ N := h.symm
      _ = 1 := by rw [sum_twoLocusGametes hN hs r c, one_pow]

/-- Frequency of the focal favoured allele `A` (haplotypes `Ab` and `AB`). -/
noncomputable def focalFreq {N : ℕ} (c : AlleleCounts N 4) : ℝ :=
  ((c.val 1 + c.val 3 : ℕ) : ℝ) / N

theorem focalFreq_mem {N : ℕ} (c : AlleleCounts N 4) :
    focalFreq c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold focalFreq; positivity, ?_⟩
  by_cases hN : N = 0
  · simp [focalFreq, hN]
  · have hsum := c.sum
    rw [Fin.sum_univ_four] at hsum
    have hle : c.val 1 + c.val 3 ≤ N := by omega
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)).2 (by exact_mod_cast hle)

/-- Boundary set where the focal allele `A` is fixed (`n_Ab + n_AB = N`). -/
def focalFixedSet (N : ℕ) : Finset (AlleleCounts N 4) :=
  Finset.univ.filter fun c => c.val 1 + c.val 3 = N

/-- Boundary set where the focal allele `A` is lost (`n_Ab + n_AB = 0`). -/
def focalLostSet (N : ℕ) : Finset (AlleleCounts N 4) :=
  Finset.univ.filter fun c => c.val 1 + c.val 3 = 0

/-- Monomorphic population with all `N` copies of haplotype `l₀`. -/
def monoHaplotypeState (N : ℕ) (l₀ : Fin 4) : AlleleCounts N 4 :=
  ⟨fun l => if l = l₀ then N else 0,
   Finset.mem_piAntidiag.mpr ⟨by simp, by simp⟩⟩

/-- Full-repulsion population with `a` copies of `Ab`, `N - a` copies of `aB`, and no `ab`/`AB`. -/
def fullRepulsionState {N : ℕ} (a : ℕ) (ha : a ≤ N) : AlleleCounts N 4 :=
  ⟨fun l => match l.val with
    | 0 => 0
    | 1 => a
    | 2 => N - a
    | _ => 0,
   Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_four]; omega, by simp⟩⟩

/-- Coupling population with `1` copy of `AB` and `N - 1` copies of `ab`. -/
def couplingState (N : ℕ) (hN : 2 ≤ N) : AlleleCounts N 4 :=
  ⟨fun l => match l.val with
    | 0 => N - 1
    | 1 => 0
    | 2 => 0
    | _ => 1,
   Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_four]; omega, by simp⟩⟩

private theorem multinomial_pos {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    0 < Nat.multinomial (Finset.univ : Finset ι) v := by
  rcases Nat.eq_zero_or_pos (Nat.multinomial Finset.univ v) with h0 | h0
  · exfalso
    have h := Nat.multinomial_spec Finset.univ v
    rw [h0, mul_zero] at h
    exact (Nat.factorial_pos _).ne' h.symm
  · exact h0

theorem focalFixedSet_isClosedSet {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (twoLocusHaploidWFChain N hN s r hs hr0 hr1).IsClosedSet (focalFixedSet N) := by
  intro c hc d hd
  have hcf : c.val 1 + c.val 3 = N := (Finset.mem_filter.mp hc).2
  have hdf : d.val 1 + d.val 3 ≠ N := fun h => hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsum := d.sum
  rw [Fin.sum_univ_four] at hsum
  have hq := twoLocusGametes_focal_full hN hs r c hcf
  change (Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
    ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l = 0
  rw [Fin.prod_univ_four]
  have hnz : d.val 0 ≠ 0 ∨ d.val 2 ≠ 0 := by omega
  rcases hnz with h0 | h2
  · simp [hq.1, zero_pow h0]
  · simp [hq.2, zero_pow h2]

theorem focalLostSet_isClosedSet {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (twoLocusHaploidWFChain N hN s r hs hr0 hr1).IsClosedSet (focalLostSet N) := by
  intro c hc d hd
  have hcz : c.val 1 + c.val 3 = 0 := (Finset.mem_filter.mp hc).2
  have hdz : d.val 1 + d.val 3 ≠ 0 := fun h => hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hq := twoLocusGametes_focal_zero s r c hcz
  change (Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
    ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l = 0
  rw [Fin.prod_univ_four]
  have hnz : d.val 1 ≠ 0 ∨ d.val 3 ≠ 0 := by omega
  rcases hnz with h1 | h3
  · simp [hq.1, zero_pow h1]
  · simp [hq.2, zero_pow h3]

theorem focalFixedSet_disjoint_focalLostSet {N : ℕ} (hN : 0 < N) :
    Disjoint (focalFixedSet N) (focalLostSet N) := by
  refine Finset.disjoint_left.mpr fun c hc1 hc0 => ?_
  have h1 : c.val 1 + c.val 3 = N := (Finset.mem_filter.mp hc1).2
  have h0 : c.val 1 + c.val 3 = 0 := (Finset.mem_filter.mp hc0).2
  omega

theorem reaches_focalBoundary {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (twoLocusHaploidWFChain N hN s r hs hr0 hr1).Reaches (focalFixedSet N ∪ focalLostSet N) := by
  intro c
  have hex : ∃ l₀ : Fin 4, 0 < twoLocusGametes s r c l₀ := by
    by_contra! hle
    have hsum : ∑ l : Fin 4, twoLocusGametes s r c l ≤ 0 :=
      Finset.sum_nonpos fun l _ => hle l
    rw [sum_twoLocusGametes hN hs r c] at hsum
    linarith
  obtain ⟨l₀, hl₀⟩ := hex
  refine ⟨1, monoHaplotypeState N l₀, ?_, ?_⟩
  · fin_cases l₀ <;>
      simp [monoHaplotypeState, focalFixedSet, focalLostSet]
  · rw [FinChain.stepN_one]
    change 0 < (Nat.multinomial (Finset.univ : Finset (Fin 4)) (monoHaplotypeState N l₀).val : ℝ) *
      ∏ l : Fin 4, twoLocusGametes s r c l ^ (monoHaplotypeState N l₀).val l
    have hprod : (∏ l : Fin 4, twoLocusGametes s r c l ^ (monoHaplotypeState N l₀).val l) =
        twoLocusGametes s r c l₀ ^ N := by
      rw [Finset.prod_eq_single l₀]
      · simp [monoHaplotypeState]
      · intro l _ hl
        simp [monoHaplotypeState, hl]
      · intro h; exact absurd (Finset.mem_univ l₀) h
    rw [hprod]
    exact mul_pos (Nat.cast_pos.mpr (multinomial_pos _)) (pow_pos hl₀ N)

private theorem multinomial_expect_eq_allocation (N K : ℕ) (q : Fin K → ℝ)
    (f : AlleleCounts N K → ℝ) :
    (∑ b : AlleleCounts N K,
      ((Nat.multinomial (Finset.univ : Finset (Fin K)) b.val : ℝ) * ∏ l, q l ^ b.val l) * f b) =
      ∑ ω : Fin N → Fin K, (∏ t, q (ω t)) * f (wfAlleleAllocationCounts N K ω) := by
  classical
  calc
    _ = ∑ b : AlleleCounts N K,
          (∑ ω : Fin N → Fin K,
            if wfAlleleAllocationCounts N K ω = b then ∏ t, q (ω t) else 0) * f b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sum_allocation_prod_eq_multinomial]
    _ = ∑ b : AlleleCounts N K,
          ∑ ω : Fin N → Fin K,
            if wfAlleleAllocationCounts N K ω = b then
              (∏ t, q (ω t)) * f (wfAlleleAllocationCounts N K ω)
            else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [h]
      · simp
    _ = ∑ ω : Fin N → Fin K,
          ∑ b : AlleleCounts N K,
            if wfAlleleAllocationCounts N K ω = b then
              (∏ t, q (ω t)) * f (wfAlleleAllocationCounts N K ω)
            else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp

private theorem multinomial_expect_count (N K : ℕ) (q : Fin K → ℝ) (hq : ∑ l, q l = 1)
    (l₀ : Fin K) :
    (∑ b : AlleleCounts N K,
      ((Nat.multinomial (Finset.univ : Finset (Fin K)) b.val : ℝ) * ∏ l, q l ^ b.val l) *
        (b.val l₀ : ℝ)) = (N : ℝ) * q l₀ := by
  classical
  rw [multinomial_expect_eq_allocation]
  have hcount (ω : Fin N → Fin K) :
      ((wfAlleleAllocationCounts N K ω).val l₀ : ℝ) =
        ∑ t : Fin N, if ω t = l₀ then (1 : ℝ) else 0 := by
    have hn : (wfAlleleAllocationCounts N K ω).val l₀ =
        ∑ t : Fin N, if ω t = l₀ then 1 else 0 := by
      rw [wfAlleleAllocationCounts_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hn
  calc
    _ = ∑ t : Fin N, ∑ ω : Fin N → Fin K,
          if ω t = l₀ then (∏ i : Fin N, q (ω i)) else 0 := by
      simp_rw [hcount, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      exact Finset.sum_comm
    _ = ∑ _t : Fin N, q l₀ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      let g : Fin N → Fin K → ℝ := fun i c =>
        if i = t then (if c = l₀ then q c else 0) else q c
      have hprod (ω : Fin N → Fin K) :
          (∏ i : Fin N, g i (ω i)) = if ω t = l₀ then (∏ i : Fin N, q (ω i)) else 0 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (ω i)) (Finset.mem_univ t)]
        have her : (∏ i ∈ Finset.univ.erase t, g i (ω i)) =
            ∏ i ∈ Finset.univ.erase t, q (ω i) :=
          Finset.prod_congr rfl fun i hi => by simp [g, (Finset.mem_erase.mp hi).1]
        rw [her]
        by_cases hω : ω t = l₀
        · simpa [g, hω] using
            Finset.mul_prod_erase Finset.univ (fun i => q (ω i)) (Finset.mem_univ t)
        · simp [g, hω]
      have hg (i : Fin N) : (∑ c : Fin K, g i c) = if i = t then q l₀ else 1 := by
        by_cases hi : i = t
        · subst i; simp [g]
        · simp [g, hi, hq]
      calc
        _ = ∑ ω : Fin N → Fin K, ∏ i : Fin N, g i (ω i) :=
          Finset.sum_congr rfl fun ω _ => (hprod ω).symm
        _ = ∏ i : Fin N, ∑ c : Fin K, g i c := (Fintype.prod_sum g).symm
        _ = q l₀ := by simp_rw [hg]; simp
    _ = (N : ℝ) * q l₀ := by simp

theorem twoLocusHaploidWFChain_expect_focalFreq {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : AlleleCounts N 4) :
    (twoLocusHaploidWFChain N hN s r hs hr0 hr1).expect focalFreq c =
      twoLocusSelected s c 1 + twoLocusSelected s c 3 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hq := sum_twoLocusGametes hN hs r c
  rw [FinChain.expect_apply]
  have hsplit : (∑ d : AlleleCounts N 4,
      (twoLocusHaploidWFChain N hN s r hs hr0 hr1).P c d * focalFreq d) =
      ((∑ d : AlleleCounts N 4,
        (twoLocusHaploidWFChain N hN s r hs hr0 hr1).P c d * (d.val 1 : ℝ)) +
       (∑ d : AlleleCounts N 4,
        (twoLocusHaploidWFChain N hN s r hs hr0 hr1).P c d * (d.val 3 : ℝ))) / (N : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold focalFreq
    push_cast
    ring
  rw [hsplit]
  have h1 := multinomial_expect_count N 4 (twoLocusGametes s r c) hq 1
  have h3 := multinomial_expect_count N 4 (twoLocusGametes s r c) hq 3
  change ((∑ d : AlleleCounts N 4,
      ((Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
        ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l) * (d.val 1 : ℝ)) +
     (∑ d : AlleleCounts N 4,
      ((Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
        ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l) * (d.val 3 : ℝ))) / (N : ℝ) = _
  rw [h1, h3, ← mul_add, mul_div_cancel_left₀ _ hNr, twoLocusGametes_focal_sum]

/-- Exact one-step focal frequency drift identity under additive equal-effect selection. -/
theorem twoLocusSelected_focal_sub_freq {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (c : AlleleCounts N 4) :
    twoLocusSelected s c 1 + twoLocusSelected s c 3 - focalFreq c =
      s * ((c.val 1 : ℝ) * c.val 0 + 2 * (c.val 3 : ℝ) * c.val 0 + (c.val 3 : ℝ) * c.val 2) /
        ((N : ℝ) * twoLocusTotalWeight s c) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hW : twoLocusTotalWeight s c ≠ 0 := (twoLocusTotalWeight_pos hN hs c).ne'
  have hsumN : (c.val 0 : ℝ) + c.val 1 + c.val 2 + c.val 3 = N := by
    simpa [Fin.sum_univ_four] using c.sum_real
  have hWexp : twoLocusTotalWeight s c =
      (c.val 0 : ℝ) + (c.val 1 : ℝ) * (1 + s) + (c.val 2 : ℝ) * (1 + s) +
        (c.val 3 : ℝ) * (1 + 2 * s) := by
    unfold twoLocusTotalWeight
    rw [Fin.sum_univ_four]
    simp [twoLocusFitness]
  unfold twoLocusSelected focalFreq
  push_cast
  have hf1 : twoLocusFitness s 1 = 1 + s := rfl
  have hf3 : twoLocusFitness s 3 = 1 + 2 * s := rfl
  rw [hf1, hf3]
  field_simp [hNr, hW]
  rw [hWexp, ← hsumN]
  ring

theorem twoLocusHaploidWFChain_subharmonic_focalFreq {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : AlleleCounts N 4) :
    focalFreq c ≤ (twoLocusHaploidWFChain N hN s r hs hr0 hr1).expect focalFreq c := by
  rw [twoLocusHaploidWFChain_expect_focalFreq hN hs hr0 hr1 c]
  have hdiff := twoLocusSelected_focal_sub_freq hN hs c
  have hnum : 0 ≤ s * ((c.val 1 : ℝ) * c.val 0 + 2 * (c.val 3 : ℝ) * c.val 0 +
      (c.val 3 : ℝ) * c.val 2) := by positivity
  have hden : 0 < (N : ℝ) * twoLocusTotalWeight s c :=
    mul_pos (by exact_mod_cast hN) (twoLocusTotalWeight_pos hN hs c)
  have hnn : 0 ≤ twoLocusSelected s c 1 + twoLocusSelected s c 3 - focalFreq c := by
    rw [hdiff]
    exact div_nonneg hnum hden.le
  linarith

private theorem expectedFocalFreq_tendsto_enterProb {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : AlleleCounts N 4) :
    Tendsto (fun n : ℕ =>
        (twoLocusHaploidWFChain N hN s r hs hr0 hr1).expectN n focalFreq c)
      atTop (𝓝 ((twoLocusHaploidWFChain N hN s r hs hr0 hr1).enterProb (focalFixedSet N) c)) := by
  let C := twoLocusHaploidWFChain N hN s r hs hr0 hr1
  have hA₁ := focalFixedSet_isClosedSet hN hs hr0 hr1
  have hA₀ := focalLostSet_isClosedSet hN hs hr0 hr1
  have hdis := focalFixedSet_disjoint_focalLostSet hN
  have hR := reaches_focalBoundary hN hs hr0 hr1
  let g : AlleleCounts N 4 → ℝ := focalFreq - C.enterProb (focalFixedSet N)
  have hz : ∀ a ∈ focalFixedSet N ∪ focalLostSet N, g a = 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha0
    · have hf : a.val 1 + a.val 3 = N := (Finset.mem_filter.mp ha1).2
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      change focalFreq a - C.enterProb (focalFixedSet N) a = 0
      rw [hA₁.enterProb_of_mem ha1, focalFreq, hf, div_self hNr, sub_self]
    · have h0 : a.val 1 + a.val 3 = 0 := (Finset.mem_filter.mp ha0).2
      change focalFreq a - C.enterProb (focalFixedSet N) a = 0
      rw [hA₀.enterProb_of_mem_of_disjoint hdis ha0, focalFreq, h0]
      simp
  have hm (d : AlleleCounts N 4) : |g d| ≤ 1 := by
    have hf := focalFreq_mem d
    have hl := C.enterProb_nonneg (focalFixedSet N) d
    have hu := C.enterProb_le_one (focalFixedSet N) d
    change |focalFreq d - C.enterProb (focalFixedSet N) d| ≤ 1
    exact abs_le.mpr ⟨by linarith [hf.1], by linarith [hf.2]⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) ?_ ((hA₁.union hA₀).tendsto_survival hR c)
  intro n
  have h := C.abs_expectN_le_survival hz hm n c
  change |C.expectN n (focalFreq - C.enterProb (focalFixedSet N)) c| ≤ _ at h
  rw [C.expectN_sub_fun, hA₁.enterProb_isHarmonic.expectN_eq n] at h
  simpa [C, Real.norm_eq_abs] using h

/-- Under additive equal-effect selection, focal fixation probability dominates initial focal
frequency at every state and every recombination probability `r ∈ [0, 1]`. -/
theorem focalFreq_le_enterProb {N : ℕ} (hN : 0 < N) {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : AlleleCounts N 4) :
    focalFreq c ≤
      (twoLocusHaploidWFChain N hN s r hs hr0 hr1).enterProb (focalFixedSet N) c := by
  let C := twoLocusHaploidWFChain N hN s r hs hr0 hr1
  have hstep : ∀ n : ℕ, ∀ d : AlleleCounts N 4, focalFreq d ≤ C.expectN n focalFreq d := by
    intro n
    induction n with
    | zero =>
      intro d
      simp [C.expectN_zero]
    | succ n ih =>
      intro d
      rw [C.expectN_succ]
      exact (twoLocusHaploidWFChain_subharmonic_focalFreq hN hs hr0 hr1 d).trans
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.nonneg d y))
  exact ge_of_tendsto' (expectedFocalFreq_tendsto_enterProb hN hs hr0 hr1 c) (fun n => hstep n c)

/-- The transcribed zero-recombination three-type diffusion fixation formula. -/
noncomputable def hillRobertsonTranscribedFormula (σ x₁ x₂ : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * σ * (x₁ + x₂)))) / (1 - Real.exp (-(2 * σ))) * (x₁ / (x₁ + x₂))

/-- When `x₁ + x₂ = 1` (no neutral `ab` background), the transcribed diffusion formula
evaluates to `x₁` for every nonzero `σ`. -/
theorem hillRobertsonTranscribedFormula_of_sum_one {σ x₁ x₂ : ℝ} (hσ : σ ≠ 0)
    (hsum : x₁ + x₂ = 1) :
    hillRobertsonTranscribedFormula σ x₁ x₂ = x₁ := by
  have hexp : Real.exp (-(2 * σ)) ≠ 1 := by
    intro h
    have h0 : -(2 * σ) = 0 := Real.exp_injective (h.trans Real.exp_zero.symm)
    exact hσ (by linarith)
  unfold hillRobertsonTranscribedFormula
  rw [hsum, mul_one, div_one, div_self (sub_ne_zero.mpr (Ne.symm hexp)), one_mul]

/-- When all `N` copies belong to the beneficial class (`n₁ + n₂ = N`), the finite
zero-recombination haploid Wright–Fisher fixation probability equals `a / N`. -/
theorem haploidLinkedFixation_full_beneficial {N : ℕ} (hN : 0 < N) (s : ℝ)
    (a : Fin (N + 1)) :
    haploidLinkedFixation s ⟨Fin.last N, a⟩ = (a.val : ℝ) / N := by
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  have hlast : haploidFixation s (Fin.last N) = 1 :=
    (boundary_parts hA hR).1.isClosedSet.enterProb_of_mem (by simp)
  rw [haploidLinkedFixation_eq hN s ⟨Fin.last N, a⟩, hlast, one_mul]
  simp [equalEffectRatio]

/-- For every census `N ≥ 2`, every full-repulsion start `(0, a, N - a, 0)` with `0 < a < N`,
every positive selection `s > 0`, and every positive recombination probability `r ∈ (0, 1]`,
the locus-1 fixation probability strictly exceeds `a / N`. -/
theorem hillRobertson_haploid_recombination_full_repulsion_gt_freq {N : ℕ} (hN : 2 ≤ N)
    {a : ℕ} (ha0 : 0 < a) (haN : a < N) {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let C := twoLocusHaploidWFChain N (by omega) s r hs.le hr0.le hr1
    let c₀ := fullRepulsionState a haN.le
    (a : ℝ) / N < C.enterProb (focalFixedSet N) c₀ ∧
      (a : ℝ) / N < (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet N} := by
  dsimp only
  have hNpos : 0 < N := by omega
  let C := twoLocusHaploidWFChain N hNpos s r hs.le hr0.le hr1
  let c₀ := fullRepulsionState a haN.le
  let c₁ := couplingState N hN
  have hA₁ := focalFixedSet_isClosedSet hNpos hs.le hr0.le hr1
  have hc₁_strict : focalFreq c₁ < C.enterProb (focalFixedSet N) c₁ := by
    have hdrift : focalFreq c₁ < C.expect focalFreq c₁ := by
      rw [twoLocusHaploidWFChain_expect_focalFreq hNpos hs.le hr0.le hr1 c₁]
      have hdiff := twoLocusSelected_focal_sub_freq hNpos hs.le c₁
      have hsub : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
      have hc1_0 : (c₁.val 0 : ℝ) = ((N - 1 : ℕ) : ℝ) := rfl
      have hc1_1 : (c₁.val 1 : ℝ) = 0 := by simp [c₁, couplingState]
      have hc1_2 : (c₁.val 2 : ℝ) = 0 := by simp [c₁, couplingState]
      have hc1_3 : (c₁.val 3 : ℝ) = 1 := by simp [c₁, couplingState]
      rw [hc1_0, hc1_1, hc1_2, hc1_3] at hdiff
      have hpos : 0 < s * (0 * ((N - 1 : ℕ) : ℝ) + 2 * 1 * ((N - 1 : ℕ) : ℝ) + 1 * 0) /
          ((N : ℝ) * twoLocusTotalWeight s c₁) := by
        have hW := twoLocusTotalWeight_pos hNpos hs.le c₁
        have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
        exact div_pos (by nlinarith) (mul_pos hNr hW)
      linarith
    have hexp : C.expect focalFreq c₁ ≤ C.expect (C.enterProb (focalFixedSet N)) c₁ :=
      Finset.sum_le_sum fun d _ =>
        mul_le_mul_of_nonneg_left (focalFreq_le_enterProb hNpos hs.le hr0.le hr1 d) (C.nonneg c₁ d)
    have hharm : C.expect (C.enterProb (focalFixedSet N)) c₁ = C.enterProb (focalFixedSet N) c₁ :=
      congrFun hA₁.enterProb_isHarmonic c₁
    linarith
  have hPpos : 0 < C.P c₀ c₁ := by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha0
    have hNaR : (0 : ℝ) < ((N - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - a by omega)
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hW : twoLocusTotalWeight s c₀ = (N : ℝ) * (1 + s) := by
      unfold twoLocusTotalWeight
      rw [Fin.sum_univ_four]
      have hcast : ((N - a : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) := Nat.cast_sub haN.le
      change ((0 : ℕ) : ℝ) * 1 + (a : ℝ) * (1 + s) + ((N - a : ℕ) : ℝ) * (1 + s) +
          ((0 : ℕ) : ℝ) * (1 + 2 * s) = _
      rw [Nat.cast_zero, hcast]
      ring
    have h1s : (0 : ℝ) < 1 + s := by linarith
    have hp0 : twoLocusSelected s c₀ 0 = 0 := by simp [twoLocusSelected, c₀, fullRepulsionState]
    have hp3 : twoLocusSelected s c₀ 3 = 0 := by simp [twoLocusSelected, c₀, fullRepulsionState]
    have hp1 : twoLocusSelected s c₀ 1 = (a : ℝ) / N := by
      unfold twoLocusSelected
      rw [hW]
      change (a : ℝ) * (1 + s) / ((N : ℝ) * (1 + s)) = (a : ℝ) / N
      field_simp [hNr.ne', h1s.ne']
    have hp2 : twoLocusSelected s c₀ 2 = ((N - a : ℕ) : ℝ) / N := by
      unfold twoLocusSelected
      rw [hW]
      change ((N - a : ℕ) : ℝ) * (1 + s) / ((N : ℝ) * (1 + s)) = ((N - a : ℕ) : ℝ) / N
      field_simp [hNr.ne', h1s.ne']
    have hcomp1 : 1 - (a : ℝ) / N = ((N - a : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub haN.le]
      field_simp [hNr.ne']
    have hcomp2 : 1 - ((N - a : ℕ) : ℝ) / N = (a : ℝ) / N := by
      rw [Nat.cast_sub haN.le]
      field_simp [hNr.ne']
      ring
    have hq0 : 0 < twoLocusGametes s r c₀ 0 := by
      change 0 < (1 - r) * twoLocusSelected s c₀ 0 +
        r * (1 - (twoLocusSelected s c₀ 1 + twoLocusSelected s c₀ 3)) *
          (1 - (twoLocusSelected s c₀ 2 + twoLocusSelected s c₀ 3))
      rw [hp0, hp1, hp2, hp3, add_zero, add_zero, hcomp1, hcomp2]
      positivity
    have hq3 : 0 < twoLocusGametes s r c₀ 3 := by
      change 0 < (1 - r) * twoLocusSelected s c₀ 3 +
        r * (twoLocusSelected s c₀ 1 + twoLocusSelected s c₀ 3) *
          (twoLocusSelected s c₀ 2 + twoLocusSelected s c₀ 3)
      rw [hp1, hp2, hp3, add_zero, add_zero]
      positivity
    change 0 < (Nat.multinomial (Finset.univ : Finset (Fin 4)) c₁.val : ℝ) *
      ∏ l : Fin 4, twoLocusGametes s r c₀ l ^ c₁.val l
    rw [Fin.prod_univ_four]
    change 0 < (Nat.multinomial (Finset.univ : Finset (Fin 4)) c₁.val : ℝ) *
      (twoLocusGametes s r c₀ 0 ^ (N - 1) * twoLocusGametes s r c₀ 1 ^ 0 *
        twoLocusGametes s r c₀ 2 ^ 0 * twoLocusGametes s r c₀ 3 ^ 1)
    simp only [pow_zero, mul_one, pow_one]
    exact mul_pos (Nat.cast_pos.mpr (multinomial_pos _)) (mul_pos (pow_pos hq0 _) hq3)
  have hfreq_c₀ : focalFreq c₀ = (a : ℝ) / N := by
    change ((a + 0 : ℕ) : ℝ) / N = (a : ℝ) / N
    simp
  have hzero_drift_c₀ : C.expect focalFreq c₀ = focalFreq c₀ := by
    rw [twoLocusHaploidWFChain_expect_focalFreq hNpos hs.le hr0.le hr1 c₀]
    have hdiff := twoLocusSelected_focal_sub_freq hNpos hs.le c₀
    have hc0_0 : (c₀.val 0 : ℝ) = 0 := by simp [c₀, fullRepulsionState]
    have hc0_3 : (c₀.val 3 : ℝ) = 0 := by simp [c₀, fullRepulsionState]
    rw [hc0_0, hc0_3] at hdiff
    simp only [mul_zero, add_zero, zero_mul, zero_div] at hdiff
    linarith
  have hstrict : (a : ℝ) / N < C.enterProb (focalFixedSet N) c₀ := by
    have hharm : C.expect (C.enterProb (focalFixedSet N)) c₀ = C.enterProb (focalFixedSet N) c₀ :=
      congrFun hA₁.enterProb_isHarmonic c₀
    rw [← hfreq_c₀, ← hzero_drift_c₀, ← hharm, FinChain.expect_apply, FinChain.expect_apply]
    exact Finset.sum_lt_sum
      (fun d _ => mul_le_mul_of_nonneg_left
        (focalFreq_le_enterProb hNpos hs.le hr0.le hr1 d) (C.nonneg c₀ d))
      ⟨c₁, Finset.mem_univ _, mul_lt_mul_of_pos_left hc₁_strict hPpos⟩
  exact ⟨hstrict, by rwa [hA₁.pathLaw_enter_eq_enterProb c₀]⟩

/-- Universal refutation of the transcribed no-recombination formula (and its finite haploid
Wright–Fisher and Moran zero-recombination counterparts) at every `N ≥ 2`, `s > 0`, `r ∈ (0, 1]`. -/
theorem hillRobertson_haploid_recombination_refutes_transcribed {N : ℕ} (hN : 2 ≤ N)
    {a : ℕ} (ha0 : 0 < a) (haN : a < N) {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {σ : ℝ} (hσ : σ ≠ 0) (s₀ : ℝ) :
    let C := twoLocusHaploidWFChain N (by omega) s r hs.le hr0.le hr1
    let c₀ := fullRepulsionState a haN.le
    let p := (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet N}
    hillRobertsonTranscribedFormula σ ((a : ℝ) / N) (((N - a : ℕ) : ℝ) / N) < p ∧
      haploidLinkedFixation s₀ ⟨Fin.last N, ⟨a, by simp [Fin.val_last]; omega⟩⟩ < p ∧
      moranFixProb N (1 + s) N * ((a : ℝ) / N) < p := by
  dsimp only
  have hNpos : 0 < N := by omega
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hgt := (hillRobertson_haploid_recombination_full_repulsion_gt_freq hN ha0 haN hs hr0 hr1).2
  have hsum : (a : ℝ) / N + ((N - a : ℕ) : ℝ) / N = 1 := by
    rw [Nat.cast_sub haN.le]
    field_simp [hNr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rwa [hillRobertsonTranscribedFormula_of_sum_one hσ hsum]
  · rw [haploidLinkedFixation_full_beneficial hNpos s₀ ⟨a, by simp; omega⟩]
    exact hgt
  · rw [moranFixProb_self hNpos (by linarith), one_mul]
    exact hgt

/-! ### Exact rational two-copy witness (`N = 2`, `s = 1/2`, `r = 1/2`) -/

private def finTwoEquivProd : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 where
  toFun ω := (ω 0, ω 1)
  invFun p := ![p.1, p.2]
  left_inv ω := by
    funext t
    fin_cases t <;> rfl
  right_inv _ := rfl

private theorem sum_finTwo_fun (g : (Fin 2 → Fin 4) → ℝ) :
    (∑ ω : Fin 2 → Fin 4, g ω) = ∑ i : Fin 4, ∑ j : Fin 4, g ![i, j] := by
  rw [Fintype.sum_equiv finTwoEquivProd _ (fun p => g ![p.1, p.2]) (fun ω => ?_),
    Fintype.sum_prod_type]
  congr 1
  exact (finTwoEquivProd.left_inv ω).symm

private theorem allocCount_two (i j l : Fin 4) :
    (wfAlleleAllocationCounts 2 4 ![i, j]).val l =
      (if i = l then 1 else 0) + (if j = l then 1 else 0) := by
  rw [wfAlleleAllocationCounts_apply, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private def qVec (q0 q1 q2 q3 : ℝ) (l : Fin 4) : ℝ :=
  match l.val with
  | 0 => q0
  | 1 => q1
  | 2 => q2
  | _ => q3

private noncomputable def twoCopyFixationProb (c : AlleleCounts 2 4) : ℝ :=
  if c.val 1 + c.val 3 = 2 then 1
  else if c.val 1 + c.val 3 = 0 then 0
  else if c.val 1 = 1 ∧ c.val 2 = 1 then 84173 / 151775
  else if c.val 0 = 1 ∧ c.val 3 = 1 then 115146 / 151775
  else if c.val 2 = 1 ∧ c.val 3 = 1 then 16 / 25
  else 9 / 13

private theorem twoCopyFixationProb_alloc (i j : Fin 4) :
    twoCopyFixationProb (wfAlleleAllocationCounts 2 4 ![i, j]) =
      if ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0)) +
          ((if i = 3 then 1 else 0) + (if j = 3 then 1 else 0)) = 2 then 1
      else if ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0)) +
          ((if i = 3 then 1 else 0) + (if j = 3 then 1 else 0)) = 0 then 0
      else if (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) = 1 ∧
          (if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) = 1 then 84173 / 151775
      else if (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) = 1 ∧
          (if i = 3 then 1 else 0) + (if j = 3 then 1 else 0) = 1 then 115146 / 151775
      else if (if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) = 1 ∧
          (if i = 3 then 1 else 0) + (if j = 3 then 1 else 0) = 1 then 16 / 25
      else 9 / 13 := by
  simp only [twoCopyFixationProb, allocCount_two]

private theorem twoLocusHaploidWFChain_expect_two {s r : ℝ}
    (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (c : AlleleCounts 2 4) (f : AlleleCounts 2 4 → ℝ) :
    (twoLocusHaploidWFChain 2 (by decide) s r hs hr0 hr1).expect f c =
      ∑ i : Fin 4, ∑ j : Fin 4,
        twoLocusGametes s r c i * twoLocusGametes s r c j *
          f (wfAlleleAllocationCounts 2 4 ![i, j]) := by
  rw [FinChain.expect_apply]
  change (∑ d : AlleleCounts 2 4,
      ((Nat.multinomial (Finset.univ : Finset (Fin 4)) d.val : ℝ) *
        ∏ l : Fin 4, twoLocusGametes s r c l ^ d.val l) * f d) = _
  rw [multinomial_expect_eq_allocation, sum_finTwo_fun]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.prod_univ_two]

/-- Exact rational two-copy witness: at `N = 2`, additive equal effects `s = 1/2`, and
recombination `r = 1/2`, starting from `(Ab = 1, aB = 1)` yields focal fixation probability
`84173 / 151775 > 1 / 2`, refuting both the transcribed zero-recombination diffusion formula
(for all `σ ≠ 0`) and the finite zero-recombination Wright–Fisher formula (for all `s₀`). -/
theorem hillRobertson_haploid_two_copy_exact_counterexample :
    let C := twoLocusHaploidWFChain 2 (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    let c₀ := fullRepulsionState (N := 2) 1 (by decide)
    C.enterProb (focalFixedSet 2) c₀ = 84173 / 151775 ∧
      (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet 2} = 84173 / 151775 ∧
      (1 / 2 : ℝ) < (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet 2} ∧
      (∀ σ : ℝ, σ ≠ 0 →
        hillRobertsonTranscribedFormula σ (1 / 2) (1 / 2) <
          (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet 2}) ∧
      (∀ s₀ : ℝ,
        haploidLinkedFixation s₀ ⟨Fin.last 2, 1⟩ <
          (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet 2}) := by
  dsimp only
  let C := twoLocusHaploidWFChain 2 (by decide) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  let c₀ := fullRepulsionState (N := 2) 1 (by decide)
  have hA₁ := focalFixedSet_isClosedSet (N := 2) (by decide) (s := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hA₀ := focalLostSet_isClosedSet (N := 2) (by decide) (s := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hdis := focalFixedSet_disjoint_focalLostSet (N := 2) (by decide)
  have hR := reaches_focalBoundary (N := 2) (by decide) (s := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hharm : ∀ c, c ∉ focalFixedSet 2 ∪ focalLostSet 2 →
      C.expect twoCopyFixationProb c = twoCopyFixationProb c := by
    intro c hc
    have hsum := c.sum
    rw [Fin.sum_univ_four] at hsum
    have hne2 : c.val 1 + c.val 3 ≠ 2 := fun h =>
      hc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hne0 : c.val 1 + c.val 3 ≠ 0 := fun h =>
      hc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hcases :
        (c.val 0 = 0 ∧ c.val 1 = 1 ∧ c.val 2 = 1 ∧ c.val 3 = 0) ∨
        (c.val 0 = 1 ∧ c.val 1 = 0 ∧ c.val 2 = 0 ∧ c.val 3 = 1) ∨
        (c.val 0 = 0 ∧ c.val 1 = 0 ∧ c.val 2 = 1 ∧ c.val 3 = 1) ∨
        (c.val 0 = 1 ∧ c.val 1 = 1 ∧ c.val 2 = 0 ∧ c.val 3 = 0) := by omega
    rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · have hq : twoLocusGametes (1 / 2) (1 / 2) c = qVec (1 / 8) (3 / 8) (3 / 8) (1 / 8) := by
        funext l
        fin_cases l <;>
          (dsimp only [twoLocusGametes, qVec];
           norm_num [twoLocusSelected, twoLocusTotalWeight, twoLocusFitness,
            Fin.sum_univ_four, h0, h1, h2, h3])
      rw [twoLocusHaploidWFChain_expect_two, hq]
      simp only [Fin.sum_univ_four, twoCopyFixationProb_alloc, Fin.isValue, Fin.ext_iff]
      dsimp only [qVec]
      norm_num [twoCopyFixationProb, h0, h1, h2, h3]
    · have hq : twoLocusGametes (1 / 2) (1 / 2) c = qVec (2 / 9) (1 / 9) (1 / 9) (5 / 9) := by
        funext l
        fin_cases l <;>
          (dsimp only [twoLocusGametes, qVec];
           norm_num [twoLocusSelected, twoLocusTotalWeight, twoLocusFitness,
            Fin.sum_univ_four, h0, h1, h2, h3])
      rw [twoLocusHaploidWFChain_expect_two, hq]
      simp only [Fin.sum_univ_four, twoCopyFixationProb_alloc, Fin.isValue, Fin.ext_iff]
      dsimp only [qVec]
      norm_num [twoCopyFixationProb, h0, h1, h2, h3]
    · have hq : twoLocusGametes (1 / 2) (1 / 2) c = qVec 0 0 (3 / 7) (4 / 7) := by
        funext l
        fin_cases l <;>
          (dsimp only [twoLocusGametes, qVec];
           norm_num [twoLocusSelected, twoLocusTotalWeight, twoLocusFitness,
            Fin.sum_univ_four, h0, h1, h2, h3])
      rw [twoLocusHaploidWFChain_expect_two, hq]
      simp only [Fin.sum_univ_four, twoCopyFixationProb_alloc, Fin.isValue, Fin.ext_iff]
      dsimp only [qVec]
      norm_num [twoCopyFixationProb, h0, h1, h2, h3]
    · have hq : twoLocusGametes (1 / 2) (1 / 2) c = qVec (2 / 5) (3 / 5) 0 0 := by
        funext l
        fin_cases l <;>
          (dsimp only [twoLocusGametes, qVec];
           norm_num [twoLocusSelected, twoLocusTotalWeight, twoLocusFitness,
            Fin.sum_univ_four, h0, h1, h2, h3])
      rw [twoLocusHaploidWFChain_expect_two, hq]
      simp only [Fin.sum_univ_four, twoCopyFixationProb_alloc, Fin.isValue, Fin.ext_iff]
      dsimp only [qVec]
      norm_num [twoCopyFixationProb, h0, h1, h2, h3]
  have h1 : ∀ a ∈ focalFixedSet 2, twoCopyFixationProb a = 1 := fun a ha => by
    have hf : a.val 1 + a.val 3 = 2 := (Finset.mem_filter.mp ha).2
    simp [twoCopyFixationProb, hf]
  have h0 : ∀ a ∈ focalLostSet 2, twoCopyFixationProb a = 0 := fun a ha => by
    have hz : a.val 1 + a.val 3 = 0 := (Finset.mem_filter.mp ha).2
    simp [twoCopyFixationProb, hz]
  have henter : C.enterProb (focalFixedSet 2) c₀ = 84173 / 151775 := by
    have heq := FinChain.enterProb_eq_of_harmonicOff hA₁ hA₀ hdis hR hharm h1 h0
    rw [congrFun heq c₀]
    norm_num [twoCopyFixationProb, c₀, fullRepulsionState]
  have hpath : (C.pathLaw c₀).real {ω | ∃ n, ω n ∈ focalFixedSet 2} = 84173 / 151775 := by
    rw [hA₁.pathLaw_enter_eq_enterProb c₀, henter]
  refine ⟨henter, hpath, by rw [hpath]; norm_num, ?_, ?_⟩
  · intro σ hσ
    rw [hillRobertsonTranscribedFormula_of_sum_one hσ (by norm_num), hpath]
    norm_num
  · intro s₀
    rw [haploidLinkedFixation_full_beneficial (N := 2) (by decide) s₀ 1, hpath]
    norm_num

end Rhone.MarkovChain
