/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedSimplexMass
public import Rhone.Coalescent.MohleSagitov.OffspringMeasures

/-! # Ranked offspring proportions of a Cannings model as a measure on the ranked simplex -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.MarkovChain
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; schweinsberg2000, Lemma 26, p. 32. -/
def offspringSortPerm (M : CanningsModel N Ω) (ω : Ω) : Equiv.Perm (Fin N) :=
  Tuple.sort (α := OrderDual ℕ) (M.ν ω)

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; schweinsberg2000, Lemma 26, p. 32. -/
theorem antitone_offspringSortPerm (M : CanningsModel N Ω) (ω : Ω) :
    Antitone fun i => M.ν ω (offspringSortPerm M ω i) :=
  Tuple.monotone_sort (α := OrderDual ℕ) (M.ν ω)

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; schweinsberg2000, Lemma 26, p. 32. -/
def rankedSeq (M : CanningsModel N Ω) (ω : Ω) (n : ℕ) : ℝ :=
  if h : n < N then (M.ν ω (offspringSortPerm M ω ⟨n, h⟩) : ℝ) / N else 0

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; schweinsberg2000, Lemma 26, p. 32. -/
theorem rankedSeq_nonneg (M : CanningsModel N Ω) (ω : Ω) (n : ℕ) : 0 ≤ rankedSeq M ω n := by
  unfold rankedSeq
  split_ifs <;> positivity

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; schweinsberg2000, Lemma 26, p. 32. -/
theorem rankedSeq_antitone (M : CanningsModel N Ω) (ω : Ω) : Antitone (rankedSeq M ω) := by
  intro a b hab
  unfold rankedSeq
  by_cases hb : b < N
  · have ha : a < N := lt_of_le_of_lt hab hb
    simp only [ha, hb, dite_true]
    have := antitone_offspringSortPerm M ω (show (⟨a, ha⟩ : Fin N) ≤ ⟨b, hb⟩ from hab)
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (Nat.cast_nonneg N)
  · simp only [hb, dite_false]
    split_ifs <;> positivity

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3. -/
theorem sum_range_rankedSeq (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) :
    ∑ i ∈ range N, rankedSeq M ω i = 1 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Fin.sum_univ_eq_sum_range (fun i => rankedSeq M ω i) N]
  have h1 : ∀ i : Fin N, rankedSeq M ω i.val = (M.ν ω (offspringSortPerm M ω i) : ℝ) / N := by
    intro i
    simp [rankedSeq]
  simp only [h1]
  rw [← Finset.sum_div, Equiv.sum_comp (offspringSortPerm M ω) (fun i => (M.ν ω i : ℝ))]
  rw [← Nat.cast_sum, M.sum_ν ω, div_self hNr]

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3. -/
theorem sum_range_rankedSeq_le (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) (n : ℕ) :
    ∑ i ∈ range n, rankedSeq M ω i ≤ 1 := by
  rw [← sum_range_rankedSeq M hN ω]
  by_cases hn : n ≤ N
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
      (fun i _ _ => rankedSeq_nonneg M ω i)
  · push Not at hn
    refine le_of_eq (sum_subset (range_subset_range.mpr hn.le) ?_).symm
    intro i hi hi'
    have : N ≤ i := by simpa using hi'
    simp [rankedSeq, not_lt.mpr this]

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; schweinsberg2000, Lemma 26, p. 32. -/
def rankedOffspring (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) : RankedSimplex :=
  ⟨rankedSeq M ω, rankedSeq_nonneg M ω, rankedSeq_antitone M ω,
    sum_range_rankedSeq_le M hN ω⟩

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
def pairWeight (M : CanningsModel N Ω) (c : ℝ) (ω : Ω) : ℝ :=
  M.w ω * (M.pairCount ω : ℝ) / (c * (N : ℝ) ^ 2)

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem pairWeight_nonneg (M : CanningsModel N Ω) {c : ℝ} (hc : 0 ≤ c) (ω : Ω) :
    0 ≤ pairWeight M c ω := by
  unfold pairWeight
  exact div_nonneg (mul_nonneg (M.w_nonneg ω) (Nat.cast_nonneg _))
    (mul_nonneg hc (sq_nonneg _))

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
def rankedOffspringMeasure (M : CanningsModel N Ω) (hN : 0 < N) (c : ℝ) :
    Measure RankedSimplex :=
  ∑ ω, (pairWeight M c ω).toNNReal • Measure.dirac (rankedOffspring M hN ω)

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
instance rankedOffspringMeasure_isFinite (M : CanningsModel N Ω) (hN : 0 < N) (c : ℝ) :
    IsFiniteMeasure (rankedOffspringMeasure M hN c) := by
  unfold rankedOffspringMeasure
  infer_instance

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem integral_rankedOffspringMeasure (M : CanningsModel N Ω) (hN : 0 < N) {c : ℝ}
    (hc : 0 ≤ c) (f : RankedSimplex → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂rankedOffspringMeasure M hN c =
      ∑ ω, pairWeight M c ω * f (rankedOffspring M hN ω) := by
  classical
  unfold rankedOffspringMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro ω _
    rw [integral_smul_nnreal_measure, integral_dirac' f _ hf.stronglyMeasurable]
    change ((pairWeight M c ω).toNNReal : ℝ) * _ = _
    rw [Real.coe_toNNReal _ (pairWeight_nonneg M hc ω)]
  · intro ω _
    exact (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_pairWeight (M : CanningsModel N Ω) (hN : 2 ≤ N) {c : ℝ} (hc : c ≠ 0) :
    ∑ ω, pairWeight M c ω = M.pairCoalProb * ((N : ℝ) - 1) / (c * N) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := M.pairCoalProb_eq_sum
  rw [Nat.cast_descFactorial_two] at h
  have h2 : ∑ ω, M.w ω * (M.pairCount ω : ℝ) = M.pairCoalProb * ((N : ℝ) * (N - 1)) := by
    rw [h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ω _
    field_simp
  have h3 : ∑ ω, pairWeight M c ω =
      (∑ ω, M.w ω * (M.pairCount ω : ℝ)) / (c * (N : ℝ) ^ 2) := by
    unfold pairWeight
    rw [Finset.sum_div]
  rw [h3, h2]
  field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem rankedSimplexPowerSum_rankedOffspring (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω)
    (k : ℕ) (hk : 1 ≤ k) :
    rankedSimplexPowerSum k (rankedOffspring M hN ω) = ∑ i, ((M.ν ω i : ℝ) / N) ^ k := by
  unfold rankedSimplexPowerSum
  rw [tsum_eq_sum (s := range N)]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => (rankedOffspring M hN ω).val i ^ k) N]
    have h1 : ∀ i : Fin N, (rankedOffspring M hN ω).val i.val =
        (M.ν ω (offspringSortPerm M ω i) : ℝ) / N := by
      intro i
      simp [rankedOffspring, rankedSeq]
    simp only [h1]
    exact Equiv.sum_comp (offspringSortPerm M ω) (fun i => ((M.ν ω i : ℝ) / N) ^ k)
  · intro i hi
    have : N ≤ i := by simpa using hi
    change rankedSeq M ω i ^ k = 0
    simp [rankedSeq, not_lt.mpr this, zero_pow (by omega : k ≠ 0)]

end Rhone.Coalescent.MohleSagitov.XiExpansion
