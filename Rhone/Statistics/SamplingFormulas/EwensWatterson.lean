/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Statistics.EwensSufficiency

/-!
# Exact conditional Ewens–Watterson homozygosity tails

Source: ewens1972, eq. (29)–(30); watterson1978_homozygosity, pp. 405–417. -/

@[expose] public section

namespace Rhone.Statistics
open Finset Rhone.Combinatorics Rhone.Probability
open scoped BigOperators

def ewensHomozygosityNumerator {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.map fun j => j^2).sum

def ewensHomozygosityOrder {n : ℕ} (lower : Bool) (p : Nat.Partition n) : ℤ :=
  if lower then (ewensHomozygosityNumerator p : ℤ) else -(ewensHomozygosityNumerator p : ℤ)

def ewensAlleleCountStratum (n k : ℕ) : Finset (Nat.Partition n) :=
  univ.filter fun p => p.parts.card = k

def ewensConditionalWeight {n : ℕ} (k : ℕ) (p : Nat.Partition n) : ℚ :=
  (n.factorial : ℚ) * partWeight ℚ p.parts / (Nat.stirlingFirst n k : ℚ)

private theorem partWeight_pos_natPartition {n : ℕ} (p : Nat.Partition n) :
    0 < partWeight ℚ p.parts := by
  have hp : 0 < (p.parts.prod : ℚ) := by
    exact_mod_cast (Multiset.prod_pos fun j hj => p.parts_pos hj)
  have hf : 0 < ∏ j ∈ p.parts.toFinset, (p.parts.count j).factorial := by
    exact prod_pos fun j _ => Nat.factorial_pos _
  unfold partWeight
  positivity

theorem ewensConditionalWeight_pos {n k : ℕ} (h : 0 < Nat.stirlingFirst n k)
    (p : Nat.Partition n) : 0 < ewensConditionalWeight k p := by
  have hp := partWeight_pos_natPartition p
  unfold ewensConditionalWeight
  positivity

theorem stirlingFirst_pos_of_ewensAlleleCountStratum {n k : ℕ}
    (h : (ewensAlleleCountStratum n k).Nonempty) :
    0 < Nat.stirlingFirst n k := by
  have hv := factorial_mul_sum_partWeight_card (F := ℚ) n k
  change (n.factorial : ℚ) * ∑ p ∈ ewensAlleleCountStratum n k, partWeight ℚ p.parts =
    (Nat.stirlingFirst n k : ℚ) at hv
  have hp : 0 < ∑ p ∈ ewensAlleleCountStratum n k, partWeight ℚ p.parts :=
    sum_pos (fun p _ => partWeight_pos_natPartition p) h
  rw [← Nat.cast_pos (α := ℚ), ← hv]
  positivity

theorem ewensConditionalWeight_sum {n k : ℕ}
    (h : (ewensAlleleCountStratum n k).Nonempty) :
    ∑ p ∈ ewensAlleleCountStratum n k, ewensConditionalWeight k p = 1 := by
  simp only [ewensConditionalWeight, ← sum_div, ← mul_sum]
  change ((n.factorial : ℚ) * ∑ p ∈ univ.filter (fun p : Nat.Partition n => p.parts.card = k),
    partWeight ℚ p.parts) / (Nat.stirlingFirst n k : ℚ) = 1
  rw [factorial_mul_sum_partWeight_card]
  exact div_self (by exact_mod_cast (stirlingFirst_pos_of_ewensAlleleCountStratum h).ne')

def ewensHomozygosityTail (n k : ℕ) (lower : Bool) (bound : ℤ) : ℚ :=
  ∑ p ∈ (ewensAlleleCountStratum n k).filter (fun p => ewensHomozygosityOrder lower p ≤ bound),
    ewensConditionalWeight k p

theorem ewensHomozygosityTail_eq_conditional_esf {θ : ℚ} (hθ : 0 < θ)
    (n k : ℕ) (lower : Bool) (bound : ℤ) :
    ewensHomozygosityTail n k lower bound =
      (∑ p ∈ (ewensAlleleCountStratum n k).filter
        (fun p => ewensHomozygosityOrder lower p ≤ bound), esf θ p) /
      (∑ p ∈ ewensAlleleCountStratum n k, esf θ p) := by
  unfold ewensHomozygosityTail
  rw [sum_div]
  apply sum_congr rfl
  intro p hp
  have he : p.parts.card = k := (mem_filter.mp (mem_filter.mp hp).1).2
  simpa [ewensAlleleCountStratum, ewensConditionalWeight, he] using
    (esf_conditional_card hθ p).symm

def ewensHomozygosityAtom (n k : ℕ) (bound : ℤ) : ℚ :=
  ∑ p ∈ (ewensAlleleCountStratum n k).filter
    (fun p => (ewensHomozygosityNumerator p : ℤ) = bound), ewensConditionalWeight k p

theorem ewensHomozygosityTail_add_opposite {n k : ℕ}
    (h : (ewensAlleleCountStratum n k).Nonempty) (bound : ℤ) :
    ewensHomozygosityTail n k true bound + ewensHomozygosityTail n k false (-bound) =
      1 + ewensHomozygosityAtom n k bound := by
  rw [← ewensConditionalWeight_sum h]
  simp only [ewensHomozygosityTail, ewensHomozygosityAtom, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_trichotomy (ewensHomozygosityNumerator p : ℤ) bound with hlt | he | hgt
  · simp [ewensHomozygosityOrder, hlt.le, hlt.ne, not_le_of_gt hlt]
  · simp [ewensHomozygosityOrder, he]
  · simp [ewensHomozygosityOrder, hgt.le, hgt.ne', not_le_of_gt hgt]

theorem ewensHomozygosityTail_size {n k : ℕ} (lower : Bool) {α : ℚ} (hα : 0 ≤ α)
    (h : (ewensAlleleCountStratum n k).Nonempty) :
    (∑ p ∈ (ewensAlleleCountStratum n k).filter
      (fun p => ewensHomozygosityTail n k lower (ewensHomozygosityOrder lower p) ≤ α),
      ewensConditionalWeight k p) ≤ α := by
  let R := (ewensAlleleCountStratum n k).filter
    (fun p => ewensHomozygosityTail n k lower (ewensHomozygosityOrder lower p) ≤ α)
  change (∑ p ∈ R, ewensConditionalWeight k p) ≤ α
  by_cases hr : R.Nonempty
  · let I := R.image (ewensHomozygosityOrder lower)
    have hi : I.Nonempty := hr.image _
    let z := I.max' hi
    have hz : z ∈ I := max'_mem I hi
    obtain ⟨p, hp, hpz⟩ := mem_image.mp hz
    have htail : ewensHomozygosityTail n k lower z ≤ α := by
      rw [← hpz]
      exact (mem_filter.mp hp).2
    apply le_trans _ htail
    unfold ewensHomozygosityTail
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq).1, le_max' I _ (mem_image_of_mem _ hq)⟩
    · intro q _ _
      exact (ewensConditionalWeight_pos (stirlingFirst_pos_of_ewensAlleleCountStratum h) q).le
  · rw [not_nonempty_iff_eq_empty.mp hr, sum_empty]
    exact hα

end Rhone.Statistics
