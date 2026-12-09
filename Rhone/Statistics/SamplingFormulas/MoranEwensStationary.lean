/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.EwensUrn
public import Rhone.Probability.EwensConsistency

/-! # The one-event infinite-alleles Moran chain on allele-class sizes

Uniform parent and death draws are independent and include self-parenting. When the
dead gene is its own parent and no mutation occurs, the allelic partition is unchanged.
Otherwise the survivor classes receive either a new singleton or a copy of one survivor.
-/

@[expose] public section
namespace Rhone.Statistics
open Finset Rhone.Probability

/-- In a census of `n + 1` copies, the population-scaled mutation parameter for the
independent parent and death convention is `(n + 1) u / (1 - u)`. -/
noncomputable def moranEwensParameter (n : ℕ) (u : ℝ) : ℝ := ((n : ℝ) + 1) * u / (1 - u)

/-- The mass of an event in which the dead gene is its own parent and there is no mutation. -/
noncomputable def moranUnmutatedSelfParent (n : ℕ) (u : ℝ) : ℝ := (1 - u) / ((n : ℝ) + 1)

/-- Unconditional mutation and survivor-copying contributions after uniform death.
A fresh mutation produces a singleton, regardless of which parent was selected.
Each class of size `j` offers `j` equally likely surviving parents. -/
noncomputable def moranAllelicReplacement {n : ℕ} (u : ℝ)
    (q : Nat.Partition n) (p : Nat.Partition (n + 1)) : ℝ :=
  (if p.parts = 1 ::ₘ q.parts then u else 0) +
    ∑ j ∈ q.parts.toFinset,
      if p.parts = (j + 1) ::ₘ q.parts.erase j
      then moranUnmutatedSelfParent n u * ((j : ℝ) * q.parts.count j) else 0

/-- The one-event transition mass between allele-class size partitions. -/
noncomputable def moranAllelicStep {n : ℕ} (u : ℝ)
    (p p' : Nat.Partition (n + 1)) : ℝ :=
  (if p = p' then moranUnmutatedSelfParent n u else 0) +
    ∑ q : Nat.Partition n, (deletionWeight p q : ℝ) * moranAllelicReplacement u q p'

theorem moranEwensParameter_pos (n : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    0 < moranEwensParameter n u := by unfold moranEwensParameter; positivity

/-- Conditional on avoiding an unmutated self-parent event, replacement is exactly
the Ewens urn step at the finite-census parameter. -/
theorem moranAllelicReplacement_eq_urn {n : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (q : Nat.Partition n) (p : Nat.Partition (n + 1)) :
    moranAllelicReplacement u q p =
      (1 - moranUnmutatedSelfParent n u) * ewensUrnStep (moranEwensParameter n u) q p := by
  let θ := moranEwensParameter n u
  let s := moranUnmutatedSelfParent n u
  have ht : 0 < θ + (n : ℝ) :=
    add_pos_of_pos_of_nonneg (moranEwensParameter_pos n hu hu') (Nat.cast_nonneg n)
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hU : 1 - u ≠ 0 := (sub_pos.mpr hu').ne'
  have hsn : s * ((n : ℝ) + 1) = 1 - u := div_mul_cancel₀ _ hN
  have huθ : s * θ = u := by
    dsimp [s, θ, moranUnmutatedSelfParent, moranEwensParameter]
    field_simp [hN, hU]
  have hc : 1 - s = s * (θ + (n : ℝ)) := calc
    _ = u + (s * ((n : ℝ) + 1) - s) := by rw [hsn]; ring
    _ = _ := by rw [mul_add s θ, huθ]; ring
  change _ = (1 - s) * ewensUrnStep θ q p
  unfold moranAllelicReplacement ewensUrnStep
  rw [mul_add, Finset.mul_sum]
  congr 1
  · split_ifs with h
    · rw [hc, ← huθ]
      field_simp
    · ring
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · change s * _ = _
      rw [hc]
      field_simp
    · ring

theorem moranAllelicStep_nonneg {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (p p' : Nat.Partition (n + 1)) : 0 ≤ moranAllelicStep u p p' := by
  have hs : 0 ≤ moranUnmutatedSelfParent n u := by
    unfold moranUnmutatedSelfParent
    exact div_nonneg (sub_nonneg.mpr hu') (by positivity)
  unfold moranAllelicStep
  apply add_nonneg
  · split_ifs <;> positivity
  · apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg
    · have h : 0 ≤ deletionWeight p q := by
        unfold deletionWeight
        apply Finset.sum_nonneg
        intro j _
        split_ifs <;> positivity
      exact_mod_cast h
    · unfold moranAllelicReplacement
      apply add_nonneg
      · split_ifs <;> positivity
      · apply Finset.sum_nonneg
        intro j _
        split_ifs <;> positivity

theorem sum_moranAllelicStep {n : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (p : Nat.Partition (n + 1)) : ∑ p', moranAllelicStep u p p' = 1 := by
  classical
  let θ := moranEwensParameter n u
  let s := moranUnmutatedSelfParent n u
  have hdel : (∑ q : Nat.Partition n, (deletionWeight p q : ℝ)) = 1 := by
    exact_mod_cast sum_deletionWeight p
  unfold moranAllelicStep
  simp_rw [moranAllelicReplacement_eq_urn hu hu']
  change (∑ p', ((if p = p' then s else 0) +
    ∑ q : Nat.Partition n, (deletionWeight p q : ℝ) * ((1 - s) * ewensUrnStep θ q p'))) = 1
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun p' q => (deletionWeight p q : ℝ) * ((1 - s) * ewensUrnStep θ q p'))]
  have hθ : 0 < θ := moranEwensParameter_pos n hu hu'
  have hrow (q : Nat.Partition n) :
      (∑ p' : Nat.Partition (n + 1),
        (deletionWeight p q : ℝ) * ((1 - s) * ewensUrnStep θ q p')) =
        (deletionWeight p q : ℝ) * (1 - s) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_ewensUrnStep hθ q, mul_one]
  rw [Finset.sum_congr rfl (fun q _ => hrow q), ← Finset.sum_mul, hdel, one_mul]
  simp

/-- The finite population's Ewens class-size distribution is invariant for one actual
Moran event at census `n + 1`, with the normalization for independent parent/death draws. -/
theorem esf_moranAllelicStep_stationary {n : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (p' : Nat.Partition (n + 1)) :
    ∑ p : Nat.Partition (n + 1),
      esf (moranEwensParameter n u) p * moranAllelicStep u p p' =
      esf (moranEwensParameter n u) p' := by
  classical
  let θ := moranEwensParameter n u
  let s := moranUnmutatedSelfParent n u
  have ht : 0 < θ := moranEwensParameter_pos n hu hu'
  unfold moranAllelicStep
  simp_rw [moranAllelicReplacement_eq_urn hu hu', mul_add, Finset.mul_sum, ← mul_assoc]
  change (∑ p, ((esf θ p * (if p = p' then s else 0)) +
    ∑ q : Nat.Partition n, ((esf θ p * (deletionWeight p q : ℝ)) * (1 - s)) *
      ewensUrnStep θ q p')) = esf θ p'
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun p q => ((esf θ p * (deletionWeight p q : ℝ)) * (1 - s)) *
      ewensUrnStep θ q p')]
  simp_rw [← Finset.sum_mul, esf_deletion_consistent_real ht]
  have hfirst : (∑ p : Nat.Partition (n + 1), esf θ p * (if p = p' then s else 0)) =
      esf θ p' * s := by simp [mul_ite]
  rw [hfirst]
  have hfactor (q : Nat.Partition n) : (esf θ q * (1 - s)) * ewensUrnStep θ q p' =
      (1 - s) * (esf θ q * ewensUrnStep θ q p') := by ring
  simp_rw [hfactor, ← Finset.mul_sum, esf_urn_forward ht]
  ring

end Rhone.Statistics
