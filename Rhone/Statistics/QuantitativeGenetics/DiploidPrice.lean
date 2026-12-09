/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.QuantitativeGenetics.RealizedPrice

/-! # The Price equation for diploid Wright–Fisher parentage -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.RealizedPrice

open Finset Rhone.MarkovChain

variable {ι : Type*} [Fintype ι]

def diploidParentCredit [DecidableEq ι] (first second : ι → ι) (i j : ι) : ℝ :=
  (singleParentCredit first i j + singleParentCredit second i j) / 2

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2). -/
theorem realized_two_parent_price [Nonempty ι] [DecidableEq ι]
    (first second : ι → ι) (parent child : ι → ℝ) :
    let credit := diploidParentCredit first second
    popMean child - popMean parent = popCov (descendantWeight credit) parent +
      popMean (fun i => descendantWeight credit i *
        (descendantMean credit child i - parent i)) := by
  apply realized_credit_price
  · intro j
    simp only [diploidParentCredit, ← sum_div, sum_add_distrib]
    simp [singleParentCredit, eq_comm]
  · intro i j
    unfold diploidParentCredit singleParentCredit
    split <;> split <;> norm_num

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2); ewens2004, sec. 1.2. -/
theorem wf_diploid_mendelian_transmission_price {A : Type*} [Nonempty ι] [DecidableEq ι]
    (first second : ι → ι) (firstCopy secondCopy : ι → Fin 2)
    (genotype : ι → Fin 2 → A) (trait : A × A → ℝ) :
    let credit := diploidParentCredit first second
    let parent i := trait (genotype i 0, genotype i 1)
    let child j := trait (genotype (first j) (firstCopy j), genotype (second j) (secondCopy j))
    popMean child - popMean parent = popCov (descendantWeight credit) parent +
      popMean (fun i => descendantWeight credit i *
        (descendantMean credit child i - parent i)) := by
  exact realized_two_parent_price first second _ _

theorem wf_diploid_neutral_copy_price {N : ℕ} (hN : 0 < N)
    (ancestor : Fin (2 * N) → Fin (2 * N)) (parent child : Fin (2 * N) → ℝ) :
    (let credit := singleParentCredit ancestor
     popMean child - popMean parent =
       popCov (fun i => (wfOffspring (2 * N) ancestor i : ℝ)) parent +
       popMean (fun i => (wfOffspring (2 * N) ancestor i : ℝ) *
         (descendantMean credit child i - parent i))) ∧
    (∑ ω : Fin (2 * N) → Fin (2 * N), (wfModel (2 * N)).w ω *
      popCov (fun i => (wfOffspring (2 * N) ω i : ℝ)) parent) = 0 :=
  wf_haploid_neutral_price (Nat.mul_pos (by decide) hN) ancestor parent child

theorem wf_diploid_selection_copy_price {N : ℕ} (hN : 0 < N) (fitness : Fin (2 * N) → ℝ)
    (hfitness : ∀ i, 0 ≤ fitness i) (htotal : 0 < ∑ i, fitness i)
    (ancestor : Fin (2 * N) → Fin (2 * N)) (parent child : Fin (2 * N) → ℝ) :
    (∀ ω, 0 ≤ wfSelectedAssignmentWeight fitness ω) ∧
    (∑ ω, wfSelectedAssignmentWeight fitness ω) = 1 ∧
    (let credit := singleParentCredit ancestor
     popMean child - popMean parent =
       popCov (fun i => (wfOffspring (2 * N) ancestor i : ℝ)) parent +
       popMean (fun i => (wfOffspring (2 * N) ancestor i : ℝ) *
         (descendantMean credit child i - parent i))) :=
  wf_haploid_selection_price (Nat.mul_pos (by decide) hN) fitness hfitness htotal
    ancestor parent child

def wfPairedAssignmentWeight {N : ℕ} (fitness : Fin N → ℝ)
    (ancestors : (Fin N → Fin N) × (Fin N → Fin N)) : ℝ :=
  wfSelectedAssignmentWeight fitness ancestors.1 * wfSelectedAssignmentWeight fitness ancestors.2

theorem wf_diploid_selection_individual_price {N : ℕ} (hN : 0 < N) (fitness : Fin N → ℝ)
    (hfitness : ∀ i, 0 ≤ fitness i) (htotal : 0 < ∑ i, fitness i)
    (ancestors : (Fin N → Fin N) × (Fin N → Fin N)) (parent child : Fin N → ℝ) :
    (∀ ω, 0 ≤ wfPairedAssignmentWeight fitness ω) ∧
    (∑ ω, wfPairedAssignmentWeight fitness ω) = 1 ∧
    (let credit := diploidParentCredit ancestors.1 ancestors.2
     popMean child - popMean parent = popCov (descendantWeight credit) parent +
       popMean (fun i => descendantWeight credit i *
         (descendantMean credit child i - parent i))) := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨h0, h1, _⟩ := wf_haploid_selection_price hN fitness hfitness htotal ancestors.1
    parent child
  refine ⟨fun ω => mul_nonneg (h0 ω.1) (h0 ω.2), ?_,
    realized_two_parent_price ancestors.1 ancestors.2 parent child⟩
  unfold wfPairedAssignmentWeight
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, h1, mul_one]

def wfPairedNeutralWeight {N : ℕ} (ancestors : (Fin N → Fin N) × (Fin N → Fin N)) : ℝ :=
  (wfModel N).w ancestors.1 * (wfModel N).w ancestors.2

theorem wfPairedNeutralWeight_normalized (N : ℕ) :
    (∀ ω : (Fin N → Fin N) × (Fin N → Fin N), 0 ≤ wfPairedNeutralWeight ω) ∧
    (∑ ω : (Fin N → Fin N) × (Fin N → Fin N), wfPairedNeutralWeight ω) = 1 := by
  refine ⟨fun ω => mul_nonneg ((wfModel N).w_nonneg ω.1) ((wfModel N).w_nonneg ω.2), ?_⟩
  unfold wfPairedNeutralWeight
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, (wfModel N).sum_w, mul_one]

theorem diploidParentCredit_weight {N : ℕ} (first second : Fin N → Fin N) (i : Fin N) :
    descendantWeight (diploidParentCredit first second) i =
      ((wfOffspring N first i : ℝ) + (wfOffspring N second i : ℝ)) / 2 := by
  simp only [descendantWeight, diploidParentCredit, ← sum_div, sum_add_distrib]
  rw [← descendantWeight, ← descendantWeight, descendantWeight_wfOffspring,
    descendantWeight_wfOffspring]

private theorem paired_covariance {N : ℕ} (first second : Fin N → Fin N)
    (parent : Fin N → ℝ) :
    popCov (descendantWeight (diploidParentCredit first second)) parent =
      (popCov (fun i => (wfOffspring N first i : ℝ)) parent +
        popCov (fun i => (wfOffspring N second i : ℝ)) parent) / 2 := by
  simp only [popCov, diploidParentCredit_weight, popMean, div_mul_eq_mul_div, add_mul,
    ← sum_div, sum_add_distrib]
  ring

theorem wf_diploid_neutral_individual_price {N : ℕ} (hN : 0 < N)
    (ancestors : (Fin N → Fin N) × (Fin N → Fin N)) (parent child : Fin N → ℝ) :
    (let credit := diploidParentCredit ancestors.1 ancestors.2
     popMean child - popMean parent = popCov (descendantWeight credit) parent +
       popMean (fun i => descendantWeight credit i *
         (descendantMean credit child i - parent i))) ∧
    (∑ ω, wfPairedNeutralWeight ω * popCov
      (descendantWeight (diploidParentCredit ω.1 ω.2)) parent) = 0 := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨realized_two_parent_price ancestors.1 ancestors.2 parent child, ?_⟩
  let mass := (wfModel N).w
  let cov (a : Fin N → Fin N) := popCov (fun i => (wfOffspring N a i : ℝ)) parent
  have hmass : ∑ a, mass a = 1 := (wfModel N).sum_w
  have hcov : ∑ a, mass a * cov a = 0 :=
    Rhone.Coalescent.CanningsPrice.neutralCannings_expected_price_covariance_zero hN (wfModel N)
      parent
  simp only [Fintype.sum_prod_type, wfPairedNeutralWeight, paired_covariance]
  change (∑ a, ∑ b, mass a * mass b * ((cov a + cov b) / 2)) = 0
  have hr (a : Fin N → Fin N) :
      (∑ b, mass a * mass b * ((cov a + cov b) / 2)) = mass a * cov a / 2 := by
    calc
      _ = (mass a * (cov a * ∑ b, mass b) + mass a * ∑ b, mass b * cov b) / 2 := by
        simp only [mul_sum, ← sum_add_distrib]
        rw [sum_div]
        exact sum_congr rfl fun b _ => by ring
      _ = _ := by rw [hmass, hcov]; ring
  simp only [hr, ← sum_div, hcov, zero_div]

end Rhone.Statistics.RealizedPrice
