/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.NearKingmanGenerator
public import Rhone.MarkovChain.PerronFrobenius.SemigroupPerturbation

/-! # Quantitative finite Xi semigroup comparison at the same Kingman pair rate -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Rhone.MarkovChain MeasureTheory Finset
open Rhone.Coalescent.MohleSagitov

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem eq_add_Q_of_offdiag {S : Type*} [Fintype S]
    (A B C : RateChain S) (h : ∀ i j, i ≠ j → A.Q i j = B.Q i j + C.Q i j) :
    A.Q = B.Q + C.Q := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    have he : A.rate i = B.rate i + C.rate i := by
      rw [A.rate_eq_sum, B.rate_eq_sum, C.rate_eq_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun j hj => h i j (ne_of_mem_erase hj).symm)
    simp only [RateChain.rate] at he
    change A.Q i i = B.Q i i + C.Q i i
    linarith
  · exact h i j hij

private theorem rate_rateChainOfOffDiagonal {S : Type*} [Fintype S] [DecidableEq S]
    (q : Matrix S S ℝ) (h : ∀ i j, i ≠ j → 0 ≤ q i j) (i : S) :
    (rateChainOfOffDiagonal q h).rate i = ∑ j ∈ univ.erase i, q i j := by
  simp [RateChain.rate, rateChainOfOffDiagonal, offDiagonalCompletion]

theorem xiNearKingman_semigroup_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {t : ℝ} (ht : 0 ≤ t) (π σ : Finpartition (univ : Finset α)) :
    |(xiPartitionChain Ξ).semigroup t π σ -
        (partitionChain α).semigroup (Ξ.real Set.univ * t) π σ| ≤
      (1 + ((Fintype.card α).choose 2 : ℝ)) *
        ((Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
          (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ) * t := by
  classical
  let S := Finpartition (univ : Finset α)
  let X := xiPartitionChain (α := α) Ξ
  let K₀ := partitionChain α
  let m := Ξ.real Set.univ
  let K : RateChain S := {
    Q := fun i j => m * K₀.Q i j
    off_diag_nonneg := fun i j h => mul_nonneg measureReal_nonneg (K₀.off_diag_nonneg i j h)
    row_sum := fun i => by rw [← mul_sum, K₀.row_sum, mul_zero] }
  let Bq : Matrix S S ℝ := fun i j => if j ∉ merges i then X.Q i j else 0
  let Cq : Matrix S S ℝ := fun i j => if j ∈ merges i then X.Q i j else 0
  let Dq : Matrix S S ℝ := fun i j => if j ∈ merges i then m - X.Q i j else 0
  let B := rateChainOfOffDiagonal Bq (fun i j hij => by
    dsimp only [Bq]
    split
    · exact X.off_diag_nonneg i j hij
    · exact le_rfl)
  let C := rateChainOfOffDiagonal Cq (fun i j hij => by
    dsimp only [Cq]
    split
    · exact X.off_diag_nonneg i j hij
    · exact le_rfl)
  let D := rateChainOfOffDiagonal Dq (fun i j _ => by
    dsimp only [Dq]
    split
    · exact (xiBinaryRate_deficit_le_nonbinaryRate Ξ i j ‹_›).1
    · exact le_rfl)
  have hX : X.Q = C.Q + B.Q := by
    apply eq_add_Q_of_offdiag
    intro i j hij
    simp only [C, B, rateChainOfOffDiagonal, offDiagonalCompletion, ite_eq_right hij, Bq, Cq]
    by_cases h : j ∈ merges i <;> simp [h]
  have hK : K.Q = C.Q + D.Q := by
    apply eq_add_Q_of_offdiag
    intro i j hij
    simp only [K, K₀, partitionChain_Q, partitionQ, ite_eq_right hij.symm, sub_zero,
      C, D, rateChainOfOffDiagonal, offDiagonalCompletion, ite_eq_right hij, Cq, Dq]
    by_cases h : j ∈ merges i <;> simp [h]
  have hB (i : S) : B.rate i = xiNonbinaryRate Ξ i := by
    change (rateChainOfOffDiagonal Bq _).rate i = _
    rw [rate_rateChainOfOffDiagonal]
    dsimp only [Bq, X, xiNonbinaryRate]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  have hD (i : S) : D.rate i = xiBinaryDeficitRate Ξ i := by
    change (rateChainOfOffDiagonal Dq _).rate i = _
    rw [rate_rateChainOfOffDiagonal]
    dsimp only [Dq, X, m, xiBinaryDeficitRate]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
    intro he
    have hc := card_parts_of_mem_merges hj
    rw [he] at hc
    omega
  let E := (Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
    (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ
  have hB' (i : S) : B.rate i ≤ E := by
    rw [hB]
    exact xiNonbinaryRate_le_lowSampleRates Ξ i
  have hD' (i : S) : D.rate i ≤ ((Fintype.card α).choose 2 : ℝ) * E := by
    rw [hD]
    apply (xiBinaryDeficitRate_le Ξ i).2.trans
    apply mul_le_mul
    · rw [card_merges, Nat.cast_le]
      exact Nat.choose_mono 2 (i.card_parts_le_card.trans_eq card_univ)
    · exact xiNonbinaryRate_le_lowSampleRates Ξ i
    · exact xiNonbinaryRate_nonneg Ξ i
    · exact Nat.cast_nonneg _
  have hScale : K.semigroup t = K₀.semigroup (m * t) := by
    have hQ : K.Q = m • K₀.Q := rfl
    rw [RateChain.semigroup, RateChain.semigroup, hQ, smul_smul, mul_comm t m]
  rw [← hScale]
  have hx := RateChain.abs_semigroup_sub_le_of_add X C B hX hB' ht π σ
  have hk := RateChain.abs_semigroup_sub_le_of_add K C D hK hD' ht π σ
  have htri := abs_sub_le (X.semigroup t π σ) (C.semigroup t π σ) (K.semigroup t π σ)
  rw [abs_sub_comm (C.semigroup t π σ) (K.semigroup t π σ)] at htri
  exact htri.trans ((add_le_add hx hk).trans_eq (by ring))

end Rhone.Coalescent.ExchangeablePartition
