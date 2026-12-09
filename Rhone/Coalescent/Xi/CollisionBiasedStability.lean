/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CollisionBiasedMoments
public import Rhone.Coalescent.MohleSagitov.XiGenerator.MultiFamilyLeafBound
public import Rhone.Coalescent.MohleSagitov.XiGenerator.ProfileExpansionStability

/-! # Linear finite-generator stability of the collision-weighted Lambda comparison -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Finset Filter Rhone.Coalescent MohleSagitov MohleSagitov.XiExpansion
open scoped ENNReal

theorem xiCentralLeaf_lambdaRankedMeasure_single_eq_lambdaRate
    (Λ : Measure ℝ) [IsFiniteMeasure Λ] (i k : ℕ) :
    xiCentralLeaf (lambdaRankedMeasure Λ) (Finsupp.single i (k + 2)) =
      lambdaRate Λ (k + 2) (k + 2) := by
  unfold xiCentralLeaf lambdaRankedMeasure
  rw [integral_map measurable_singleFamilyRankedMass.aemeasurable
    (measurable_xiCentralProfile _).aestronglyMeasurable]
  have h (x : unitInterval) :
      xiCentralProfile (singleFamilyRankedMass x) (Finsupp.single i (k + 2)) =
        (x : ℝ) ^ k := by
    rw [xiCentralProfile_single_eq_collisionBiasedFamilyLaw,
      xiCollisionBiasedFamilyLaw_singleFamily,
      lintegral_dirac, ENNReal.toReal_ofReal (pow_nonneg x.property.1 k)]
  simp_rw [h]
  unfold lambdaRate
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  exact integral_subtype_comap measurableSet_Icc _

theorem xiTwoPairRate_nonneg (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    0 ≤ xiTwoPairRate Ξ :=
  (xiPartitionChain Ξ).off_diag_nonneg _ _ xiTwoPairPartition_ne_bot.symm

theorem abs_xiCentralLeaf_sub_collisionBiased_le_twoPairRate
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (k : ℕ →₀ ℕ) :
    |xiCentralLeaf Ξ k - xiCentralLeaf (lambdaRankedMeasure (xiCollisionBiasedLambda Ξ)) k| ≤
      xiTwoPairRate Ξ := by
  let Ξ' := lambdaRankedMeasure (xiCollisionBiasedLambda Ξ)
  change |xiCentralLeaf Ξ k - xiCentralLeaf Ξ' k| ≤ xiTwoPairRate Ξ
  have hq' : xiTwoPairRate Ξ' = 0 :=
    (xiTwoPairRate_eq_zero_iff_exists_lambdaRankedMeasure Ξ').2 ⟨_, rfl⟩
  classical
  by_cases hsingle : ∃ i, k i = 1
  · simp only [xiCentralLeaf, xiCentralProfile_eq_zero_of_singleton _ _ hsingle, integral_zero,
      sub_zero, abs_zero]
    exact xiTwoPairRate_nonneg Ξ
  · have hn (i : ℕ) : k i ≠ 1 := fun he => hsingle ⟨i, he⟩
    by_cases hk : k = 0
    · subst k
      simp only [xiCentralLeaf, xiCentralProfile_zero_profile, integral_zero, sub_zero, abs_zero]
      exact xiTwoPairRate_nonneg Ξ
    · by_cases hs : k.support.card = 1
      · obtain ⟨i, hi, he⟩ := Finsupp.card_support_eq_one.1 hs
        obtain ⟨j, hj⟩ : ∃ j, k i = j + 2 := ⟨k i - 2, by have := hn i; omega⟩
        have hEq : xiCentralLeaf Ξ k = xiCentralLeaf Ξ' k := by
          change xiCentralLeaf Ξ k =
            xiCentralLeaf (lambdaRankedMeasure (xiCollisionBiasedLambda Ξ)) k
          rw [he, hj, xiCentralLeaf_lambdaRankedMeasure_single_eq_lambdaRate,
            lambdaRate_collisionBiased_eq_xiCentralLeaf]
        rw [hEq, sub_self, abs_zero]
        exact xiTwoPairRate_nonneg Ξ
      · have hc : 1 < k.support.card := by
          have hp := card_pos.2 (Finsupp.support_nonempty_iff.mpr hk)
          omega
        have h := xiCentralLeaf_multi_le_twoPairRate Ξ k hn hc
        have h' := xiCentralLeaf_multi_le_twoPairRate Ξ' k hn hc
        rw [hq'] at h'
        rw [le_antisymm h'.2 h'.1, sub_zero, abs_of_nonneg h.1]
        exact h.2

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "State" => Finpartition (univ : Finset α)

theorem xiCollisionBiasedLambda_Q_offdiag_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : State) (hne : π ≠ σ) :
    |(xiPartitionChain Ξ).Q π σ - (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).Q π σ| ≤
      ((Fintype.card α : ℝ) + 1) ^ Fintype.card α * xiTwoPairRate Ξ := by
  let Λ := xiCollisionBiasedLambda Ξ
  have hΛ : (xiPartitionChain (α := α) (lambdaRankedMeasure Λ)).Q =
      (lambdaPartitionChain α Λ).Q := xiPartitionChain_lambdaRankedMeasure_Q Λ
  change |(xiPartitionChain Ξ).Q π σ - (lambdaPartitionChain α Λ).Q π σ| ≤ _
  rw [← hΛ]
  classical
  by_cases hle : π ≤ σ
  · rw [xiPartitionChain_Q_eq_expansion Ξ hle hne,
      xiPartitionChain_Q_eq_expansion (lambdaRankedMeasure Λ) hle hne, xiExpansion, xiExpansion]
    let k := ancestralMergerProfile hle
    have hs : k.support.card ≤ Fintype.card α := by
      change (parentMapProfile (ancestralBlockParentMap hle)).support.card ≤ Fintype.card α
      rw [support_parentMapProfile]
      exact (card_image_le.trans_eq (by simp only [card_univ, Fintype.card_coe])).trans
        (π.card_parts_le_card.trans_eq card_univ)
    have hS : (profileSingletons k).card ≤ Fintype.card α :=
      (card_filter_le _ _).trans hs
    have h := abs_expansionWith_sub_le (xiCentralLeaf Ξ)
      (xiCentralLeaf (lambdaRankedMeasure Λ)) (xiTwoPairRate_nonneg Ξ)
      (abs_xiCentralLeaf_sub_collisionBiased_le_twoPairRate Ξ) (Fintype.card α)
      (profileSingletons k).card k hs
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hS) (xiTwoPairRate_nonneg Ξ))
  · rw [xiPartitionChain_Q_zero_of_not_le Ξ π σ hle,
      xiPartitionChain_Q_zero_of_not_le (lambdaRankedMeasure Λ) π σ hle, sub_zero, abs_zero]
    exact mul_nonneg (pow_nonneg (by positivity) _) (xiTwoPairRate_nonneg Ξ)

theorem xiCollisionBiasedLambda_Q_offdiag_row_bound
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (π : State) :
    (∑ σ ∈ univ.erase π,
      |(xiPartitionChain Ξ).Q π σ - (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).Q π σ|) ≤
        (Fintype.card State : ℝ) * ((Fintype.card α : ℝ) + 1) ^ Fintype.card α *
          xiTwoPairRate Ξ := by
  classical
  let e := ((Fintype.card α : ℝ) + 1) ^ Fintype.card α * xiTwoPairRate Ξ
  calc
    _ ≤ ∑ _σ ∈ univ.erase π, e :=
      sum_le_sum fun σ hσ => xiCollisionBiasedLambda_Q_offdiag_bound Ξ π σ
        (ne_of_mem_erase hσ).symm
    _ = ((univ.erase π).card : ℝ) * e := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card State : ℝ) * e := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast card_le_univ (univ.erase π)
      · apply mul_nonneg _ (xiTwoPairRate_nonneg Ξ)
        positivity
    _ = _ := (mul_assoc _ _ _).symm

theorem xiLambda_four_label_rate_obstruction (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (Λ : Measure ℝ) :
    |(xiPartitionChain Ξ).Q (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition -
      (lambdaPartitionChain (Fin 4) Λ).Q ⊥ xiTwoPairPartition| = xiTwoPairRate Ξ := by
  rw [lambdaPartitionChain_Q, lambdaPartitionQ_bot_twoPair, sub_zero]
  exact abs_of_nonneg (xiTwoPairRate_nonneg Ξ)

end Rhone.Coalescent.ExchangeablePartition
