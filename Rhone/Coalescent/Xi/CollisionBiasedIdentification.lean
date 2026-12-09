/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CollisionBiasedMoments
public import Rhone.Coalescent.PitmanConverse

/-! # Identifying the Lambda comparison from the one-family merger sequence -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Rhone.Coalescent MohleSagitov.XiExpansion

theorem xiCollisionBiasedLambda_unique_of_diag (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (Λ : Measure ℝ) [IsFiniteMeasure Λ] (hΛ : Λ (Icc (0 : ℝ) 1)ᶜ = 0)
    (h : ∀ k, lambdaRate Λ (k + 2) (k + 2) = xiCentralLeaf Ξ (Finsupp.single 0 (k + 2))) :
    Λ = xiCollisionBiasedLambda Ξ := by
  apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq hΛ (xiCollisionBiasedLambda_Icc_compl Ξ)
  intro k
  rw [← lambdaRate_diag_eq_moment hΛ, ← lambdaRate_diag_eq_moment
    (xiCollisionBiasedLambda_Icc_compl Ξ), h k, lambdaRate_collisionBiased_eq_xiCentralLeaf Ξ 0 k]

private theorem ofLambda_congr {Λ Λ' : Measure ℝ} (h : Λ = Λ')
    (hΛ : Λ (Icc (0 : ℝ) 1) ≠ ⊤) (hΛ' : Λ' (Icc (0 : ℝ) 1) ≠ ⊤) :
    PartitionRateFamily.ofLambda Λ hΛ = PartitionRateFamily.ofLambda Λ' hΛ' := by
  subst Λ'
  rfl

theorem xiPartitionFamily_eq_collisionBiased_of_twoPairRate_eq_zero
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (h : xiTwoPairRate Ξ = 0) :
    xiPartitionFamily Ξ =
      PartitionRateFamily.ofLambda (xiCollisionBiasedLambda Ξ) (measure_ne_top _ _) := by
  have hL := xiCollisionBiasedLambda_eq_firstFamily_of_singleFamily Ξ
    ((xiTwoPairRate_eq_zero_iff Ξ).1 h)
  exact (xiPartitionFamily_eq_ofLambda_of_twoPairRate_eq_zero Ξ h).trans
    (ofLambda_congr hL.symm _ _)

theorem xiTwoPairRate_eq_zero_iff_finite_generators_equal_collisionBiased
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiTwoPairRate Ξ = 0 ↔ ∀ n : ℕ,
      (xiPartitionChain (α := Fin n) Ξ).Q =
        (lambdaPartitionChain (Fin n) (xiCollisionBiasedLambda Ξ)).Q := by
  constructor
  · intro h n
    exact congrArg (fun (F : PartitionRateFamily) => (F.chains n).Q)
      (xiPartitionFamily_eq_collisionBiased_of_twoPairRate_eq_zero Ξ h)
  · intro h
    unfold xiTwoPairRate
    rw [h 4, lambdaPartitionChain_Q, lambdaPartitionQ_bot_twoPair]

end Rhone.Coalescent.ExchangeablePartition
