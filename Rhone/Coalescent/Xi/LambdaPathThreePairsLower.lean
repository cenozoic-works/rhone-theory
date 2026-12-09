/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.LambdaPathLower
public import Rhone.Coalescent.Xi.ThreeTwoPairTargets
public import Rhone.MarkovChain.JumpProcesses.NoJumpLaw

/-! # A compact path event detecting all three two-pair first destinations -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.MarkovChain Rhone.Probability Rhone.Coalescent
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

local notation "Parts₄" => Finpartition (univ : Finset (Fin 4))

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiLambda_path_eventTV_threePairs_lower_exact [MetricSpace Parts₄]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (Λ : Measure ℝ)
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts₄)] [BorelSpace (D T Parts₄)] :
    ENNReal.ofReal ((3 * xiTwoPairRate Ξ) *
      ∫ u in (0 : ℝ)..T, Real.exp (-((xiPartitionChain Ξ).rate (⊥ : Parts₄) * u))) ≤
      eventTV ((xiPartitionChain (α := Fin 4) Ξ).pathProbabilityMeasure ⊥ hT :
        Measure (D T Parts₄))
        ((lambdaPartitionChain (Fin 4) Λ).pathProbabilityMeasure ⊥ hT :
          Measure (D T Parts₄)) := by
  let A := xiPartitionChain (α := Fin 4) Ξ
  let B := lambdaPartitionChain (Fin 4) Λ
  let M : Measure (D T Parts₄) := A.pathProbabilityMeasure ⊥ hT
  let N : Measure (D T Parts₄) := B.pathProbabilityMeasure ⊥ hT
  let E := fun j : Fin 3 => firstDestinationEvent hT (⊥ : Parts₄) (xiTwoPairTarget j)
  have hE (j : Fin 3) : MeasurableSet (E j) := measurableSet_firstDestinationEvent hT _ _
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact disjoint_firstDestinationEvent hT (xiTwoPairTarget_ne_bot i)
      (xiTwoPairTarget_ne_bot j) (fun h => hij (xiTwoPairTarget_injective h))
  have hM (j : Fin 3) : M.real (E j) = xiTwoPairRate Ξ *
      ∫ u in (0 : ℝ)..T, Real.exp (-(A.rate (⊥ : Parts₄) * u)) := by
    have h := A.pathProbabilityMeasure_real_firstDestination ⊥ (xiTwoPairTarget j)
      (xiTwoPairTarget_ne_bot j).symm hT
    change M.real (E j) = _ at h
    rw [show A.Q ⊥ (xiTwoPairTarget j) = xiTwoPairRate Ξ from xiTwoPairTarget_Q Ξ j] at h
    exact h
  have hN (j : Fin 3) : N.real (E j) = 0 := by
    have h := B.pathProbabilityMeasure_real_firstDestination ⊥ (xiTwoPairTarget j)
      (xiTwoPairTarget_ne_bot j).symm hT
    rw [show B.Q ⊥ (xiTwoPairTarget j) = 0 from lambdaPartitionQ_bot_xiTwoPairTarget Λ j,
      zero_mul] at h
    exact h
  have hMU : M.real (⋃ j, E j) = (3 * xiTwoPairRate Ξ) *
      ∫ u in (0 : ℝ)..T, Real.exp (-(A.rate (⊥ : Parts₄) * u)) := by
    rw [measureReal_iUnion_fintype hd hE]
    simp only [hM, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hNU : N.real (⋃ j, E j) = 0 := by
    rw [measureReal_iUnion_fintype hd hE]
    simp only [hN, sum_const_zero]
  change ENNReal.ofReal ((3 * xiTwoPairRate Ξ) * _) ≤ eventTV M N
  rw [← hMU]
  have he : ENNReal.ofReal (M.real (⋃ j, E j)) =
      ENNReal.ofReal |M.real (⋃ j, E j) - N.real (⋃ j, E j)| := by
    rw [hNU, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [he]
  exact le_iSup_of_le _ (le_iSup_of_le (MeasurableSet.iUnion hE) le_rfl)

theorem xiLambda_path_eventTV_threePairs_lower [MetricSpace Parts₄]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (Λ : Measure ℝ)
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts₄)] [BorelSpace (D T Parts₄)] :
    ENNReal.ofReal ((3 * xiTwoPairRate Ξ) *
      ∫ u in (0 : ℝ)..T, Real.exp (-((6 * Ξ.real Set.univ) * u))) ≤
      eventTV ((xiPartitionChain (α := Fin 4) Ξ).pathProbabilityMeasure ⊥ hT :
        Measure (D T Parts₄))
        ((lambdaPartitionChain (Fin 4) Λ).pathProbabilityMeasure ⊥ hT :
          Measure (D T Parts₄)) := by
  have hCard : (⊥ : Parts₄).parts.card = 4 := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  have hRate : (xiPartitionChain Ξ).rate (⊥ : Parts₄) ≤ 6 * Ξ.real Set.univ := by
    have h := xiPartitionChain_rate_bound Ξ (⊥ : Parts₄)
    rw [hCard] at h
    norm_num [Measure.real, Nat.choose] at h ⊢
    exact h
  have hInt :
      (∫ u in (0 : ℝ)..T, Real.exp (-((6 * Ξ.real Set.univ) * u))) ≤
        ∫ u in (0 : ℝ)..T, Real.exp (-((xiPartitionChain Ξ).rate (⊥ : Parts₄) * u)) := by
    apply intervalIntegral.integral_mono_on hT.le
    · exact (by fun_prop : Continuous
        (fun u : ℝ => Real.exp (-((6 * Ξ.real Set.univ) * u)))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous
        (fun u : ℝ => Real.exp (-((xiPartitionChain Ξ).rate (⊥ : Parts₄) * u)))).intervalIntegrable
        _ _
    · intro u hu
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hRate hu.1))
  have hq : 0 ≤ 3 * xiTwoPairRate Ξ := mul_nonneg (by norm_num) (xiTwoPairRate_nonneg Ξ)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hInt hq)).trans
    (xiLambda_path_eventTV_threePairs_lower_exact Ξ Λ hT)

theorem xiLambda_path_eventTV_threePairs_lower_linear [MetricSpace Parts₄]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (Λ : Measure ℝ)
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts₄)] [BorelSpace (D T Parts₄)] :
    ENNReal.ofReal ((3 * xiTwoPairRate Ξ) * (T * Real.exp (-((6 * Ξ.real Set.univ) * T)))) ≤
      eventTV ((xiPartitionChain (α := Fin 4) Ξ).pathProbabilityMeasure ⊥ hT :
        Measure (D T Parts₄))
        ((lambdaPartitionChain (Fin 4) Λ).pathProbabilityMeasure ⊥ hT :
          Measure (D T Parts₄)) := by
  have hM : 0 ≤ (6 : ℝ) * Ξ.real Set.univ := mul_nonneg (by norm_num) measureReal_nonneg
  have hInt : T * Real.exp (-((6 * Ξ.real Set.univ) * T)) ≤
      ∫ u in (0 : ℝ)..T, Real.exp (-((6 * Ξ.real Set.univ) * u)) := by
    have hc : (∫ _u in (0 : ℝ)..T, Real.exp (-((6 * Ξ.real Set.univ) * T))) =
        T * Real.exp (-((6 * Ξ.real Set.univ) * T)) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hc]
    apply intervalIntegral.integral_mono_on hT.le
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous
        (fun u : ℝ => Real.exp (-((6 * Ξ.real Set.univ) * u)))).intervalIntegrable _ _
    · intro u hu
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hu.2 hM))
  have hq : 0 ≤ 3 * xiTwoPairRate Ξ := mul_nonneg (by norm_num) (xiTwoPairRate_nonneg Ξ)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hInt hq)).trans
    (xiLambda_path_eventTV_threePairs_lower Ξ Λ hT)

end Rhone.Coalescent.ExchangeablePartition
