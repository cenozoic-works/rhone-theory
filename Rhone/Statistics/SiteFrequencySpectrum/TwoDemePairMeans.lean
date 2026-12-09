/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.IslandPairwise
public import Rhone.Coalescent.Xi.NearKingmanGenerator
public import Rhone.Coalescent.MohleSagitov.RankedSimplexMass

/-! # Labelled two-deme pair laws from local merger generators -/

@[expose] public section

namespace Rhone.Statistics.TwoDemePair

open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain
open Rhone.Coalescent.MohleSagitov.XiExpansion
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

abbrev LocalPartition := Finpartition (univ : Finset (Fin 2))
abbrev State := IslandPair.State 2
abbrev Path := IslandPairWatterson.Path 2

private theorem top_ne_bot : (⊤ : LocalPartition) ≠ ⊥ := by
  intro he
  have h := card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin 2)))
  rw [he, Finpartition.card_bot, card_singleton, card_univ, Fintype.card_fin] at h
  omega

private theorem local_bot_card : (⊥ : LocalPartition).parts.card = 2 := by simp

private theorem local_mergeSets :
    mergeSets (⊥ : LocalPartition) = {(⊥ : LocalPartition).parts} := by
  ext s
  rw [mem_mergeSets, mem_singleton]
  constructor
  · rintro ⟨hsub, hc⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rwa [local_bot_card])
  · rintro rfl
    exact ⟨Subset.rfl, by rw [local_bot_card]⟩

private theorem local_full_merge :
    mergeBlocks (⊥ : LocalPartition) (⊥ : LocalPartition).parts = ⊤ := by
  have hne : (⊥ : LocalPartition).parts.Nonempty := by
    rw [← Finset.card_pos, local_bot_card]
    decide
  have ht : (⊤ : LocalPartition) =
      Finpartition.indiscrete (by decide : (univ : Finset (Fin 2)) ≠ ⊥) := by
    apply le_antisymm _ le_top
    intro a _
    exact ⟨univ, by simp, subset_univ a⟩
  apply Finpartition.ext
  rw [parts_mergeBlocks Subset.rfl hne, Finpartition.sup_parts, sdiff_self, ht]
  rfl

/-- The unique Kingman merger on the two distinct local labels has rate one. -/
theorem kingman_local_merge_rate : (partitionChain (Fin 2)).Q (⊥ : LocalPartition) ⊤ = 1 := by
  have hm : (⊤ : LocalPartition) ∈ merges (⊥ : LocalPartition) := by
    rw [merges, mem_image]
    refine ⟨(⊥ : LocalPartition).parts, ?_, local_full_merge⟩
    exact mem_powersetCard.mpr ⟨Subset.rfl, local_bot_card⟩
  simp [partitionChain_Q, partitionQ, hm, top_ne_bot]

/-- The Lambda two-label entry is the defining `lambdaRate Λ 2 2`. -/
theorem lambda_local_merge_rate (Λ : Measure ℝ) :
    (lambdaPartitionChain (Fin 2) Λ).Q (⊥ : LocalPartition) ⊤ = lambdaRate Λ 2 2 := by
  rw [lambdaPartitionChain_Q, lambdaPartitionQ, local_mergeSets, sum_singleton,
    local_full_merge, ite_eq_left rfl, ite_eq_right top_ne_bot, sub_zero, local_bot_card]

/-- Under a unit interval mass of one the Lambda pair is locally normalized. -/
theorem lambda_local_merge_rate_normalized (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) = 1) :
    (lambdaPartitionChain (Fin 2) Λ).Q (⊥ : LocalPartition) ⊤ = 1 := by
  rw [lambda_local_merge_rate]
  simp [lambdaRate, measureReal_def, hΛ]

/-- Unit Xi mass gives unit pair merger in the collision-normalized generator. -/
theorem xi_local_merge_rate_normalized (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ Set.univ = 1) : (xiPartitionChain Ξ).Q (⊥ : LocalPartition) ⊤ = 1 := by
  rw [xiPartitionChain_two_pair_eq_mass]
  simp [measureReal_def, hΞ]

/-- The three independent transitions are first-label migration, second-label
migration, and a local partition merger whenever the labels occupy the same deme. -/
noncomputable def labelledRate (R : RateChain LocalPartition) : State → State → ℝ
  | none, _ => 0
  | some (a, b), none => if a = b then R.Q ⊥ ⊤ else 0
  | some (a, b), some (x, y) =>
    (if x = 1 - a ∧ y = b then (1 / 2 : ℝ) else 0) +
    (if x = a ∧ y = 1 - b then (1 / 2 : ℝ) else 0)

noncomputable def labelledQ (R : RateChain LocalPartition) (s t : State) : ℝ :=
  labelledRate R s t - if s = t then ∑ u, labelledRate R s u else 0

/-- The five-state process retains the ordered pair of deme labels until merger. -/
noncomputable def labelledChain (R : RateChain LocalPartition) : RateChain State where
  Q := labelledQ R
  off_diag_nonneg s t hst := by
    rw [labelledQ, ite_eq_right hst, sub_zero]
    cases s with
    | none => rfl
    | some v =>
      rcases v with ⟨a,b⟩
      cases t with
      | none =>
        apply ite_nonneg
        · exact R.off_diag_nonneg _ _ top_ne_bot.symm
        · exact le_rfl
      | some v =>
        rcases v with ⟨x,y⟩
        apply add_nonneg <;> exact ite_nonneg (by norm_num) le_rfl
  row_sum s := by simp [labelledQ, sum_sub_distrib]

private theorem rateChain_eq_of_matrix {S : Type*} [Fintype S] {A B : RateChain S}
    (h : A.Q = B.Q) : A = B := by
  cases A with
  | mk a ha ha' =>
    cases B with
    | mk b hb hb' =>
      change a = b at h
      subst b
      rfl

/-- Equality is at the level of all labelled generator entries, including
holding rates and the absorbing state. -/
theorem labelledChain_eq_island (R : RateChain LocalPartition) (hr : R.Q ⊥ ⊤ = 1) :
    labelledChain R = IslandPair.chain 2 (1 / 2) 1 (by norm_num) (by norm_num) := by
  have he : labelledRate R = IslandPair.eventRate 2 (1 / 2) 1 := by
    funext s t
    cases s with
    | none => rfl
    | some v =>
      rcases v with ⟨a,b⟩
      cases t with
      | none => simp [labelledRate, IslandPair.eventRate, hr]
      | some v =>
        rcases v with ⟨x,y⟩
        fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
          norm_num [labelledRate, IslandPair.eventRate, IslandPair.destinationRate]
  apply rateChain_eq_of_matrix
  change labelledQ R = IslandPair.generator 2 (1 / 2) 1
  funext s t
  simp only [labelledQ, IslandPair.generator, he]

noncomputable def localTime (R : RateChain State) (p : Path) : ℝ≥0∞ :=
  R.timeBefore {none} p

theorem measurable_localTime (R : RateChain State) : Measurable (localTime R) := by
  unfold localTime RateChain.timeBefore RateChain.costBefore RateChain.holdTime
  refine Measurable.tsum fun k => ?_
  have hpos : Measurable fun p : Path => p.1 k := (measurable_pi_apply k).comp measurable_fst
  have hwait : Measurable fun p : Path => p.2 k := (measurable_pi_apply k).comp measurable_snd
  refine Measurable.ite (hpos (MeasurableSet.of_discrete (s := ({none} : Set State))))
    measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (hwait.div ((Measurable.of_discrete (f := R.rate)).comp hpos)))

/-- Conditional mutations on one branch before merger at rate μ. -/
noncomputable def markKernel (R : RateChain State) (μ : ℝ≥0) :
    Kernel Path ℕ where
  toFun p := poissonMeasure (μ * (localTime R p).toNNReal)
  measurable' := Rhone.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul (measurable_localTime R).ennreal_toNNReal)

instance (R : RateChain State) (μ : ℝ≥0) : IsMarkovKernel (markKernel R μ) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

/-- Conditional on the labelled genealogy, the two branch processes superpose
to the total segregating-site mark process. -/
theorem markKernel_pair_sum (R : RateChain State) (μ : ℝ≥0) (p : Path) :
    (((markKernel R μ).prod (markKernel R μ)) p).map
        (fun z : ℕ × ℕ => z.1 + z.2) = markKernel R (2 * μ) p := by
  rw [Kernel.prod_apply]
  change ((poissonMeasure _).prod (poissonMeasure _)).map
      (fun z : ℕ × ℕ => z.1 + z.2) = poissonMeasure _
  calc
    _ = poissonMeasure (μ * (localTime R p).toNNReal + μ * (localTime R p).toNNReal) :=
      poissonMeasure_conv_poissonMeasure _ _
    _ = _ := by rw [← two_mul, mul_assoc]

noncomputable def branchMarkedLaw (R : RateChain LocalPartition) (μ : ℝ≥0)
    (a b : Fin 2) : Measure (Path × (ℕ × ℕ)) :=
  let C := labelledChain R
  C.jumpHoldLaw (some (a,b)) ⊗ₘ (markKernel C μ).prod (markKernel C μ)

noncomputable def totalMarkedLaw (R : RateChain LocalPartition) (μ : ℝ≥0)
    (a b : Fin 2) : Measure (Path × ℕ) :=
  let C := labelledChain R
  C.jumpHoldLaw (some (a,b)) ⊗ₘ markKernel C (2 * μ)

theorem branchMarkedLaw_eq_island (R : RateChain LocalPartition) (hr : R.Q ⊥ ⊤ = 1)
    (μ : ℝ≥0) (a b : Fin 2) :
    branchMarkedLaw R μ a b =
      IslandPairAllelicIdentity.markedPairLaw (1 / 2) 1 (by norm_num) (by norm_num) μ a b := by
  unfold branchMarkedLaw
  rw [labelledChain_eq_island R hr]
  rfl

theorem totalMarkedLaw_eq_island (R : RateChain LocalPartition) (hr : R.Q ⊥ ⊤ = 1)
    (μ : ℝ≥0) (a b : Fin 2) :
    totalMarkedLaw R μ a b =
      IslandPairWatterson.markedLaw 2 (1 / 2) 1 (by norm_num) (by norm_num) μ a b := by
  unfold totalMarkedLaw
  rw [labelledChain_eq_island R hr]
  rfl

noncomputable def pairMean (R : RateChain LocalPartition) (θ : ℝ≥0) : ℝ :=
  ∫ z : Path × (ℕ × ℕ), (IslandPairwise.pairwiseDifferences z.2 : ℝ)
    ∂branchMarkedLaw R (θ / 2) 0 0

noncomputable def wattersonMean (R : RateChain LocalPartition) (θ : ℝ≥0) : ℝ :=
  ∫ z : Path × ℕ, IslandPairWatterson.pairEstimator z.2 ∂totalMarkedLaw R (θ / 2) 0 0

theorem pairMean_eq (R : RateChain LocalPartition) (hr : R.Q ⊥ ⊤ = 1) (θ : ℝ≥0) :
    pairMean R θ = 2 * (θ : ℝ) := by
  unfold pairMean
  rw [branchMarkedLaw_eq_island R hr]
  exact IslandPairwise.deme_units_same 1 (by norm_num) θ 0

theorem wattersonMean_eq (R : RateChain LocalPartition) (hr : R.Q ⊥ ⊤ = 1) (θ : ℝ≥0) :
    wattersonMean R θ = 2 * (θ : ℝ) := by
  unfold wattersonMean
  rw [totalMarkedLaw_eq_island R hr, IslandPairWatterson.same_deme_mean 2 (by norm_num)]
  push_cast
  ring

/-- A unit Lambda star measure is an admissible local multiple-merger model. -/
noncomputable def starLocal : RateChain LocalPartition :=
  lambdaPartitionChain (Fin 2) (Measure.dirac 1)

/-- The Xi witness has two simultaneously active equal paintbox families. -/
noncomputable def halfFamilies : RankedSimplex :=
  ⟨fun n => if n < 2 then (1 / 2 : ℝ) else 0, by
    refine ⟨fun n => ite_nonneg (by norm_num) le_rfl, ?_, ?_⟩
    · intro i j hij
      change (if j < 2 then (1 / 2 : ℝ) else 0) ≤ (if i < 2 then 1 / 2 else 0)
      by_cases hj : j < 2
      · simp [hj, hij.trans_lt hj]
      · rw [ite_eq_right hj]
        exact ite_nonneg (by norm_num) le_rfl
    · intro n
      by_cases hn : 2 ≤ n
      · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hn) (fun i _ hi => by
          simp only [mem_range, not_lt] at hi
          simp [not_lt.mpr hi])]
        norm_num [Finset.sum_range_succ]
      · have hn' : n = 0 ∨ n = 1 := by omega
        rcases hn' with rfl | rfl <;> norm_num⟩

noncomputable def twoFamilyLocal : RateChain LocalPartition :=
  xiPartitionChain (Measure.dirac (simplexToMass halfFamilies))

theorem starLocal_merge_rate : starLocal.Q ⊥ ⊤ = 1 := by
  apply lambda_local_merge_rate_normalized
  rw [Measure.dirac_apply' _ measurableSet_Icc]
  norm_num

theorem twoFamilyLocal_merge_rate : twoFamilyLocal.Q ⊥ ⊤ = 1 := by
  apply xi_local_merge_rate_normalized
  simp

theorem kingman_pair_counterexample :
    pairMean (partitionChain (Fin 2)) 1 ≠ 1 := by
  rw [pairMean_eq _ kingman_local_merge_rate]
  norm_num

theorem lambda_pair_counterexample : pairMean starLocal 1 ≠ 1 := by
  rw [pairMean_eq _ starLocal_merge_rate]
  norm_num

theorem xi_pair_counterexample : pairMean twoFamilyLocal 1 ≠ 1 := by
  rw [pairMean_eq _ twoFamilyLocal_merge_rate]
  norm_num

theorem lambda_watterson_counterexample : wattersonMean starLocal 1 ≠ 1 := by
  rw [wattersonMean_eq _ starLocal_merge_rate]
  norm_num

end Rhone.Statistics.TwoDemePair
