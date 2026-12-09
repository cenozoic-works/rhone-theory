/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.TwoPairTest
public import Rhone.Coalescent.Xi.Process

/-! # Recovering the Lambda source from the four-label Xi generator -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.Coalescent Finset Filter Function
open scoped ENNReal

noncomputable def xiFirstFamilyMass (p : RankedMass) : unitInterval :=
  ⟨(p.1 1).toReal, ENNReal.toReal_nonneg, by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.1.coe_le_one 1)⟩

theorem measurable_xiFirstFamilyMass : Measurable xiFirstFamilyMass :=
  (measurable_rankedMass_apply 1).ennreal_toReal.subtype_mk

@[simp] theorem xiFirstFamilyMass_singleFamilyRankedMass (x : unitInterval) :
    xiFirstFamilyMass (singleFamilyRankedMass x) = x := by
  apply Subtype.ext
  change ((singleFamilyRankedMass x).1 1).toReal = (x : ℝ)
  rw [singleFamilyRankedMass_one, ENNReal.toReal_ofReal x.property.1]

theorem singleFamilyRankedMass_xiFirstFamilyMass (p : RankedMass) (h : p.1 2 = 0) :
    singleFamilyRankedMass (xiFirstFamilyMass p) = p := by
  have htail (n : ℕ) : p.1 (n + 2) = 0 := by
    have hn : p.1 (n + 2) ≤ p.1 2 := p.2 (show 1 ≤ n + 1 by omega)
    rw [h] at hn
    exact bot_unique hn
  let q := singleFamilyRankedMass (xiFirstFamilyMass p)
  have hpositive (n : ℕ) : q.1 (n + 1) = p.1 (n + 1) := by
    cases n with
    | zero =>
      rw [show q.1 1 = ENNReal.ofReal (xiFirstFamilyMass p) from singleFamilyRankedMass_one _]
      exact ENNReal.ofReal_toReal (p.1.apply_ne_top 1)
    | succ n =>
      exact (singleFamilyRankedMass_tail _ n).trans (htail n).symm
  have hsum (r : PMF ℕ) : r 0 + (∑' n, r (n + 1)) = 1 :=
    (tsum_eq_zero_add' (ENNReal.summable (f := fun n => r (n + 1)))).symm.trans r.tsum_coe
  have ht : (∑' n, p.1 (n + 1)) ≠ ∞ := by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_add_self : _ ≤ p.1 0 + _).trans_eq (hsum p.1))
  apply Subtype.ext
  apply PMF.ext
  intro n
  cases n with
  | zero =>
    change q.1 0 = p.1 0
    have hqsum := hsum q.1
    simp_rw [hpositive] at hqsum
    exact (add_left_inj_of_ne_top ht).1 (hqsum.trans (hsum p.1).symm)
  | succ n => exact hpositive n

theorem mem_range_singleFamilyRankedMass_iff (p : RankedMass) :
    p ∈ Set.range singleFamilyRankedMass ↔ p.1 2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact singleFamilyRankedMass_tail x 0
  · intro hp
    exact ⟨xiFirstFamilyMass p, singleFamilyRankedMass_xiFirstFamilyMass p hp⟩

theorem measurableSet_range_singleFamilyRankedMass :
    MeasurableSet (Set.range singleFamilyRankedMass) :=
  (measurableSet_eq_fun (measurable_rankedMass_apply 2) measurable_const).congr
    (Set.ext mem_range_singleFamilyRankedMass_iff).symm

noncomputable def xiTwoPairRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] : ℝ :=
  (xiPartitionChain Ξ).Q (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition

theorem xiTwoPairRate_eq_zero_iff (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiTwoPairRate Ξ = 0 ↔ ∀ᵐ p ∂Ξ, p ∈ Set.range singleFamilyRankedMass := by
  let π : Finpartition (univ : Finset (Fin 4)) := ⊥
  have hnonneg : 0 ≤ fun p : RankedMass => xiPaintboxQ p π xiTwoPairPartition :=
    fun p => xiPaintboxQ_off_diag_nonneg p π xiTwoPairPartition xiTwoPairPartition_ne_bot.symm
  change (∫ p, xiPaintboxQ p π xiTwoPairPartition ∂Ξ) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg hnonneg (integrable_xiPaintboxQ Ξ π xiTwoPairPartition)]
  constructor
  · intro h
    filter_upwards [h] with p hp
    rw [mem_range_singleFamilyRankedMass_iff]
    by_contra h₂
    exact (xiPaintboxQ_twoPair_pos p h₂).ne' hp
  · intro h
    filter_upwards [h] with p hp
    obtain ⟨x, rfl⟩ := hp
    exact xiPaintboxQ_twoPair_singleFamily x

noncomputable def xiFirstFamilyMeasure (Ξ : Measure RankedMass) : Measure ℝ :=
  (Ξ.map xiFirstFamilyMass).map (Subtype.val : unitInterval → ℝ)

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    IsFiniteMeasure (xiFirstFamilyMeasure Ξ) := by
  unfold xiFirstFamilyMeasure
  infer_instance

theorem xiFirstFamilyMeasure_Icc_compl (Ξ : Measure RankedMass) :
    xiFirstFamilyMeasure Ξ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [xiFirstFamilyMeasure, Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
  rw [show ((Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc 0 1)ᶜ) = ∅ by
    ext x; simp]
  exact measure_empty

theorem lambdaRankedMeasure_xiFirstFamilyMeasure (Ξ : Measure RankedMass)
    (hΞ : ∀ᵐ p ∂Ξ, p ∈ Set.range singleFamilyRankedMass) :
    lambdaRankedMeasure (xiFirstFamilyMeasure Ξ) = Ξ := by
  rw [lambdaRankedMeasure, xiFirstFamilyMeasure,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_map,
    Measure.map_map measurable_singleFamilyRankedMass measurable_xiFirstFamilyMass]
  calc
    _ = Ξ.map id := by
      apply Measure.map_congr
      filter_upwards [hΞ] with p hp
      exact singleFamilyRankedMass_xiFirstFamilyMass p
        ((mem_range_singleFamilyRankedMass_iff p).1 hp)
    _ = _ := Measure.map_id

theorem lambdaPartitionQ_bot_twoPair (Λ : Measure ℝ) :
    lambdaPartitionQ Λ (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition = 0 := by
  rw [lambdaPartitionQ, ite_eq_right xiTwoPairPartition_ne_bot, sub_zero]
  exact sum_eq_zero fun s hs => ite_eq_right (mergeBlocks_bot_ne_xiTwoPairPartition hs)

private theorem xiPartitionFamily_congr {Ξ Ξ' : Measure RankedMass}
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ'] (h : Ξ = Ξ') :
    xiPartitionFamily Ξ = xiPartitionFamily Ξ' := by
  subst Ξ'
  rfl

theorem xiPartitionFamily_eq_ofLambda_of_twoPairRate_eq_zero
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (h : xiTwoPairRate Ξ = 0) :
    xiPartitionFamily Ξ =
      PartitionRateFamily.ofLambda (xiFirstFamilyMeasure Ξ) (measure_ne_top _ _) := by
  have he := lambdaRankedMeasure_xiFirstFamilyMeasure Ξ ((xiTwoPairRate_eq_zero_iff Ξ).1 h)
  exact (xiPartitionFamily_congr he.symm).trans
    (xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda _ _)

theorem xiProcessLaw_eq_infiniteLambdaProcessLaw_of_twoPairRate_eq_zero
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (h : xiTwoPairRate Ξ = 0) :
    xiProcessLaw Ξ = infiniteLambdaProcessLaw
      (Λ := xiFirstFamilyMeasure Ξ) (measure_ne_top _ _) := by
  rw [xiProcessLaw, xiPartitionFamily_eq_ofLambda_of_twoPairRate_eq_zero Ξ h,
    PartitionRateFamily.ofLambda_processLaw]

theorem xiFirstFamilyMeasure_lambdaRankedMeasure (Λ : Measure ℝ) :
    xiFirstFamilyMeasure (lambdaRankedMeasure Λ) = Λ.restrict (Set.Icc 0 1) := by
  rw [xiFirstFamilyMeasure, lambdaRankedMeasure,
    Measure.map_map measurable_xiFirstFamilyMass measurable_singleFamilyRankedMass]
  have he : xiFirstFamilyMass ∘ singleFamilyRankedMass = id :=
    funext xiFirstFamilyMass_singleFamilyRankedMass
  rw [he, Measure.map_id, map_comap_subtype_coe measurableSet_Icc]

theorem xiTwoPairRate_eq_zero_iff_exists_lambdaRankedMeasure (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] :
    xiTwoPairRate Ξ = 0 ↔ ∃ Λ : Measure ℝ, Ξ = lambdaRankedMeasure Λ := by
  constructor
  · intro h
    exact ⟨xiFirstFamilyMeasure Ξ,
      (lambdaRankedMeasure_xiFirstFamilyMeasure Ξ ((xiTwoPairRate_eq_zero_iff Ξ).1 h)).symm⟩
  · rintro ⟨Λ, rfl⟩
    apply (xiTwoPairRate_eq_zero_iff _).2
    rw [lambdaRankedMeasure]
    exact (ae_map_iff measurable_singleFamilyRankedMass.aemeasurable
      measurableSet_range_singleFamilyRankedMass).2
        (ae_of_all _ fun x => Set.mem_range_self x)

theorem xiPartitionChain_Q_zero_of_no_single_merger_of_twoPairRate_eq_zero
    {α : Type*} [Fintype α] [DecidableEq α]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (h : xiTwoPairRate Ξ = 0)
    (π σ : Finpartition (univ : Finset α)) (hne : σ ≠ π)
    (hmerge : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ σ) :
    (xiPartitionChain Ξ).Q π σ = 0 := by
  have hae := (xiTwoPairRate_eq_zero_iff Ξ).1 h
  change (∫ p, xiPaintboxQ p π σ ∂Ξ) = 0
  rw [← integral_zero (α := RankedMass) (μ := Ξ) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [hae] with p hp
  obtain ⟨x, rfl⟩ := hp
  rw [xiPaintboxQ_singleFamilyRankedMass_offdiag _ _ _ hne]
  exact sum_eq_zero fun s hs => ite_eq_right (hmerge s hs)

theorem xiTwoPairRate_eq_zero_iff_no_simultaneous_mergers (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] :
    xiTwoPairRate Ξ = 0 ↔ ∀ (n : ℕ) (π σ : Finpartition (univ : Finset (Fin n))),
      σ ≠ π → (∀ s ∈ mergeSets π, mergeBlocks π s ≠ σ) → (xiPartitionChain Ξ).Q π σ = 0 := by
  constructor
  · intro h n
    exact xiPartitionChain_Q_zero_of_no_single_merger_of_twoPairRate_eq_zero Ξ h
  · intro h
    exact h 4 ⊥ xiTwoPairPartition xiTwoPairPartition_ne_bot
      (fun _ => mergeBlocks_bot_ne_xiTwoPairPartition)

end Rhone.Coalescent.ExchangeablePartition
