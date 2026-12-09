/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.SingleFamilyPaintbox
public import Rhone.Coalescent.Xi.PartitionGenerator

/-! # The Lambda generator as a single-family Xi generator -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Rhone.Coalescent Rhone.MarkovChain Finset
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem lambdaDiracQ_offdiag (x : unitInterval)
    (π σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π) :
    lambdaPartitionQ (Measure.dirac (x : ℝ)) π σ =
      ∑ s ∈ mergeSets π, if mergeBlocks π s = σ then
        (x : ℝ) ^ (s.card - 2) * (1 - (x : ℝ)) ^ (π.parts.card - s.card) else 0 := by
  classical
  rw [lambdaPartitionQ, ite_eq_right hσ, sub_zero]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : mergeBlocks π s = σ
  · rw [ite_eq_left hs, ite_eq_left hs, lambdaRate, setIntegral_dirac]
    simp [x.property]
  · simp [hs]

theorem xiPaintboxQ_singleFamilyRankedMass_offdiag (x : unitInterval)
    (π σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π) :
    xiPaintboxQ (singleFamilyRankedMass x) π σ =
      ∑ s ∈ mergeSets π, if mergeBlocks π s = σ then
        (x : ℝ) ^ (s.card - 2) * (1 - (x : ℝ)) ^ (π.parts.card - s.card) else 0 := by
  classical
  by_cases hx : (x : ℝ) = 0
  · have hzero : paintboxCollisionMass (singleFamilyRankedMass x) = 0 := by
      rw [paintboxCollisionMass_singleFamilyRankedMass, hx]
      norm_num
    rw [xiPaintboxQ, ite_eq_left hzero, ← lambdaDiracQ_offdiag x π σ hσ, hx,
      lambdaPartitionQ_dirac_zero]
    rfl
  · have hp : 0 < (x : ℝ) ^ 2 := sq_pos_of_ne_zero hx
    have hcollision : paintboxCollisionMass (singleFamilyRankedMass x) ≠ 0 := by
      rw [paintboxCollisionMass_singleFamilyRankedMass]
      exact (ENNReal.ofReal_pos.mpr hp).ne'
    rw [xiPaintboxQ, ite_eq_right hcollision, ite_eq_right hσ, sub_zero,
      xiPaintboxLaw_singleFamilyRankedMass_toReal π x σ hσ,
      paintboxCollisionMass_singleFamilyRankedMass, ENNReal.toReal_ofReal hp.le,
      capturePartitionEntry, Finset.sum_div]
    refine sum_congr rfl fun s hs => ?_
    by_cases he : mergeBlocks π s = σ
    · simp only [he, ite_true]
      have hCard : 2 ≤ s.card := (mem_mergeSets.mp hs).2
      have hpow : (x : ℝ) ^ s.card = (x : ℝ) ^ (s.card - 2) * (x : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hCard]
      rw [hpow]
      field_simp
    · simp [he]

private theorem eq_Q_of_offdiag {S : Type*} [Fintype S]
    (A B : RateChain S) (h : ∀ i j, j ≠ i → A.Q i j = B.Q i j) :
    A.Q = B.Q := by
  classical
  ext i j
  by_cases he : j = i
  · subst j
    have hm : A.rate i = B.rate i := by
      rw [A.rate_eq_sum, B.rate_eq_sum]
      exact sum_congr rfl fun j hj => h i j (ne_of_mem_erase hj)
    exact neg_injective hm
  · exact h i j he

theorem xiPaintboxQ_singleFamilyRankedMass_eq_lambdaDirac (x : unitInterval) :
    xiPaintboxQ (α := α) (singleFamilyRankedMass x) =
      lambdaPartitionQ (Measure.dirac (x : ℝ)) := by
  apply eq_Q_of_offdiag (xiPaintboxChain (singleFamilyRankedMass x))
    (lambdaPartitionChain α (Measure.dirac (x : ℝ)))
  intro π σ hσ
  exact (xiPaintboxQ_singleFamilyRankedMass_offdiag x π σ hσ).trans
    (lambdaDiracQ_offdiag x π σ hσ).symm

noncomputable def lambdaRankedMeasure (Λ : Measure ℝ) : Measure RankedMass :=
  (Λ.comap (Subtype.val : unitInterval → ℝ)).map singleFamilyRankedMass

theorem lambdaRankedMeasure_univ (Λ : Measure ℝ) :
    lambdaRankedMeasure Λ Set.univ = Λ (Set.Icc 0 1) := by
  rw [lambdaRankedMeasure, Measure.map_apply measurable_singleFamilyRankedMass MeasurableSet.univ,
    Set.preimage_univ, comap_subtype_coe_apply measurableSet_Icc,
    Set.image_univ, Subtype.range_coe]

theorem isFiniteMeasure_lambdaRankedMeasure (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ∞) :
    IsFiniteMeasure (lambdaRankedMeasure Λ) :=
  ⟨by rw [lambdaRankedMeasure_univ]; exact lt_top_iff_ne_top.mpr hΛ⟩

instance (Λ : Measure ℝ) [IsFiniteMeasure Λ] :
    IsFiniteMeasure (lambdaRankedMeasure Λ) :=
  isFiniteMeasure_lambdaRankedMeasure Λ (measure_ne_top _ _)

private theorem lambdaRankedMeasure_offdiag (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ∞) (π σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π) :
    (∫ p, xiPaintboxQ p π σ ∂lambdaRankedMeasure Λ) = lambdaPartitionQ Λ π σ := by
  classical
  let μ := Λ.comap (Subtype.val : unitInterval → ℝ)
  have hμ : μ Set.univ = Λ (Set.Icc 0 1) := by
    dsimp only [μ]
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact lt_top_iff_ne_top.mpr hΛ⟩
  change (∫ p, xiPaintboxQ p π σ ∂μ.map singleFamilyRankedMass) = _
  rw [integral_map measurable_singleFamilyRankedMass.aemeasurable
    (measurable_xiPaintboxQ π σ).aestronglyMeasurable]
  simp_rw [xiPaintboxQ_singleFamilyRankedMass_offdiag _ π σ hσ]
  rw [lambdaPartitionQ, ite_eq_right hσ, sub_zero, integral_finsetSum]
  · refine sum_congr rfl fun s _ => ?_
    by_cases hs : mergeBlocks π s = σ
    · simp only [hs, ite_true]
      let f (x : ℝ) := x ^ (s.card - 2) * (1 - x) ^ (π.parts.card - s.card)
      change (∫ x : unitInterval, f (x : ℝ) ∂(Λ.comap Subtype.val)) =
        ∫ x in Set.Icc 0 1, f x ∂Λ
      exact integral_subtype_comap measurableSet_Icc f
    · simp [hs]
  · intro s hs
    by_cases he : mergeBlocks π s = σ
    · simp only [he, ite_true]
      have hCont : Continuous (fun x : unitInterval =>
          (x : ℝ) ^ (s.card - 2) * (1 - (x : ℝ)) ^ (π.parts.card - s.card)) := by
        fun_prop
      exact Integrable.of_bound hCont.measurable.aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          obtain ⟨h0, h1⟩ := lambdaIntegrand_mem (m := s.card - 2)
            (n := π.parts.card - s.card) x.property
          rw [Real.norm_of_nonneg h0]
          exact h1)
    · simp [he]

theorem xiPartitionChain_lambdaRankedMeasure_Q_of_finite_on_interval (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ∞) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
    (xiPartitionChain (α := α) (lambdaRankedMeasure Λ)).Q = (lambdaPartitionChain α Λ).Q := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
  apply eq_Q_of_offdiag
  exact lambdaRankedMeasure_offdiag Λ hΛ

theorem xiPartitionChain_lambdaRankedMeasure_Q (Λ : Measure ℝ) [IsFiniteMeasure Λ] :
    (xiPartitionChain (α := α) (lambdaRankedMeasure Λ)).Q = (lambdaPartitionChain α Λ).Q :=
  xiPartitionChain_lambdaRankedMeasure_Q_of_finite_on_interval Λ (measure_ne_top _ _)

theorem xiPartitionChain_lambdaRankedMeasure_semigroup (Λ : Measure ℝ) [IsFiniteMeasure Λ] (t : ℝ) :
    (xiPartitionChain (α := α) (lambdaRankedMeasure Λ)).semigroup t =
      (lambdaPartitionChain α Λ).semigroup t := by
  rw [RateChain.semigroup, RateChain.semigroup, xiPartitionChain_lambdaRankedMeasure_Q]

end Rhone.Coalescent.ExchangeablePartition
