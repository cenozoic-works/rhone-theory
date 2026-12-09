/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CollisionBiasedLambda

/-! # Single-family moments of the collision-weighted Lambda measure -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Finset Filter Rhone.Coalescent MohleSagitov.XiExpansion
open scoped ENNReal

private theorem kingLeaf_single_shift (i k : ℕ) :
    kingLeaf (Finsupp.single i (k + 2)) = (0 : ℝ) ^ k := by
  by_cases hk : k = 0
  · subst k
    rw [pow_zero, kingLeaf, ite_eq_left ⟨i, rfl⟩]
  · have hno : ¬ ∃ j, Finsupp.single i (k + 2) = Finsupp.single j 2 := by
      rintro ⟨j, he⟩
      have hn := congrArg (fun s : ℕ →₀ ℕ => s i) he
      by_cases hij : i = j
      · subst j
        simp at hn
        omega
      · simp [Ne.symm hij] at hn
    rw [kingLeaf, ite_eq_right hno, zero_pow hk]

theorem xiCentralProfile_single_eq_collisionBiasedFamilyLaw (p : RankedMass) (i k : ℕ) :
    xiCentralProfile p (Finsupp.single i (k + 2)) =
      (∫⁻ x : unitInterval, ENNReal.ofReal ((x : ℝ) ^ k) ∂xiCollisionBiasedFamilyLaw p).toReal := by
  classical
  have hf : Measurable (fun x : unitInterval => ENNReal.ofReal ((x : ℝ) ^ k)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
  rw [lintegral_xiCollisionBiasedFamilyLaw _ _ hf]
  by_cases hC : paintboxCollisionMass p = 0
  · rw [xiCentralProfile, ite_eq_left hC, ite_eq_left hC, kingLeaf_single_shift]
    exact (ENNReal.toReal_ofReal (pow_nonneg (by norm_num) k)).symm
  · have hk : (∀ j, Finsupp.single i (k + 2) j ≠ 1) ∧
        ∃ j, 2 ≤ Finsupp.single i (k + 2) j := by
      constructor
      · intro j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Ne.symm hj]
      · exact ⟨i, by simp⟩
    rw [xiCentralProfile, ite_eq_right hC, ite_eq_right hC, ite_eq_left hk,
      xiInjPower_single _ i _ (by omega)]
    congr 1
    simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, xiFamilyCollisionWeight]
    apply tsum_congr
    intro j
    have he : ENNReal.ofReal (((xiFamilyMass p j : unitInterval) : ℝ) ^ k) =
        (p.1 (j + 1)) ^ k := by
      rw [ENNReal.ofReal_pow (xiFamilyMass p j).property.1]
      exact congrArg (fun a : ℝ≥0∞ => a ^ k) (ENNReal.ofReal_toReal (p.1.apply_ne_top _))
    rw [he, pow_add]
    ac_rfl

theorem lambdaRate_collisionBiased_eq_xiCentralLeaf (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (i k : ℕ) :
    lambdaRate (xiCollisionBiasedLambda Ξ) (k + 2) (k + 2) =
      xiCentralLeaf Ξ (Finsupp.single i (k + 2)) := by
  let μ := Ξ.bind xiCollisionBiasedFamilyLaw
  let f (x : unitInterval) : ℝ≥0∞ := ENNReal.ofReal ((x : ℝ) ^ k)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
  have hfun :
      (fun p => xiCentralProfile p (Finsupp.single i (k + 2))) =
        fun p => (∫⁻ x, f x ∂xiCollisionBiasedFamilyLaw p).toReal :=
    funext fun p => xiCentralProfile_single_eq_collisionBiasedFamilyLaw p i k
  unfold lambdaRate
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [← integral_subtype_comap measurableSet_Icc]
  change (∫ x : unitInterval, (x : ℝ) ^ k ∂((μ.map Subtype.val).comap Subtype.val)) = _
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_map]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x : unitInterval => pow_nonneg x.property.1 k)
    (measurable_subtype_coe.pow_const k).aestronglyMeasurable]
  change (∫⁻ x, f x ∂Ξ.bind xiCollisionBiasedFamilyLaw).toReal = _
  rw [Measure.lintegral_bind measurable_xiCollisionBiasedFamilyLaw.aemeasurable hf.aemeasurable]
  unfold xiCentralLeaf
  have hm : Measurable (fun p => (∫⁻ x, f x ∂xiCollisionBiasedFamilyLaw p).toReal) :=
    ((Measure.measurable_lintegral hf).comp measurable_xiCollisionBiasedFamilyLaw).ennreal_toReal
  rw [hfun, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hm.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro p
  apply (ENNReal.ofReal_toReal _).symm
  have hb : (∫⁻ x, f x ∂xiCollisionBiasedFamilyLaw p) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : unitInterval, 1 ∂xiCollisionBiasedFamilyLaw p := by
        apply lintegral_mono
        intro x
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (pow_le_one₀ x.property.1 x.property.2)
      _ = 1 := by simp
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hb

theorem xiCollisionBiasedLambda_eq_firstFamily_of_singleFamily (Ξ : Measure RankedMass)
    (hΞ : ∀ᵐ p ∂Ξ, p ∈ Set.range singleFamilyRankedMass) :
    xiCollisionBiasedLambda Ξ = xiFirstFamilyMeasure Ξ := by
  rw [xiCollisionBiasedLambda, xiFirstFamilyMeasure,
    ← Measure.bind_dirac_eq_map Ξ measurable_xiFirstFamilyMass]
  congr 1
  apply Measure.bind_congr_right
  filter_upwards [hΞ] with p hp
  obtain ⟨x, rfl⟩ := hp
  rw [xiFirstFamilyMass_singleFamilyRankedMass, xiCollisionBiasedFamilyLaw_singleFamily]

end Rhone.Coalescent.ExchangeablePartition
