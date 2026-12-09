/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.SingleFamilyConverse
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # The Lambda measure obtained by sampling a Xi family with collision weights -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Finset Filter MohleSagitov.XiExpansion
open scoped ENNReal

noncomputable def xiFamilyMass (p : RankedMass) (i : ℕ) : unitInterval :=
  ⟨(p.1 (i + 1)).toReal, ENNReal.toReal_nonneg, by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.1.coe_le_one (i + 1))⟩

theorem measurable_xiFamilyMass (i : ℕ) : Measurable (fun p => xiFamilyMass p i) :=
  (measurable_rankedMass_apply (i + 1)).ennreal_toReal.subtype_mk

noncomputable def xiFamilyCollisionWeight (p : RankedMass) (i : ℕ) : ℝ≥0∞ :=
  p.1 (i + 1) ^ 2 / paintboxCollisionMass p

theorem measurable_xiFamilyCollisionWeight (i : ℕ) :
    Measurable (fun p => xiFamilyCollisionWeight p i) :=
  ((measurable_rankedMass_apply (i + 1)).pow_const 2).div measurable_paintboxCollisionMass

noncomputable def xiCollisionBiasedFamilyLaw (p : RankedMass) : Measure unitInterval :=
  if paintboxCollisionMass p = 0 then Measure.dirac 0 else
    Measure.sum (fun i => xiFamilyCollisionWeight p i • Measure.dirac (xiFamilyMass p i))

theorem measurable_xiCollisionBiasedFamilyLaw : Measurable xiCollisionBiasedFamilyLaw := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : (fun p => xiCollisionBiasedFamilyLaw p s) =
      fun p => if paintboxCollisionMass p = 0 then Measure.dirac (0 : unitInterval) s else
        ∑' i : ℕ, xiFamilyCollisionWeight p i * Measure.dirac (xiFamilyMass p i) s := by
    funext p
    by_cases hp : paintboxCollisionMass p = 0
    · simp only [xiCollisionBiasedFamilyLaw, ite_eq_left hp]
    · simp only [xiCollisionBiasedFamilyLaw, ite_eq_right hp, Measure.sum_apply _ hs,
        Measure.smul_apply, smul_eq_mul]
  rw [he]
  refine Measurable.ite (measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const)
    measurable_const (Measurable.tsum fun i => ?_)
  exact (measurable_xiFamilyCollisionWeight i).mul
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_xiFamilyMass i)))

instance (p : RankedMass) : IsProbabilityMeasure (xiCollisionBiasedFamilyLaw p) where
  measure_univ := by
    by_cases hp : paintboxCollisionMass p = 0
    · simp [xiCollisionBiasedFamilyLaw, hp]
    · have ht : paintboxCollisionMass p ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)
      simp only [xiCollisionBiasedFamilyLaw, ite_eq_right hp,
        Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
        measure_univ, mul_one, xiFamilyCollisionWeight, div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← paintboxCollisionMass, ENNReal.mul_inv_cancel hp ht]

noncomputable def xiCollisionBiasedLambda (Ξ : Measure RankedMass) : Measure ℝ :=
  (Ξ.bind xiCollisionBiasedFamilyLaw).map (Subtype.val : unitInterval → ℝ)

theorem xiCollisionBiasedLambda_univ (Ξ : Measure RankedMass) :
    xiCollisionBiasedLambda Ξ Set.univ = Ξ Set.univ := by
  simp only [xiCollisionBiasedLambda, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ,
    Measure.bind_apply MeasurableSet.univ measurable_xiCollisionBiasedFamilyLaw.aemeasurable,
    measure_univ, lintegral_const, one_mul]

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    IsFiniteMeasure (xiCollisionBiasedLambda Ξ) :=
  ⟨by rw [xiCollisionBiasedLambda_univ]; exact measure_lt_top _ _⟩

theorem xiCollisionBiasedLambda_Icc_compl (Ξ : Measure RankedMass) :
    xiCollisionBiasedLambda Ξ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [xiCollisionBiasedLambda, Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
  have he : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc 0 1)ᶜ = ∅ := by
    ext x
    simp
  rw [he, measure_empty]

theorem lintegral_xiCollisionBiasedFamilyLaw (p : RankedMass)
    (f : unitInterval → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂xiCollisionBiasedFamilyLaw p) =
      if paintboxCollisionMass p = 0 then f 0 else
        ∑' i, xiFamilyCollisionWeight p i * f (xiFamilyMass p i) := by
  by_cases hC : paintboxCollisionMass p = 0
  · simp [xiCollisionBiasedFamilyLaw, hC, lintegral_dirac' _ hf]
  · simp only [xiCollisionBiasedFamilyLaw, ite_eq_right hC, lintegral_sum_measure,
      lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hf]

theorem xiCollisionBiasedFamilyLaw_singleFamily (x : unitInterval) :
    xiCollisionBiasedFamilyLaw (singleFamilyRankedMass x) = Measure.dirac x := by
  by_cases hx : (x : ℝ) = 0
  · have he : x = 0 := Subtype.ext hx
    subst x
    simp [xiCollisionBiasedFamilyLaw, paintboxCollisionMass_singleFamilyRankedMass]
  · have hC : paintboxCollisionMass (singleFamilyRankedMass x) ≠ 0 := by
      rw [paintboxCollisionMass_singleFamilyRankedMass]
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hx)).ne'
    rw [xiCollisionBiasedFamilyLaw, ite_eq_right hC]
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single 0]
    · have heq : xiFamilyMass (singleFamilyRankedMass x) 0 = x := by
        apply Subtype.ext
        change (ENNReal.ofReal (x : ℝ)).toReal = (x : ℝ)
        simp [ENNReal.toReal_ofReal x.property.1]
      have hw : xiFamilyCollisionWeight (singleFamilyRankedMass x) 0 = 1 := by
        unfold xiFamilyCollisionWeight
        rw [Nat.zero_add, singleFamilyRankedMass_one, ← ENNReal.ofReal_pow x.property.1,
          ← paintboxCollisionMass_singleFamilyRankedMass, ENNReal.div_self hC]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one _)
      rw [hw, one_smul, heq]
    · intro n hn
      obtain _ | n := n
      · exact (hn rfl).elim
      · have hz : xiFamilyCollisionWeight (singleFamilyRankedMass x) n.succ = 0 := by
          change (singleFamilyRankedMass x).1 (n + 2) ^ 2 /
            paintboxCollisionMass (singleFamilyRankedMass x) = 0
          rw [singleFamilyRankedMass_tail, zero_pow (by decide : 2 ≠ 0), ENNReal.zero_div]
        rw [hz, zero_smul]
        rfl

end Rhone.Coalescent.ExchangeablePartition
