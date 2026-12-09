/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.KingmanTripleTest
public import Rhone.Coalescent.MohleSagitov.XiGenerator.SingleFamilyConverse

/-! # Quantitative source concentration from low-sample merger rates -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.Coalescent Finset Filter Function
open scoped ENNReal

private def twoPairWord (a : Fin 4) : ℕ := if xiTwoPairGroup a then 1 else 2

private theorem kerPartition_twoPairWord : kerPartition twoPairWord = xiTwoPairPartition := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [xiTwoPairPartition, mem_part_kerPartition, mem_part_kerPartition]
  cases ha : xiTwoPairGroup a <;> cases hb : xiTwoPairGroup b <;> simp [twoPairWord, ha, hb]

theorem xiPaintboxLaw_twoPair_lower_bound (p : RankedMass) :
    p.1 2 ^ 4 ≤
      xiPaintboxLaw p (⊥ : Finpartition (univ : Finset (Fin 4))) {xiTwoPairPartition} := by
  have hword := xiPaintboxLaw_kerPartition_word_lower_bound p twoPairWord (fun a => by
    unfold twoPairWord
    split <;> decide)
  rw [kerPartition_twoPairWord] at hword
  refine le_trans ?_ hword
  calc
    p.1 2 ^ 4 = ∏ _a : Fin 4, p.1 2 := by simp
    _ ≤ ∏ a, p.1 (twoPairWord a) := by
      apply Finset.prod_le_prod
      intro a _
      unfold twoPairWord
      split
      · exact p.2 (by decide : 0 ≤ 1)
      · exact le_rfl

theorem xiPaintboxQ_twoPair_lower_bound (p : RankedMass) :
    ((p.1 2).toReal) ^ 4 ≤
      xiPaintboxQ p (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition := by
  by_cases hC : paintboxCollisionMass p = 0
  · have h₂ := (paintboxCollisionMass_eq_zero_iff p).1 hC 1
    rw [h₂, ENNReal.toReal_zero, zero_pow (by decide : 4 ≠ 0)]
    exact xiPaintboxQ_off_diag_nonneg _ _ _ xiTwoPairPartition_ne_bot.symm
  · have hc : (paintboxCollisionMass p).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (paintboxCollisionMass_le_one p)
    have hcp : 0 < (paintboxCollisionMass p).toReal :=
      ENNReal.toReal_pos hC
        (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p))
    have hLb := ENNReal.toReal_mono (measure_ne_top _ _) (xiPaintboxLaw_twoPair_lower_bound p)
    rw [ENNReal.toReal_pow] at hLb
    simp only [xiPaintboxQ, ite_eq_right hC, ite_eq_right xiTwoPairPartition_ne_bot, sub_zero]
    apply (le_div_iff₀ hcp).2
    exact (mul_le_of_le_one_right (pow_nonneg ENNReal.toReal_nonneg _) hc).trans hLb

theorem xiSecondFamily_fourth_moment_le_twoPairRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    (∫ p, ((p.1 2).toReal) ^ 4 ∂Ξ) ≤ xiTwoPairRate Ξ := by
  have hm : Measurable (fun p : RankedMass => ((p.1 2).toReal) ^ 4) :=
    (measurable_rankedMass_apply 2).ennreal_toReal.pow_const _
  have hi : Integrable (fun p : RankedMass => ((p.1 2).toReal) ^ 4) Ξ := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    apply ae_of_all
    intro p
    rw [Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _)]
    apply pow_le_one₀ ENNReal.toReal_nonneg
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.1.coe_le_one 2)
  exact integral_mono hi (integrable_xiPaintboxQ _ _ _) xiPaintboxQ_twoPair_lower_bound

private theorem xiPaintboxQ_threshold_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (univ : Finset α)) (hne : π ≠ σ)
    (f : RankedMass → ℝ) (hf : Measurable f) (n : ℕ)
    (hLb : ∀ p, f p ^ n ≤ xiPaintboxQ p π σ)
    (ε : ℝ) (hε : 0 < ε) :
    Ξ.real {p | ε ≤ f p} ≤ (xiPartitionChain Ξ).Q π σ / ε ^ n := by
  let A : Set RankedMass := {p | ε ≤ f p}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have hi : Integrable (A.indicator (fun _ => ε ^ n)) Ξ :=
    (integrable_const _).indicator hA
  have hpoint (p : RankedMass) :
      A.indicator (fun _ => ε ^ n) p ≤ xiPaintboxQ p π σ := by
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp]
      exact (pow_le_pow_left₀ hε.le hp n).trans (hLb p)
    · rw [Set.indicator_of_notMem hp]
      exact xiPaintboxQ_off_diag_nonneg _ _ _ hne
  have h := integral_mono hi (integrable_xiPaintboxQ Ξ _ _) hpoint
  rw [integral_indicator_const _ hA, smul_eq_mul] at h
  exact (le_div_iff₀ (pow_pos hε n)).2 h

theorem xiSecondFamily_mass_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (ε : ℝ) (hε : 0 < ε) :
    Ξ.real {p | ε ≤ (p.1 2).toReal} ≤ xiTwoPairRate Ξ / ε ^ 4 :=
  xiPaintboxQ_threshold_bound Ξ ⊥ xiTwoPairPartition xiTwoPairPartition_ne_bot.symm
    _ (measurable_rankedMass_apply 2).ennreal_toReal 4 xiPaintboxQ_twoPair_lower_bound ε hε

theorem paintboxCollisionMass_le_first_family (p : RankedMass) :
    paintboxCollisionMass p ≤ p.1 1 := by
  have hsum : p.1 0 + (∑' n, p.1 (n + 1)) = 1 :=
    (tsum_eq_zero_add' (ENNReal.summable (f := fun n => p.1 (n + 1)))).symm.trans p.1.tsum_coe
  have ht : (∑' n, p.1 (n + 1)) ≤ 1 :=
    (le_add_self : _ ≤ p.1 0 + _).trans_eq hsum
  calc
    paintboxCollisionMass p ≤ ∑' n, p.1 1 * p.1 (n + 1) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [pow_two]
      exact mul_le_mul_left (p.2 (Nat.zero_le n)) _
    _ = p.1 1 * ∑' n, p.1 (n + 1) := ENNReal.tsum_mul_left
    _ ≤ p.1 1 := by simpa using mul_le_mul_right ht (p.1 1)

theorem xiPaintboxQ_triple_lower_bound (p : RankedMass) :
    ((p.1 1).toReal) ^ 2 ≤
      xiPaintboxQ p (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ := by
  by_cases hC : paintboxCollisionMass p = 0
  · have h₁ := (paintboxCollisionMass_eq_zero_iff_first_family p).1 hC
    rw [h₁, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0),
      (xiPaintboxQ_triple_eq_zero_iff p).2 hC]
  · have hc := ENNReal.toReal_mono (p.1.apply_ne_top 1) (paintboxCollisionMass_le_first_family p)
    have hcp : 0 < (paintboxCollisionMass p).toReal :=
      ENNReal.toReal_pos hC
        (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p))
    have hLb := ENNReal.toReal_mono (measure_ne_top _ _) (xiPaintboxLaw_triple_lb p)
    rw [ENNReal.toReal_pow] at hLb
    simp only [xiPaintboxQ, ite_eq_right hC, ite_eq_right xiTripleTop_ne_bot, sub_zero]
    apply (le_div_iff₀ hcp).2
    calc
      _ ≤ ((p.1 1).toReal) ^ 2 * (p.1 1).toReal := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = ((p.1 1).toReal) ^ 3 := by ring
      _ ≤ _ := hLb

theorem xiFirstFamily_mass_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (ε : ℝ) (hε : 0 < ε) :
    Ξ.real {p | ε ≤ (p.1 1).toReal} ≤ xiTripleMergerRate Ξ / ε ^ 2 :=
  xiPaintboxQ_threshold_bound Ξ ⊥ ⊤ xiTripleTop_ne_bot.symm _
    (measurable_rankedMass_apply 1).ennreal_toReal 2 xiPaintboxQ_triple_lower_bound ε hε

end Rhone.Coalescent.ExchangeablePartition
