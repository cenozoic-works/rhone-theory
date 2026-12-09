/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxCoagulation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite Xi partition generators from paintbox coagulation -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set Function Rhone.MarkovChain
open scoped NNReal ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

open Classical in
/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)–(18), pp. 10–11.
-/
noncomputable def xiPaintboxQ (p : RankedMass) :
    Matrix (Finpartition (Finset.univ : Finset α)) (Finpartition (Finset.univ : Finset α)) ℝ :=
  fun π σ => if paintboxCollisionMass p = 0 then (Rhone.Coalescent.partitionChain α).Q π σ else
    ((xiPaintboxLaw p π {σ}).toReal - if σ = π then 1 else 0) /
      (paintboxCollisionMass p).toReal

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)–(18), pp. 10–11.
-/
theorem measurable_xiPaintboxQ (π σ : Finpartition (Finset.univ : Finset α)) :
    Measurable (fun p => xiPaintboxQ p π σ) := by
  classical
  change Measurable (fun p => if paintboxCollisionMass p = 0 then
    (Rhone.Coalescent.partitionChain α).Q π σ else
    ((xiPaintboxLaw p π {σ}).toReal - if σ = π then 1 else 0) /
      (paintboxCollisionMass p).toReal)
  exact Measurable.ite (measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const)
    measurable_const
    ((((Measure.measurable_coe (measurableSet_singleton σ)).comp
      (measurable_xiPaintboxLaw π)).ennreal_toReal.sub measurable_const).div
        measurable_paintboxCollisionMass.ennreal_toReal)

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)–(18), pp. 10–11.
-/
theorem xiPaintboxQ_off_diag_nonneg (p : RankedMass)
    (π σ : Finpartition (Finset.univ : Finset α)) (hπσ : π ≠ σ) : 0 ≤ xiPaintboxQ p π σ := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · simpa only [xiPaintboxQ, ite_eq_left hp] using
      (Rhone.Coalescent.partitionChain α).off_diag_nonneg π σ hπσ
  · simp only [xiPaintboxQ, ite_eq_right hp, ite_eq_right (Ne.symm hπσ), sub_zero]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)–(18), pp. 10–11.
-/
theorem xiPaintboxQ_row_sum (p : RankedMass) (π : Finpartition (Finset.univ : Finset α)) :
    (∑ σ, xiPaintboxQ p π σ) = 0 := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · simpa only [xiPaintboxQ, ite_eq_left hp] using
      (Rhone.Coalescent.partitionChain α).row_sum π
  · simp only [xiPaintboxQ, ite_eq_right hp]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, xiPaintboxLaw_sum_toReal]
    simp

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)–(18), pp. 10–11.
-/
noncomputable def xiPaintboxChain (p : RankedMass) :
    RateChain (Finpartition (Finset.univ : Finset α)) where
  Q := xiPaintboxQ p
  off_diag_nonneg := xiPaintboxQ_off_diag_nonneg p
  row_sum := xiPaintboxQ_row_sum p

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiRateChain_entry_bound {S : Type*} [Fintype S]
    (R : RateChain S) (x y : S) : |R.Q x y| ≤ R.rate x := by
  classical
  by_cases hxy : x = y
  · subst y
    have hdiag : R.Q x x ≤ 0 := by
      have h := R.rate_nonneg x
      change 0 ≤ -R.Q x x at h
      linarith
    rw [abs_of_nonpos hdiag]
    rfl
  · rw [abs_of_nonneg (R.off_diag_nonneg x y hxy), R.rate_eq_sum]
    exact Finset.single_le_sum
      (fun z hz => R.off_diag_nonneg x z (Finset.ne_of_mem_erase hz).symm)
      (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxChain_rate_bound (p : RankedMass) (π : Finpartition (Finset.univ : Finset α)) :
    (xiPaintboxChain p).rate π ≤ (Nat.choose π.parts.card 2 : ℝ) := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · change -xiPaintboxQ p π π ≤ _
    rw [xiPaintboxQ, ite_eq_left hp]
    change (Rhone.Coalescent.partitionChain α).rate π ≤ _
    exact le_of_eq ((Rhone.Coalescent.partitionChain_rate π).trans
      (Rhone.Coalescent.coalRate_cast_eq_choose π.parts.card))
  · have hb := ENNReal.toReal_mono (by simp)
      (xiPaintboxLaw_normalized_exit_bound p π hp)
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at hb
    have heq : (xiPaintboxLaw p π {σ | σ ≠ π}).toReal =
        1 - (xiPaintboxLaw p π {π}).toReal :=
      probReal_compl_eq_one_sub (measurableSet_singleton π)
    have hrate : (xiPaintboxChain p).rate π =
        (xiPaintboxLaw p π {σ | σ ≠ π}).toReal / (paintboxCollisionMass p).toReal := by
      change -xiPaintboxQ p π π = _
      rw [xiPaintboxQ, ite_eq_right hp, ite_eq_left rfl, heq]
      ring
    rw [hrate]
    exact hb

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxQ_abs_bound (p : RankedMass) (π σ : Finpartition (Finset.univ : Finset α)) :
    |xiPaintboxQ p π σ| ≤ (Nat.choose π.parts.card 2 : ℝ) :=
  (xiRateChain_entry_bound (xiPaintboxChain p) π σ).trans (xiPaintboxChain_rate_bound p π)

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem integrable_xiPaintboxQ (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (Finset.univ : Finset α)) :
    Integrable (fun p => xiPaintboxQ p π σ) Ξ := by
  apply Integrable.of_bound (measurable_xiPaintboxQ π σ).aestronglyMeasurable
    (Nat.choose π.parts.card 2 : ℝ)
  exact ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using xiPaintboxQ_abs_bound p π σ)

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)–(18), pp. 10–11.
-/
noncomputable def xiPartitionChain (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    RateChain (Finpartition (Finset.univ : Finset α)) where
  Q π σ := ∫ p, xiPaintboxQ p π σ ∂Ξ
  off_diag_nonneg π σ h := integral_nonneg (fun p => xiPaintboxQ_off_diag_nonneg p π σ h)
  row_sum π := by
    rw [← integral_finsetSum _ (fun σ _ => integrable_xiPaintboxQ Ξ π σ)]
    simp_rw [xiPaintboxQ_row_sum]
    simp

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14), p. 10. -/
theorem xiPartitionChain_dirac_zero_Q (p : RankedMass) (hp : paintboxCollisionMass p = 0) :
    (xiPartitionChain (α := α) (Measure.dirac p)).Q = (Rhone.Coalescent.partitionChain α).Q := by
  classical
  funext π σ
  change (∫ s, xiPaintboxQ s π σ ∂Measure.dirac p) = _
  rw [integral_dirac' _ _ (measurable_xiPaintboxQ π σ).stronglyMeasurable]
  exact ite_eq_left hp

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPaintboxQ_zero_of_not_le (p : RankedMass)
    (π σ : Finpartition (Finset.univ : Finset α)) (h : ¬ π ≤ σ) : xiPaintboxQ p π σ = 0 := by
  classical
  have hne : π ≠ σ := by intro heq; exact h (heq ▸ le_rfl)
  by_cases hp : paintboxCollisionMass p = 0
  · rw [xiPaintboxQ, ite_eq_left hp]
    by_contra hQ
    exact h ((Rhone.Coalescent.kingmanAncestral α).coarsens π σ hne hQ)
  · simp only [xiPaintboxQ, ite_eq_right hp,
      xiPaintboxLaw_singleton_zero_of_not_le p π σ h, ENNReal.toReal_zero,
      ite_eq_right (Ne.symm hne), sub_self, zero_div]

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPartitionChain_Q_zero_of_not_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (Finset.univ : Finset α)) (h : ¬ π ≤ σ) :
    (xiPartitionChain Ξ).Q π σ = 0 := by
  change (∫ p, xiPaintboxQ p π σ ∂Ξ) = 0
  simp_rw [xiPaintboxQ_zero_of_not_le _ π σ h]
  simp

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPartitionChain_rate_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (Finset.univ : Finset α)) :
    (xiPartitionChain Ξ).rate π ≤ (Nat.choose π.parts.card 2 : ℝ) * (Ξ Set.univ).toReal := by
  have heq : (xiPartitionChain Ξ).rate π = ∫ p, (xiPaintboxChain p).rate π ∂Ξ := by
    change -(∫ p, xiPaintboxQ p π π ∂Ξ) = ∫ p, -xiPaintboxQ p π π ∂Ξ
    rw [integral_neg]
  rw [heq]
  calc
    (∫ p, (xiPaintboxChain p).rate π ∂Ξ) ≤ ∫ _p, (Nat.choose π.parts.card 2 : ℝ) ∂Ξ :=
      integral_mono (integrable_xiPaintboxQ Ξ π π).neg (integrable_const _)
        (fun p => xiPaintboxChain_rate_bound p π)
    _ = (Nat.choose π.parts.card 2 : ℝ) * (Ξ Set.univ).toReal := by
      simp only [integral_const, smul_eq_mul, Measure.real, mul_comm]

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14), p. 10. -/
theorem xiPartitionChain_smul_dirac_zero_Q (a : ℝ≥0) (p : RankedMass)
    (hp : paintboxCollisionMass p = 0) :
    (xiPartitionChain (α := α) (a • Measure.dirac p)).Q =
      (a : ℝ) • (Rhone.Coalescent.partitionChain α).Q := by
  classical
  funext π σ
  change (∫ s, xiPaintboxQ s π σ ∂(a • Measure.dirac p)) =
    (a : ℝ) * (Rhone.Coalescent.partitionChain α).Q π σ
  rw [integral_smul_nnreal_measure,
    integral_dirac' _ _ (measurable_xiPaintboxQ π σ).stronglyMeasurable]
  change (a : ℝ) * xiPaintboxQ p π σ =
    (a : ℝ) * (Rhone.Coalescent.partitionChain α).Q π σ
  rw [xiPaintboxQ, ite_eq_left hp]

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14), p. 10. -/
theorem xiPartitionChain_add_zero_atom_Q (Ξ₀ : Measure RankedMass) [IsFiniteMeasure Ξ₀]
    (a : ℝ≥0) (p : RankedMass) (hp : paintboxCollisionMass p = 0) :
    (xiPartitionChain (α := α) (Ξ₀ + a • Measure.dirac p)).Q =
      (xiPartitionChain (α := α) Ξ₀).Q +
        (a : ℝ) • (Rhone.Coalescent.partitionChain α).Q := by
  classical
  funext π σ
  change (∫ s, xiPaintboxQ s π σ ∂(Ξ₀ + a • Measure.dirac p)) =
    (∫ s, xiPaintboxQ s π σ ∂Ξ₀) + (a : ℝ) * (Rhone.Coalescent.partitionChain α).Q π σ
  rw [integral_add_measure (integrable_xiPaintboxQ Ξ₀ π σ)
    (integrable_xiPaintboxQ (a • Measure.dirac p) π σ)]
  exact congrArg (fun x => (∫ s, xiPaintboxQ s π σ ∂Ξ₀) + x)
    (congrArg (fun Q => Q π σ) (xiPartitionChain_smul_dirac_zero_Q (α := α) a p hp))

/-- Source: schweinsberg2000, Thm 2, eq. (11). -/
theorem xiPartitionChain_zero_Q :
    (xiPartitionChain (α := α) (0 : Measure RankedMass)).Q = 0 := by
  funext π σ
  exact integral_zero_measure _

end Rhone.Coalescent.ExchangeablePartition
