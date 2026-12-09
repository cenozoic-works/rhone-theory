/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.ProbabilityTotalVariation
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Total variation under a common finite initial mixture -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Finset
open scoped ENNReal

variable {I S : Type*} [Fintype I] [MeasurableSpace S]

theorem eventTV_finiteMixture_le (w : PMF I) (P Q : I → Measure S)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, eventTV (P i) (Q i) ≤ ENNReal.ofReal ε) :
    eventTV (∑ i, w i • P i) (∑ i, w i • Q i) ≤ ENNReal.ofReal ε := by
  classical
  have hsum : (∑ i, (w i).toReal) = 1 := by
    have h1 : (∑ i, w i) = 1 := by simpa only [tsum_fintype] using w.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ => w.apply_ne_top i), h1]
    exact ENNReal.toReal_one
  apply (eventTV_le_iff _ _ _).2
  intro s hs
  have hreal (M : I → Measure S) [∀ i, IsProbabilityMeasure (M i)] :
      (∑ i, w i • M i).real s = ∑ i, (w i).toReal * (M i).real s := by
    rw [Measure.real_def, Measure.finsetSum_apply _ _ s,
      ENNReal.toReal_sum (fun i _ => by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (w.apply_ne_top i) (measure_ne_top _ _))]
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.real_def]
  rw [hreal P, hreal Q, ← sum_sub_distrib]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i, |(w i).toReal * (P i).real s - (w i).toReal * (Q i).real s| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (w i).toReal * ε := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact (ENNReal.ofReal_le_ofReal_iff hε).1 ((eventTV_le_iff _ _ _).1 (h i) s hs)
    _ = ε := by rw [← sum_mul, hsum, one_mul]

end Rhone.Probability
