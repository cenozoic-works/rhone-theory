/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Probability.Distributions.Exponential

/-! # Exponential survival probabilities -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem expMeasure_Ioi {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    expMeasure r (Ioi h) = ENNReal.ofReal (Real.exp (-(r * h))) := by
  have hp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hIic : expMeasure r (Iic h) = ENNReal.ofReal (1 - Real.exp (-(r * h))) := by
    rw [← ofReal_cdf (expMeasure r) h, cdf_expMeasure_eq hr, ite_eq_left hh]
  have hle : Real.exp (-(r * h)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hIic,
    ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 hle)

theorem expMeasure_Ioi_of_neg {r h : ℝ} (hr : 0 < r) (hh : h < 0) :
    expMeasure r (Ioi h) = 1 := by
  have hp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hIic : expMeasure r (Iic h) = 0 := by
    rw [← ofReal_cdf (expMeasure r) h, cdf_expMeasure_eq hr, ite_eq_right (not_le.2 hh),
      ENNReal.ofReal_zero]
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hIic,
    tsub_zero]

end Rhone.Probability
