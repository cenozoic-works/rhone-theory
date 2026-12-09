/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Exponential

/-! # Memorylessness as an exact residual-clock measure identity -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Set

theorem map_expMeasure_restrict_Ioi_sub {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ((expMeasure r).restrict (Ioi a)).map (fun u => u - a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • expMeasure r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μ := expMeasure r
  let L := (μ.restrict (Ioi a)).map (fun u => u - a)
  let R := ENNReal.ofReal (Real.exp (-(r * a))) • μ
  have : IsFiniteMeasure L := Measure.isFiniteMeasure_map _ _
  change L = R
  apply Measure.ext_of_Iic
  intro x
  have hx (t : ℝ) : μ.real (Iic t) = if 0 ≤ t then 1 - Real.exp (-(r * t)) else 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr]
  have hSet : (fun u : ℝ => u - a) ⁻¹' (Iic x) ∩ Ioi a = Ioc a (x + a) := by
    ext u
    change (u - a ≤ x ∧ a < u) ↔ (a < u ∧ u ≤ x + a)
    constructor <;> intro h
    · exact ⟨h.2, by linarith [h.1]⟩
    · exact ⟨by linarith [h.2], h.1⟩
  have hshift : Measurable (fun u : ℝ => u - a) := measurable_id.sub_const a
  have hL : L (Iic x) = μ (Ioc a (x + a)) := by
    dsimp [L]
    rw [Measure.map_apply hshift measurableSet_Iic,
      Measure.restrict_apply (hshift measurableSet_Iic), hSet]
  have hR : R (Iic x) = ENNReal.ofReal (Real.exp (-(r * a))) * μ (Iic x) := rfl
  have hEq : (L (Iic x)).toReal = (R (Iic x)).toReal := by
    rw [hL, hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    change μ.real (Ioc a (x + a)) = Real.exp (-(r * a)) * μ.real (Iic x)
    by_cases hx' : 0 ≤ x
    · rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
        hx, hx, hx, ite_eq_left ha, ite_eq_left hx', ite_eq_left (by linarith : 0 ≤ x + a),
        show -(r * (x + a)) = -(r * a) + -(r * x) by ring, Real.exp_add]
      ring
    · have hempty : Ioc a (x + a) = ∅ := Ioc_eq_empty (by linarith)
      rw [hempty, measureReal_empty, hx, ite_eq_right hx', mul_zero]
  have hLfin : L (Iic x) ≠ ⊤ := measure_ne_top _ _
  have hRfin : R (Iic x) ≠ ⊤ := by
    rw [hR]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simpa only [ENNReal.ofReal_toReal hLfin, ENNReal.ofReal_toReal hRfin] using
    congrArg ENNReal.ofReal hEq

end Rhone.MarkovChain
