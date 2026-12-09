/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.StarSemigroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Memorylessness of the exponential star-coalescent clock -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Set

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starClock_Iic (s : ℝ) :
    expMeasure 1 (Iic s) = ENNReal.ofReal (if 0 ≤ s then 1 - Real.exp (-s) else 0) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starClock_shift_restrict (s : ℝ) (hs : 0 ≤ s) :
    ((expMeasure 1).restrict (Ioi s)).map (fun clock => clock - s) =
      ENNReal.ofReal (Real.exp (-s)) • expMeasure 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hm : Measurable (fun clock : ℝ => clock - s) := measurable_id.sub_const s
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply, smul_eq_mul]
  have heq : (fun clock : ℝ => clock - s) ⁻¹' Iic t ∩ Ioi s = Ioc s (t + s) := by
    ext clock
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [heq, starClock_Iic]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ← Iic_sdiff_Iic, measure_sdiff
      (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic.nullMeasurableSet (by finiteness),
      starClock_Iic, starClock_Iic, ite_eq_left (by linarith : 0 ≤ t + s), ite_eq_left hs]
    rw [← ENNReal.ofReal_sub _
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))),
      ← ENNReal.ofReal_mul (Real.exp_pos (-s)).le]
    congr 1
    rw [neg_add, Real.exp_add]
    ring
  · rw [Ioc_eq_empty (by linarith), measure_empty, ite_eq_right ht, ENNReal.ofReal_zero,
      mul_zero]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starClock_memoryless_event (s : ℝ) (hs : 0 ≤ s) (A : Set ℝ)
    (hA : MeasurableSet A) :
    expMeasure 1 (Ioi s ∩ (fun clock => clock - s) ⁻¹' A) =
      ENNReal.ofReal (Real.exp (-s)) * expMeasure 1 A := by
  have h := congrArg (fun μ : Measure ℝ => μ A) (starClock_shift_restrict s hs)
  have hm : Measurable (fun clock : ℝ => clock - s) := measurable_id.sub_const s
  rw [Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA), Measure.smul_apply,
    smul_eq_mul] at h
  simpa only [inter_comm] using h

end Rhone.Coalescent
