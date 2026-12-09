/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.ClockTraffic
public import Rhone.Probability.PoissonGeneratingFunction

/-! # Clock laws including a zero rate -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.Probability
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonClockLawWithZero (r : ℝ≥0) : Measure (ℝ≥0 → ℕ) :=
  if r = 0 then Measure.dirac (fun _ => 0) else poissonCommonClockLaw r

instance (r : ℝ≥0) : IsProbabilityMeasure (poissonClockLawWithZero r) := by
  unfold poissonClockLawWithZero
  split <;> infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonClockRightContinuous_zero (T : ℝ≥0) :
    poissonClockRightContinuous (fun _ => 0) T = 0 := by
  unfold poissonClockRightContinuous
  split
  · apply Nat.eq_zero_of_le_zero
    obtain ⟨q, hq⟩ := exists_rat_gt (T : ℝ)
    apply Nat.sInf_le
    refine ⟨q, ?_, rfl⟩
    change (T : ℝ) < (Real.toNNReal (q : ℝ) : ℝ)
    rwa [Real.coe_toNNReal _ (T.coe_nonneg.trans hq.le)]
  · rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonClockLawWithZero_map_increments (r : ℝ≥0) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : Monotone t) :
    (poissonClockLawWithZero r).map
      (fun z => poissonCountDelta (fun i => poissonClockRightContinuous z (t i))) =
      Measure.infinitePi (fun i => poissonMeasure (r * xiPoissonObservationIntervals t ht i)) := by
  by_cases hr : r = 0
  · subst r
    have hm : Measurable (fun (z : ℝ≥0 → ℕ) => poissonCountDelta
        (fun i => poissonClockRightContinuous z (t i))) :=
      (measurable_of_countable (poissonCountDelta (k := k))).comp
        (Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp
          measurable_poissonClockRightContinuous)
    rw [poissonClockLawWithZero, ite_eq_left rfl, Measure.map_dirac' hm]
    simp only [poissonClockRightContinuous_zero, zero_mul, poissonMeasure_zero_eq_dirac]
    have he : poissonCountDelta (fun _ : Fin k => 0) = fun _ => 0 := by
      funext i
      exact Nat.zero_sub _
    rw [he, Measure.infinitePi_dirac]
  · rw [poissonClockLawWithZero, ite_eq_right hr]
    exact poissonCommonClockLaw_map_increments r (bot_lt_iff_ne_bot.mpr hr) t ht

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonClockLawWithZero_map_count_at (r T : ℝ≥0) :
    (poissonClockLawWithZero r).map (fun z => poissonClockRightContinuous z T) =
      poissonMeasure (r * T) := by
  by_cases hr : r = 0
  · subst r
    rw [poissonClockLawWithZero, ite_eq_left rfl, zero_mul, poissonMeasure_zero_eq_dirac]
    have h : Measurable (fun z => poissonClockRightContinuous z T) :=
      (measurable_pi_apply T).comp measurable_poissonClockRightContinuous
    rw [Measure.map_dirac' h, poissonClockRightContinuous_zero]
  · rw [poissonClockLawWithZero, ite_eq_right hr]
    exact poissonCommonClockLaw_map_count_at r (bot_lt_iff_ne_bot.mpr hr) T

end Rhone.Coalescent.ExchangeablePartition
