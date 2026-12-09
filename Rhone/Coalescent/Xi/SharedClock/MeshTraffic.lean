/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshGoodWord

/-! # Multi-event cell bounds for the two mesh constructions -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_multiEventMesh_bound (Ξ : Measure RankedMass)
    (κ : ℝ≥0) (hκ : 0 < κ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (I : Finset XiSharedClockIndex) :
    (xiSharedGraphicalClockInputLaw Ξ κ).real
      {u | ∃ j : Fin k, 2 ≤ ∑ i : I, poissonCountDelta
        (fun a => poissonClockRightContinuous (u.1 i) (t a)) j} ≤
      (∑ i : I, (xiSharedClockRate Ξ κ i : ℝ)) ^ 2 *
        (∑ j : Fin k, (xiPoissonObservationIntervals t ht j : ℝ) ^ 2) / 2 := by
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let _ : IsProbabilityMeasure P := xiSharedGraphicalClockInputLaw_probability Ξ κ h₀ hfin
  let c (j : Fin k) (u : XiSharedClockInput) (i : I) :=
    poissonCountDelta (fun a => poissonClockRightContinuous (u.1 i) (t a)) j
  have hc (j : Fin k) : Measurable (c j) := by
    apply Measurable.of_eval
    intro i
    let f (u : XiSharedClockInput) (a : Fin k) :=
      poissonClockRightContinuous (u.1 i) (t a)
    have hf : Measurable f := Measurable.of_eval fun a =>
      ((measurable_pi_apply (t a)).comp measurable_poissonClockRightContinuous).comp
        ((measurable_pi_apply (i : XiSharedClockIndex)).comp measurable_fst)
    exact (measurable_of_countable (fun z : Fin k → ℕ => poissonCountDelta z j)).comp hf
  let A : Set (I → ℕ) := {z | 2 ≤ ∑ i, z i}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  let L (j : Fin k) := c j ⁻¹' A
  have hL : {u | ∃ j : Fin k, 2 ≤ ∑ i : I, c j u i} = ⋃ j, L j := by
    ext u
    simp [L, A]
  change P.real {u | ∃ j : Fin k, 2 ≤ ∑ i : I, c j u i} ≤ _
  rw [hL]
  refine (measureReal_iUnion_fintype_le L).trans ?_
  calc
    _ ≤ ∑ j : Fin k, ((∑ i : I, (xiSharedClockRate Ξ κ i : ℝ)) ^ 2 *
        (xiPoissonObservationIntervals t ht j : ℝ) ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro j _
      change P.real (c j ⁻¹' A) ≤ _
      rw [← map_measureReal_apply (hc j) hA]
      have hm := xiSharedGraphicalClockInputLaw_map_increment_column Ξ κ hκ h₀ hfin t ht I j
      change P.map (c j) = _ at hm
      rw [hm]
      have hb := pi_poisson_measureReal_two_events_le (fun i : I =>
        xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht j)
      simp only [NNReal.coe_mul, ← sum_mul, mul_pow] at hb
      exact hb
    _ = _ := by rw [← sum_div, ← mul_sum]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonCommonClockLaw_multiEventMesh_bound (r : ℝ≥0) (hr : 0 < r) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : Monotone t) :
    (poissonCommonClockLaw r).real
      {z | ∃ j : Fin k, 2 ≤ poissonCountDelta
        (fun a => poissonClockRightContinuous z (t a)) j} ≤
      (r : ℝ) ^ 2 * (∑ j : Fin k, (xiPoissonObservationIntervals t ht j : ℝ) ^ 2) / 2 := by
  let c (z : ℝ≥0 → ℕ) := poissonCountDelta (fun a => poissonClockRightContinuous z (t a))
  have hc : Measurable c := (measurable_of_countable (poissonCountDelta (k := k))).comp
    (Measurable.of_eval fun a => (measurable_pi_apply (t a)).comp
      measurable_poissonClockRightContinuous)
  let A : Set (Fin k → ℕ) := {d | ∃ j, 2 ≤ d j}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change (poissonCommonClockLaw r).real (c ⁻¹' A) ≤ _
  rw [← map_measureReal_apply hc hA, poissonCommonClockLaw_map_increments r hr t ht]
  let L (j : Fin k) := (fun z : Fin k → ℕ => z j) ⁻¹' {d | 2 ≤ d}
  have he : A = ⋃ j, L j := by ext z; simp [A, L]
  rw [he]
  refine (measureReal_iUnion_fintype_le L).trans ?_
  calc
    _ ≤ ∑ j : Fin k, ((r : ℝ) ^ 2 * (xiPoissonObservationIntervals t ht j : ℝ) ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro j _
      unfold L
      rw [← map_measureReal_apply (measurable_pi_apply j) MeasurableSet.of_discrete,
        Measure.infinitePi_map_eval]
      simpa only [NNReal.coe_mul, mul_pow] using
        poisson_measureReal_ge_two_le (r * xiPoissonObservationIntervals t ht j)
    _ = _ := by rw [← sum_div, ← mul_sum]

end Rhone.Coalescent.ExchangeablePartition
