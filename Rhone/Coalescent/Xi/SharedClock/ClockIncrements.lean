/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.GraphicalClocks

/-! # Joint Poisson increment arrays for the shared graphical construction -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonCountDelta {k : ℕ} (c : Fin k → ℕ) (i : Fin k) : ℕ :=
  c i - (Fin.cons 0 c : Fin (k + 1) → ℕ) i.castSucc

private theorem poissonCountDelta_clockCountThrough {k : ℕ} (c : Fin k → ℕ) :
    poissonCountDelta (clockCountThrough c) = c := by
  funext i
  have he : (Fin.cons 0 (clockCountThrough c) : Fin (k + 1) → ℕ) i.castSucc =
      ∑ j ∈ range i.val, if h : j < k then c ⟨j, h⟩ else 0 := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [← Fin.succ_castSucc, Fin.cons_succ]
        rfl
  rw [poissonCountDelta, he, clockCountThrough, sum_range_succ, dite_eq_left i.isLt,
    Nat.add_sub_cancel_left]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonCommonClockLaw_map_increments (r : ℝ≥0) (hr : 0 < r) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : Monotone t) :
    (poissonCommonClockLaw r).map
      (fun z => poissonCountDelta (fun i => poissonClockRightContinuous z (t i))) =
      Measure.infinitePi (fun i => poissonMeasure (r * xiPoissonObservationIntervals t ht i)) := by
  let e (z : ℝ≥0 → ℕ) (i : Fin k) := z (t i)
  have he : Measurable e := Measurable.of_eval fun i => measurable_pi_apply (t i)
  have hd : Measurable (poissonCountDelta (k := k)) := measurable_of_countable _
  change (poissonCommonClockLaw r).map (poissonCountDelta ∘ e ∘ poissonClockRightContinuous) = _
  rw [← Measure.map_map hd (he.comp measurable_poissonClockRightContinuous),
    ← Measure.map_map he measurable_poissonClockRightContinuous,
    poissonCommonClockLaw_map_rightContinuous r hr, poissonCommonClockLaw_fdd r hr t ht,
    poissonCountFDD, Measure.map_map hd (measurable_of_countable _)]
  rw [show poissonCountDelta ∘ clockCountThrough = (id : (Fin k → ℕ) → Fin k → ℕ) from
    funext poissonCountDelta_clockCountThrough, Measure.map_id]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_map_increments (Ξ : Measure RankedMass)
    (κ : ℝ≥0) (hκ : 0 < κ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (I : Finset XiSharedClockIndex) :
    (xiSharedGraphicalClockInputLaw Ξ κ).map
      (fun u (i : I) => poissonCountDelta (fun j => poissonClockRightContinuous (u.1 i) (t j))) =
      Measure.infinitePi (fun i : I => Measure.infinitePi (fun j =>
        poissonMeasure (xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht j))) := by
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let e (z : ℝ≥0 → ℕ) : Fin k → ℕ :=
    poissonCountDelta (fun j => poissonClockRightContinuous z (t j))
  have he : Measurable e := (measurable_of_countable (poissonCountDelta (k := k))).comp
    (Measurable.of_eval fun j => (measurable_pi_apply (t j)).comp
      measurable_poissonClockRightContinuous)
  let X (i : I) (u : XiSharedClockInput) := u.1 i
  have hX (i : I) : Measurable (X i) := (measurable_pi_apply (i : XiSharedClockIndex)).comp
    measurable_fst
  have h := xiSharedGraphicalClockInputLaw_clockCoordinates Ξ κ h₀ hfin
  have hi : iIndepFun X P := h.1.precomp Subtype.val_injective
  have hej : iIndepFun (fun i => e ∘ X i) P := hi.comp (fun _ => e) (fun _ => he)
  change P.map (fun u i => (e ∘ X i) u) = _
  rw [hej.map_fun_eq_infinitePi_map (fun i => he.comp (hX i))]
  congr 1
  funext i
  have hp : 0 < xiSharedClockRate Ξ κ i := by
    cases i.val
    · exact xiPaintboxEventRate_pos Ξ h₀ hfin
    · exact hκ
  rw [← Measure.map_map he (hX i), h.2 (i : XiSharedClockIndex)]
  exact poissonCommonClockLaw_map_increments _ hp t ht

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_map_increments_colours (Ξ : Measure RankedMass)
    (κ : ℝ≥0) (hκ : 0 < κ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (I : Finset XiSharedClockIndex) :
    (xiSharedGraphicalClockInputLaw Ξ κ).map
      (fun u => (fun (i : I) => poissonCountDelta
        (fun j => poissonClockRightContinuous (u.1 i) (t j)), u.2)) =
      (Measure.infinitePi (fun i : I => Measure.infinitePi (fun j =>
        poissonMeasure (xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht j)))).prod
        (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹) := by
  let ν : Measure (XiSharedClockIndex → ℝ≥0 → ℕ) :=
    Measure.infinitePi (fun i => poissonCommonClockLaw (xiSharedClockRate Ξ κ i))
  let ζ := xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ (xiPaintboxEventRate Ξ)⁻¹
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure ζ := by dsimp [ζ, xiGenerationColourStream]; infer_instance
  let e (z : XiSharedClockIndex → ℝ≥0 → ℕ) (i : I) :=
    poissonCountDelta (fun j => poissonClockRightContinuous (z i) (t j))
  have he : Measurable e := by
    apply Measurable.of_eval
    intro i
    refine (measurable_of_countable (poissonCountDelta (k := k))).comp
      (Measurable.of_eval fun j => ?_)
    exact ((measurable_pi_apply (t j)).comp measurable_poissonClockRightContinuous).comp
      (measurable_pi_apply (i : XiSharedClockIndex))
  have hm : (ν.prod ζ).map Prod.fst = ν := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h := xiSharedGraphicalClockInputLaw_map_increments Ξ κ hκ h₀ hfin t ht I
  change (ν.prod ζ).map (e ∘ Prod.fst) = _ at h
  rw [← Measure.map_map he measurable_fst, hm] at h
  change (ν.prod ζ).map (Prod.map e id) = _
  rw [← Measure.map_prod_map ν ζ he measurable_id, h, Measure.map_id]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalClockInputLaw_map_increment_column (Ξ : Measure RankedMass)
    (κ : ℝ≥0) (hκ : 0 < κ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (I : Finset XiSharedClockIndex) (j : Fin k) :
    (xiSharedGraphicalClockInputLaw Ξ κ).map
      (fun u (i : I) => poissonCountDelta (fun a => poissonClockRightContinuous (u.1 i) (t a)) j) =
      Measure.pi (fun i : I => poissonMeasure
        (xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht j)) := by
  let e (c : I → Fin k → ℕ) (i : I) := c i j
  let f (u : XiSharedClockInput) (i : I) :=
    poissonCountDelta (fun a => poissonClockRightContinuous (u.1 i) (t a))
  have he : Measurable e := Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_of_countable (poissonCountDelta (k := k))).comp
      (Measurable.of_eval fun a =>
        (measurable_pi_apply (t a)).comp (measurable_poissonClockRightContinuous.comp
          ((measurable_pi_apply (i : XiSharedClockIndex)).comp measurable_fst)))
  change (xiSharedGraphicalClockInputLaw Ξ κ).map (e ∘ f) = _
  rw [← Measure.map_map he hf,
    xiSharedGraphicalClockInputLaw_map_increments Ξ κ hκ h₀ hfin t ht I]
  change (Measure.infinitePi (fun i : I => Measure.infinitePi (fun a =>
    poissonMeasure (xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht a)))).map
      (fun c i => c i j) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_pi_apply j)]
  simp_rw [Measure.infinitePi_map_eval, Measure.infinitePi_eq_pi]

end Rhone.Coalescent.ExchangeablePartition
