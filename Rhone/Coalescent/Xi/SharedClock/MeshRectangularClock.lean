/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshChronology

/-! # Transposing independent clock increments into a word of cell vectors -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem infinitePi_map_transpose {I J X : Type*} [MeasurableSpace X]
    (m : I → J → Measure X) [∀ i j, IsProbabilityMeasure (m i j)] :
    (Measure.infinitePi (fun i => Measure.infinitePi (fun j => m i j))).map
      (fun (z : I → J → X) j i => z i j) =
      Measure.infinitePi (fun j => Measure.infinitePi (fun i => m i j)) := by
  let a := MeasurableEquiv.curry I J X
  let b := MeasurableEquiv.curry J I X
  let e := MeasurableEquiv.piCongrLeft (fun _ : J × I => X) (Equiv.prodComm I J)
  let μ := Measure.infinitePi (fun p : I × J => m p.1 p.2)
  let ν := Measure.infinitePi (fun p : J × I => m p.2 p.1)
  have ha : μ.map a = Measure.infinitePi (fun i => Measure.infinitePi (fun j => m i j)) :=
    Measure.infinitePi_map_curry m
  have hb : ν.map b = Measure.infinitePi (fun j => Measure.infinitePi (fun i => m i j)) :=
    Measure.infinitePi_map_curry (fun j i => m i j)
  have he : μ.map e = ν :=
    Measure.infinitePi_map_piCongrLeft (fun p : J × I => m p.2 p.1) (Equiv.prodComm I J)
  let f (z : I → J → X) (j : J) (i : I) := z i j
  have hf : Measurable f := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  change Measure.map f _ = _
  rw [← ha, ← hb, ← he, Measure.map_map b.measurable e.measurable,
    Measure.map_map hf a.measurable]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedClockMeshArray_map_colours (Ξ : Measure RankedMass) (κ : ℝ≥0)
    (hκ : 0 < κ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) :
    (xiSharedGraphicalClockInputLaw Ξ κ).map (fun u => (xiSharedClockMeshArray u n t, u.2)) =
      (Measure.pi (fun j => Measure.pi (fun i : xiSharedClockPrefix n => poissonMeasure
        (xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht j)))).prod
          (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹) := by
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let ρ := xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ (xiPaintboxEventRate Ξ)⁻¹
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure ρ := by dsimp [ρ, xiGenerationColourStream]; infer_instance
  let I := xiSharedClockPrefix n
  let m (i : I) (j : Fin k) :=
    poissonMeasure (xiSharedClockRate Ξ κ i * xiPoissonObservationIntervals t ht j)
  let f (u : XiSharedClockInput) := (fun (i : I) j => xiSharedClockMeshArray u n t j i, u.2)
  let Tr (z : I → Fin k → ℕ) (j : Fin k) (i : I) := z i j
  have hTr : Measurable Tr := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hf : Measurable f := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.of_eval
    intro i
    refine (measurable_of_countable (poissonCountDelta (k := k))).comp ?_
    apply Measurable.of_eval
    intro j
    exact ((measurable_pi_apply (t j)).comp measurable_poissonClockRightContinuous).comp
      ((measurable_pi_apply (i : XiSharedClockIndex)).comp measurable_fst)
  have h := xiSharedGraphicalClockInputLaw_map_increments_colours Ξ κ hκ h₀ hfin t ht I
  change P.map f = (Measure.infinitePi (fun i => Measure.infinitePi (m i))).prod ρ at h
  change P.map ((Prod.map Tr id) ∘ f) = _
  rw [← Measure.map_map (hTr.prodMap measurable_id) hf, h,
    ← Measure.map_prod_map _ _ hTr measurable_id, Measure.map_id,
    show (Measure.infinitePi (fun i => Measure.infinitePi (m i))).map Tr = _
      from infinitePi_map_transpose m]
  simp_rw [Measure.infinitePi_eq_pi]
  rfl

end Rhone.Coalescent.ExchangeablePartition
