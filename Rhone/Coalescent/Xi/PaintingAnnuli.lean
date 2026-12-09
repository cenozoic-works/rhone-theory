/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintingTruncation
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Disjoint finite-intensity paintbox annuli and stabilization -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Set
open scoped ENNReal

private theorem xiPaintingThreshold_antitone : Antitone xiPaintingThreshold := by
  intro m n h
  exact ENNReal.inv_le_inv.mpr (add_le_add_left (Nat.cast_le.mpr h) _)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiRetainedPaintingSet (m : ℕ) : Set RankedMass :=
  {p | xiPaintingThreshold m ≤ paintboxCollisionMass p}

private theorem measurable_xiRetainedPaintingSet (m : ℕ) :
    MeasurableSet (xiRetainedPaintingSet m) :=
  measurableSet_le measurable_const measurable_paintboxCollisionMass

private theorem xiRetainedPaintingSet_mono : Monotone xiRetainedPaintingSet :=
  fun _ _ h _ hp => (xiPaintingThreshold_antitone h).trans hp

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiPaintingAnnulus : ℕ → Set RankedMass
  | 0 => xiRetainedPaintingSet 0
  | m + 1 => xiRetainedPaintingSet (m + 1) \ xiRetainedPaintingSet m

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurableSet_xiPaintingAnnulus (m : ℕ) : MeasurableSet (xiPaintingAnnulus m) := by
  cases m with
  | zero => exact measurable_xiRetainedPaintingSet 0
  | succ m =>
    exact (measurable_xiRetainedPaintingSet (m + 1)).diff (measurable_xiRetainedPaintingSet m)

private theorem xiPaintingAnnulus_subset (m : ℕ) :
    xiPaintingAnnulus m ⊆ xiRetainedPaintingSet m := by
  cases m with
  | zero => exact Subset.rfl
  | succ _ => exact sdiff_subset

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem pairwiseDisjoint_xiPaintingAnnulus :
    Pairwise fun i j => Disjoint (xiPaintingAnnulus i) (xiPaintingAnnulus j) := by
  intro i j hne
  wlog hij : i < j generalizing i j
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)).symm
  cases j with
  | zero => omega
  | succ j =>
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hj.2 (xiRetainedPaintingSet_mono (Nat.le_of_lt_succ hij) (xiPaintingAnnulus_subset i hi))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem iUnion_xiPaintingAnnulus :
    (⋃ m, xiPaintingAnnulus m) = {p | 0 < paintboxCollisionMass p} := by
  ext p
  constructor
  · intro h
    obtain ⟨m, hm⟩ := mem_iUnion.mp h
    exact (xiPaintingThreshold_pos m).trans_le (xiPaintingAnnulus_subset m hm)
  · intro h
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr (ne_of_gt h))
    have hc : p ∈ xiRetainedPaintingSet m := by
      change ((m : ℝ≥0∞) + 1)⁻¹ ≤ paintboxCollisionMass p
      rw [← inv_inv (paintboxCollisionMass p), ENNReal.inv_le_inv]
      exact hm.le.trans (self_le_add_right _ _)
    have he : ∃ m, p ∈ xiRetainedPaintingSet m := ⟨m, hc⟩
    classical
    have hj : p ∈ xiRetainedPaintingSet (Nat.find he) := Nat.find_spec he
    apply mem_iUnion.mpr
    refine ⟨Nat.find he, ?_⟩
    cases hfind : Nat.find he with
    | zero =>
      rw [hfind] at hj
      exact hj
    | succ j =>
      rw [hfind] at hj
      exact ⟨hj, fun h => Nat.find_min he
        (hfind.symm ▸ Nat.lt_succ_self j) h⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularPainting (Ξ : Measure RankedMass) (m : ℕ) : Measure RankedMass :=
  Ξ.restrict (xiPaintingAnnulus m)

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (m : ℕ) :
    IsFiniteMeasure (xiAnnularPainting Ξ m) := by unfold xiAnnularPainting; infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularPainting_eventIntensity_bound (Ξ : Measure RankedMass) (m : ℕ) :
    xiEventIntensityMeasure (xiAnnularPainting Ξ m) univ ≤
      (xiPaintingThreshold m)⁻¹ * Ξ (xiPaintingAnnulus m) := by
  rw [xiEventIntensityMeasure_total]
  change (∫⁻ p in xiPaintingAnnulus m, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≤ _
  calc
    _ ≤ ∫⁻ _p in xiPaintingAnnulus m, (xiPaintingThreshold m)⁻¹ ∂Ξ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_xiPaintingAnnulus m)] with p hp
      exact ENNReal.inv_le_inv.mpr (xiPaintingAnnulus_subset m hp)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularPainting_eventIntensity_ne_top (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (m : ℕ) : xiEventIntensityMeasure (xiAnnularPainting Ξ m) univ ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (xiPaintingThreshold_pos m).ne')
      (measure_ne_top _ _))
    (xiAnnularPainting_eventIntensity_bound Ξ m)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem tsum_xiPaintingAnnulus_mass (Ξ : Measure RankedMass) :
    (∑' m, Ξ (xiPaintingAnnulus m)) = Ξ {p | 0 < paintboxCollisionMass p} := by
  rw [← measure_iUnion pairwiseDisjoint_xiPaintingAnnulus measurableSet_xiPaintingAnnulus,
    iUnion_xiPaintingAnnulus]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem ae_finite_xiPaintingAnnulus_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {C : ℝ≥0∞} (hC : C ≠ ∞)
    (A : ℕ → Set Ω) (hA : ∀ m, μ (A m) ≤ C * Ξ (xiPaintingAnnulus m)) :
    ∀ᵐ u ∂μ, {m | u ∈ A m}.Finite := by
  apply ae_finite_setOfPred_mem
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
  rw [ENNReal.tsum_mul_left, tsum_xiPaintingAnnulus_mass]
  exact ENNReal.mul_ne_top hC (measure_ne_top _ _)

end Rhone.Coalescent.ExchangeablePartition
