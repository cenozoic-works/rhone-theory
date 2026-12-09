/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintingAnnuli

/-! # Finite annuli give exactly the retained painting measures -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem iUnion_fin_xiPaintingAnnulus (m : ℕ) :
    (⋃ j : Fin (m + 1), xiPaintingAnnulus j.val) = xiRetainedPaintingSet m := by
  have hstep (k : ℕ) : xiRetainedPaintingSet k ⊆ xiRetainedPaintingSet (k + 1) := by
    intro p hp
    have hc : xiPaintingThreshold (k + 1) ≤ xiPaintingThreshold k := by
      apply ENNReal.inv_le_inv.mpr
      exact add_le_add_left (Nat.cast_le.mpr (Nat.le_succ k)) _
    exact hc.trans hp
  induction m with
  | zero =>
    ext p
    simp [xiPaintingAnnulus]
  | succ m ih =>
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : j.val < m + 1
      · apply hstep m
        rw [← ih]
        exact Set.mem_iUnion.mpr ⟨⟨j.val, h⟩, hj⟩
      · have he : j.val = m + 1 := by have := j.isLt; omega
        rw [he, xiPaintingAnnulus] at hj
        exact hj.1
    · intro h
      by_cases hp : p ∈ xiRetainedPaintingSet m
      · rw [← ih, Set.mem_iUnion] at hp
        obtain ⟨j, hj⟩ := hp
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last (m + 1), h, hp⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiRetainedPaintbox_eq_sum_annular (Ξ : Measure RankedMass) (m : ℕ) :
    xiRetainedPaintbox Ξ (xiPaintingThreshold m) =
      ∑ j : Fin (m + 1), xiAnnularPainting Ξ j.val := by
  change Ξ.restrict (xiRetainedPaintingSet m) = _
  have hd : Pairwise fun i j : Fin (m + 1) =>
      Disjoint (xiPaintingAnnulus i.val) (xiPaintingAnnulus j.val) :=
    fun _ _ h => pairwiseDisjoint_xiPaintingAnnulus (Fin.val_injective.ne h)
  rw [← iUnion_fin_xiPaintingAnnulus, Measure.restrict_iUnion hd
      (fun j => measurableSet_xiPaintingAnnulus j.val), Measure.sum_fintype]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiKingmanRate (Ξ : Measure RankedMass) : ℝ≥0 :=
  (Ξ {p | paintboxCollisionMass p = 0}).toNNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiKingmanComponent_eq_smul_dirac (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {p₀ : RankedMass} (h₀ : paintboxCollisionMass p₀ = 0) :
    xiKingmanComponent Ξ = xiKingmanRate Ξ • Measure.dirac p₀ := by
  have h := paintboxCollisionMass_zero_fibre p₀ h₀
  rw [xiKingmanComponent, h, Measure.restrict_singleton, xiKingmanRate, h]
  change Ξ {p₀} • Measure.dirac p₀ = ((Ξ {p₀}).toNNReal : ℝ≥0∞) • Measure.dirac p₀
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiPaintingTruncation_eq_sum_annular (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {p₀ : RankedMass} (h₀ : paintboxCollisionMass p₀ = 0) (m : ℕ) :
    xiPaintingTruncation Ξ (xiPaintingThreshold m) =
      (∑ j : Fin (m + 1), xiAnnularPainting Ξ j.val) + xiKingmanRate Ξ • Measure.dirac p₀ := by
  rw [xiPaintingTruncation_split Ξ (xiPaintingThreshold_pos m),
    xiRetainedPaintbox_eq_sum_annular, xiKingmanComponent_eq_smul_dirac Ξ h₀]

end Rhone.Coalescent.ExchangeablePartition
