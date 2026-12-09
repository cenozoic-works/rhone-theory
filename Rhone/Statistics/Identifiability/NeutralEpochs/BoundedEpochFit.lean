/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.Identifiability.NeutralEpochs.BoundedEpochLipschitz

/-! # Stable minimum-distance fitting of bounded epoch histories -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Set
open scoped NNReal

theorem exists_canonicalEpochMeanSfs_minimum_distance
    (K m : ℕ) (θ : ℝ≥0) (gap maxCut minSize maxSize minJump : ℝ)
    (hB : (neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump).Nonempty)
    (y : Fin m → ℝ) :
    ∃ q ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
      ∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
        dist (canonicalEpochMeanSfs m θ q) y ≤ dist (canonicalEpochMeanSfs m θ p) y := by
  obtain ⟨q, hq, hmin⟩ :=
    (isCompact_neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump).exists_isMinOn
      hB ((continuous_canonicalEpochMeanSfs m θ).dist continuous_const).continuousOn
  exact ⟨q, hq, hmin⟩

theorem canonicalEpochMeanSfs_minimum_distance_error
    (K m : ℕ) (hm : 2 * K + 1 ≤ m) (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0)
    (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    ∃ C : ℝ≥0, ∀ (y : Fin m → ℝ)
      (q : NeutralEpochCoordinates K) (_ : q ∈ neutralEpochCoordinateBox K gap maxCut
        minSize maxSize minJump),
      (∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
        dist (canonicalEpochMeanSfs m θ q) y ≤ dist (canonicalEpochMeanSfs m θ p) y) →
      ∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
        dist q p ≤ (C : ℝ) * dist (canonicalEpochMeanSfs m θ p) y := by
  obtain ⟨C, _, hC⟩ := canonicalEpochMeanSfs_box_bilipschitz K m hm θ hθ gap maxCut
    minSize maxSize minJump hgap hsize hjump
  refine ⟨2 * C, fun y q hq hmin p hp => ?_⟩
  calc
    dist q p ≤ (C : ℝ) * dist (canonicalEpochMeanSfs m θ q) (canonicalEpochMeanSfs m θ p) :=
      (hC q hq p hp).1
    _ ≤ (C : ℝ) * (dist (canonicalEpochMeanSfs m θ q) y +
      dist (canonicalEpochMeanSfs m θ p) y) :=
        mul_le_mul_of_nonneg_left (dist_triangle_right _ _ _) C.property
    _ ≤ (C : ℝ) * (dist (canonicalEpochMeanSfs m θ p) y +
      dist (canonicalEpochMeanSfs m θ p) y) := by gcongr; exact hmin p hp
    _ = ((2 * C : ℝ≥0) : ℝ) * dist (canonicalEpochMeanSfs m θ p) y := by push_cast; ring

end Rhone.Statistics.Identifiability
