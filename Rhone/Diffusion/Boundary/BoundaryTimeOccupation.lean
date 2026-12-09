/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.Boundary.FirstBoundaryTime
public import Rhone.Diffusion.WrightFisher.FiniteAbsorption

/-!
# Interior occupation and first boundary time -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set
open scoped NNReal ENNReal

theorem wfInteriorOccupation_eq_min_firstBoundaryTime
    (w : C(ℝ≥0, ℝ))
    (hw : ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1)
    (ha : (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1))
    (T : ℝ≥0) :
    ENNReal.ofReal (wfInteriorOccupation T w) =
      min (T : ℝ≥0∞) (wfFirstBoundaryTime w) := by
  have hb (u : ℝ≥0) :
      wfFirstBoundaryTime w ≤ (u : ℝ≥0∞) ↔ w u = 0 ∨ w u = 1 := by
    rw [wfFirstBoundaryTime_le_iff]
    constructor
    · rintro (⟨v, hv, h0⟩ | ⟨v, hv, h1⟩)
      · exact Or.inl (ha.1 v u hv h0)
      · exact Or.inr (ha.2 v u hv h1)
    · rintro (h0 | h1)
      · exact Or.inl ⟨u, le_rfl, h0⟩
      · exact Or.inr ⟨u, le_rfl, h1⟩
  have hi (u : ℝ≥0) :
      w u ∈ Ioo (0 : ℝ) 1 ↔ (u : ℝ≥0∞) < wfFirstBoundaryTime w := by
    rw [← not_le, hb]
    have hu := hw u
    simp only [mem_Ioo, not_or]
    constructor
    · exact fun h => ⟨ne_of_gt h.1, ne_of_lt h.2⟩
    · rintro ⟨h0, h1⟩
      exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
  by_cases ht : wfFirstBoundaryTime w = ⊤
  · have he : wfInteriorOccupation T w = (T : ℝ) := by
      unfold wfInteriorOccupation
      calc
        _ = ∫ _ in (0 : ℝ)..(T : ℝ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          have hm : w u.toNNReal ∈ Ioo (0 : ℝ) 1 := (hi _).2 (by simp [ht])
          simp [hm]
        _ = (T : ℝ) := by simp
    rw [he, ht]
    simp
  · lift wfFirstBoundaryTime w to ℝ≥0 using ht with r hr
    let a : ℝ := min (T : ℝ) (r : ℝ)
    have ha0 : 0 ≤ a := le_min T.coe_nonneg r.coe_nonneg
    have haT : a ≤ (T : ℝ) := min_le_left _ _
    have he : wfInteriorOccupation T w = a := by
      unfold wfInteriorOccupation
      calc
        _ = ∫ u in (0 : ℝ)..(T : ℝ),
            ({u : ℝ | u ≤ a}.indicator (fun _ : ℝ => 1)) u := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [Measure.ae_ne volume (r : ℝ)] with u hur hu
          have hu0 : 0 ≤ u := le_of_lt ((uIoc_of_le T.coe_nonneg ▸ hu).1)
          have huT : u ≤ (T : ℝ) := (uIoc_of_le T.coe_nonneg ▸ hu).2
          have hiu : w u.toNNReal ∈ Ioo (0 : ℝ) 1 ↔ u < (r : ℝ) := by
            rw [hi, ENNReal.coe_lt_coe]
            exact_mod_cast (show u.toNNReal < r ↔ u < (r : ℝ) by
              rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0])
          have hcut : u ≤ a ↔ u < (r : ℝ) := by
            dsimp [a]
            rw [le_min_iff]
            exact ⟨fun h => lt_of_le_of_ne h.2 hur,
              fun h => ⟨huT, h.le⟩⟩
          simp only [Set.indicator_apply, mem_ofPred_eq]
          simp only [hiu, hcut]
        _ = ∫ _ in (0 : ℝ)..a, (1 : ℝ) :=
          intervalIntegral.integral_indicator ⟨ha0, haT⟩
        _ = a := by simp
    rw [he]
    simp only [a, ENNReal.ofReal_min]
    simp

end Rhone.Diffusion
