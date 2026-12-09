/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.Boundary.ContinuousPathHitting
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# First boundary time on continuous paths -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def wfFirstBoundaryTime (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | w t = 0 ∨ w t = 1})

theorem wfFirstBoundaryTime_le_iff (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) :
    wfFirstBoundaryTime w ≤ (T : ℝ≥0∞) ↔
      w ∈ wfHitsBy 0 T ∪ wfHitsBy 1 T := by
  let H : Set ℝ≥0 := {t | w t = 0 ∨ w t = 1}
  have hc : IsClosed H :=
    (isClosed_eq w.continuous continuous_const).union
      (isClosed_eq w.continuous continuous_const)
  constructor
  · intro h
    have hn : H.Nonempty := by
      by_contra he
      have he' : H = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      have hh : wfFirstBoundaryTime w = ⊤ := by
        change sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' H) = ⊤
        simp [he']
      rw [hh] at h
      exact ENNReal.coe_ne_top (top_le_iff.mp h)
    have hl := hc.isLeast_csInf hn (OrderBot.bddBelow H)
    have he : wfFirstBoundaryTime w = ((sInf H : ℝ≥0) : ℝ≥0∞) := by
      apply le_antisymm
      · exact sInf_le ⟨sInf H, hl.1, rfl⟩
      · apply le_sInf
        rintro y ⟨u, hu, rfl⟩
        exact ENNReal.coe_le_coe.mpr (hl.2 hu)
    rw [he] at h
    have ht : sInf H ≤ T := by exact_mod_cast h
    rcases hl.1 with h0 | h1
    · exact Or.inl ⟨sInf H, ht, h0⟩
    · exact Or.inr ⟨sInf H, ht, h1⟩
  · rintro (⟨u, hu, h0⟩ | ⟨u, hu, h1⟩)
    · exact le_trans (sInf_le ⟨u, Or.inl h0, rfl⟩) (ENNReal.coe_le_coe.mpr hu)
    · exact le_trans (sInf_le ⟨u, Or.inr h1, rfl⟩) (ENNReal.coe_le_coe.mpr hu)

theorem measurable_wfFirstBoundaryTime :
    Measurable wfFirstBoundaryTime := by
  apply measurable_of_Iic
  intro a
  by_cases ha : a = ⊤
  · subst a
    simp
  · lift a to ℝ≥0 using ha with a
    have he : wfFirstBoundaryTime ⁻¹' Iic (a : ℝ≥0∞) =
        wfHitsBy 0 a ∪ wfHitsBy 1 a := by
      ext w
      exact wfFirstBoundaryTime_le_iff w a
    rw [he]
    exact ((isClosed_wfHitsBy 0 a).union (isClosed_wfHitsBy 1 a)).measurableSet

end Rhone.Diffusion
