/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.External.RandomTrees.Skorokhod.Basic

/-! # Bottleneck range -/

@[expose] public section

open Set
namespace Rhone.Coalescent.BottleneckRange

open Rhone.MarkovChain.External.RandomTrees.Skorokhod

variable {T : ℝ} {E : Type*} [MetricSpace E]

theorem range_eq_of_dist_lt {ε : ℝ} (_hε : 0 < ε)
    (hsep : ∀ x y : E, dist x y < ε → x = y)
    {f g : D T E} (h : dist f g < ε) : Set.range f = Set.range g := by
  by_cases hT : 0 ≤ T
  · let : Nonempty (TimeChange T) := ⟨OrderIso.refl _⟩
    rw [dist_eq_j1Dist, j1Dist] at h
    obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt h
    have hm (t : Set.Icc (0 : ℝ) T) : f t = g (σ t) :=
      hsep _ _ ((le_ciSup (bddAbove_range_dist f g σ) t).trans_lt
        ((le_max_right _ _).trans_lt hσ))
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨σ t, (hm t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨σ.symm t, by simpa using hm (σ.symm t)⟩
  · ext x
    simp only [mem_range]
    constructor <;> rintro ⟨t, _⟩ <;> exact (hT (t.2.1.trans t.2.2)).elim

noncomputable def rangeIndicator (P : Set E → Prop) (f : D T E) : ℝ :=
  open Classical in if P (Set.range f) then 1 else 0

theorem continuous_rangeIndicator {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x y : E, dist x y < ε → x = y) (P : Set E → Prop) :
    Continuous (rangeIndicator (T := T) P) := by
  rw [Metric.continuous_iff]
  intro f r hr
  refine ⟨ε, hε, fun g hg => ?_⟩
  have he : Set.range g = Set.range f := range_eq_of_dist_lt hε hsep hg
  have hi : rangeIndicator P g = rangeIndicator P f := by
    unfold rangeIndicator
    rw [he]
  rwa [hi, dist_self]

end Rhone.Coalescent.BottleneckRange
