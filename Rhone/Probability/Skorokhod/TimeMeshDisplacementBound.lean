/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.TimeMeshJ1

/-! # Quantitative J1 comparison for matching ordered state changes -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod

theorem dist_j1_le_of_aligned {T : ℝ} {S : Type*} [MetricSpace S] (hT : 0 ≤ T)
    (f g : D T S) {ε : ℝ} (hε : 0 ≤ ε) (σ : TimeChange T)
    (heq : ∀ t, g (σ t) = f t) (hdisp : ∀ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| ≤ ε) :
    dist f g ≤ ε := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨t₀⟩
  rw [dist_eq_j1Dist, j1Dist]
  refine (ciInf_le (c := σ) ?_).trans ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨τ, rfl⟩
    have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T => |(τ t : ℝ) - t|) := by
      refine ⟨T, ?_⟩
      intro x hx
      obtain ⟨t, ht⟩ := hx
      rw [← ht]
      exact TimeChange.abs_sub_le τ hT t
    exact (abs_nonneg _).trans ((le_ciSup hb t₀).trans (le_max_left _ _))
  · apply max_le
    · exact ciSup_le hdisp
    · simp only [heq, dist_self, ciSup_const]
      exact hε

theorem dist_timeMeshPath_same_states_le {n : ℕ} {T : ℝ} {S : Type*} [MetricSpace S]
    (a b : StrictTimeMesh n T) (z : Fin (n + 2) → S) {ε : ℝ}
    (hε : ∀ i, |(b.val i : ℝ) - a.val i| ≤ ε) :
    dist (timeMeshPath a z) (timeMeshPath b z) ≤ ε := by
  obtain ⟨σ, heq, hdisp⟩ := exists_affine_step_alignment a.val b.val a.property.1 b.property.1
    a.property.2.1 b.property.2.1 a.property.2.2 b.property.2.2 z hε
  exact dist_j1_le_of_aligned ((a.val 0).property.1.trans (a.val 0).property.2)
    _ _ ((abs_nonneg _).trans (hε 0)) σ heq hdisp

end Rhone.MarkovChain
