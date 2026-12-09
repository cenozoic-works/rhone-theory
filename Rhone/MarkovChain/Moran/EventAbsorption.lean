/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs
public import Rhone.MarkovChain.FixationTrajectory

/-! # Fixation and absorption in Moran birth–death events

A parent is sampled with relative fecundity `r` before an independent uniform
death. In the neutral one-replacement population the parent can replace itself.
Time is measured in single replacement attempts, including unchanged counts.
-/

@[expose] public section

namespace Rhone.MarkovChain

/-- The eventual fixation probability is the unique harmonic function with the
two endpoint values. The path probability also has the exact selected Moran form. -/
theorem moran_event_fixation_spec {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    FixationProbSpec (moranChain N r hr) {Fin.last N} {0} ∧
      ∀ i : Fin (N + 1), ((moranChain N r hr).pathLaw i).real
        {ω | ∃ n, ω n = Fin.last N} = moranFixProb N r i := by
  exact ⟨fixation_of_boundary hN (moranChain_isAbsorbingSet N hr) (moranChain_reaches N hr),
    moran_fixation_real hN hr⟩

/-- A single neutral replacement has fixation probability equal to initial
frequency, uniquely specified by the same boundary problem. -/
theorem moran_overlap_fixation_spec {N : ℕ} (hN : 0 < N) :
    FixationProbSpec (moranChain N 1 one_pos) {Fin.last N} {0} ∧
      ∀ i : Fin (N + 1), ((moranChain N 1 one_pos).pathLaw i).real
        {ω | ∃ n, ω n = Fin.last N} = (i : ℝ) / N :=
  ⟨(moran_event_fixation_spec hN one_pos).1, moran_fixation_real_neutral hN⟩

/-- The mean count of neutral single-replacement events up to loss or fixation
is the unique zero-boundary solution to the discrete Poisson equation. -/
theorem moran_overlap_mean_absorption_spec (N : ℕ) :
    MeanTimeSpec (moranChain N 1 one_pos) (fixationBoundary N) :=
  mean_of_boundary (moranChain_isAbsorbingSet N one_pos) (moranChain_reaches N one_pos)

end Rhone.MarkovChain
