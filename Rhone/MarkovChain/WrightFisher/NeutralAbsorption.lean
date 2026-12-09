/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs
public import Rhone.MarkovChain.FixationTrajectory

/-! # Fixation and mean absorption time on the fixed-size neutral Wright–Fisher chain -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory

/-- Source: durrett2008, sec. 7.4, Thms 7.3–7.5, pp. 262–263. -/
theorem fixation_prob_wf_diploid_neutral (N : ℕ) (hN : 0 < N) (i : Fin (2 * N + 1)) :
    ((wfChain (2 * N)).pathLaw i).real {ω | ∃ t, ω t = Fin.last (2 * N)} =
      (i : ℝ) / ((2 * N : ℕ) : ℝ) ∧
    ∀ h : Fin (2 * N + 1) → ℝ, (wfChain (2 * N)).IsHarmonic h →
      h 0 = 0 → h (Fin.last (2 * N)) = 1 → h i = (i : ℝ) / ((2 * N : ℕ) : ℝ) := by
  have hCopies : 0 < 2 * N := by omega
  refine ⟨wf_fixation_real hCopies i, ?_⟩
  intro h hh h0 h1
  exact wf_harmonic_unique hCopies h
    ((CountKernel.toFinChain_isHarmonic _ (wf_isStochastic (2 * N)) _).1 hh) h0 h1 i

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
theorem fixation_time_mean_wf_haploid_neutral (N : ℕ) (hN : 0 < N) :
    MeanTimeSpec (wfChain N) (fixationBoundary N) :=
  mean_of_boundary (wfChain_isAbsorbingSet hN) (wfChain_reaches N)

/-- Source: durrett2008, sec. 7.6, Thms 7.10–7.11, pp. 273–275. -/
theorem fixation_time_mean_wf_diploid_neutral (N : ℕ) (hN : 0 < N) :
    MeanTimeSpec (wfChain (2 * N)) (fixationBoundary (2 * N)) :=
  fixation_time_mean_wf_haploid_neutral (2 * N) (by omega)

end Rhone.MarkovChain
