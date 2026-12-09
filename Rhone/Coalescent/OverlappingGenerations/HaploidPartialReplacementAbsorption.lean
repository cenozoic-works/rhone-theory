/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.OverlappingGenerations.GlobalPartialReplacementAbsorption

/-! # Fixation under partial haploid cohort replacement

One step retains a uniform subset of the old cohort and fills every vacancy
from an independent uniform parent in the original cohort. The endpoints are
accessible exactly when a copy is replaced or the census is already one.
-/

@[expose] public section

namespace Rhone.MarkovChain.GlobalPartialReplacement

variable {M B : ℕ}

/-- The endpoint-accessibility hypothesis for the finite harmonic and Poisson systems. -/
theorem haploid_partial_reaches_iff (hM : 0 < M) (hB : B ≤ M) :
    (model hM hB).countChain.Reaches (fixationBoundary M) ↔ 0 < B ∨ M = 1 := by
  by_cases hn : 2 ≤ M
  · rw [(model hM hB).countChain_reaches_iff hn]
    constructor
    · intro hd
      left
      by_contra! hz
      obtain rfl : B = 0 := by omega
      let k : Fin M := ⟨0, hM⟩
      have hv := ((model hM hB).nonDegenerate_iff_offspringVariance_pos k).1 hd
      have den : 0 < (M : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < M by omega))
      have hc := (model hM hB).pairCoalProb_eq_offspringVariance k
      rw [pair_clock hn hB] at hc
      simp only [EffectiveSpectrum.prC, Nat.cast_zero, zero_mul, zero_div] at hc
      exact (div_pos hv den).ne' hc.symm
    · intro h
      exact partialReplacement_nonDegenerate hn ⟨by omega, hB⟩
  · have one : M = 1 := by omega
    exact ⟨fun _ => Or.inr one, fun _ => (model hM hB).countChain_reaches_of_le_one (by omega)⟩

/-- Source: durrett2008, sec. 7.4, Thms. 7.3–7.5, pp. 262–263. -/
theorem wf_haploid_partial_fixation (hM : 0 < M) (hB : B ≤ M) (h : 0 < B ∨ M = 1) :
    FixationProbSpec (model hM hB).countChain {Fin.last M} {0} ∧
      ∀ i : Fin (M + 1), ((model hM hB).countChain.pathLaw i).real
        {ω | ∃ t, ω t = Fin.last M} = (i : ℝ) / M := by
  have hr := (haploid_partial_reaches_iff hM hB).2 h
  exact ⟨fixation_of_boundary hM (canningsChain_absorbing _) hr,
    (model hM hB).fixation_real_of_reaches hM hr⟩

/-- From each interior count, both boundary events have positive probability. -/
theorem haploid_partial_both_endpoints (hM : 0 < M) (hB : B ≤ M) (h : 0 < B ∨ M = 1)
    (i : Fin (M + 1)) (hi : 0 < i.val) (hiM : i.val < M) :
    0 < ((model hM hB).countChain.pathLaw i).real {ω | ∃ t, ω t = Fin.last M} ∧
      0 < ((model hM hB).countChain.pathLaw i).real {ω | ∃ t, ω t = 0} := by
  have hr := (haploid_partial_reaches_iff hM hB).2 h
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rw [(model hM hB).fixation_real_of_reaches hM hr,
    loss_real_of_martingale hM _ (model hM hB).countChain_expect_count hr]
  exact ⟨div_pos (by exact_mod_cast hi) hm,
    sub_pos.mpr ((div_lt_one hm).2 (by exact_mod_cast hiM))⟩

/-- Source: durrett2008, sec. 7.6, Thms. 7.10–7.11, pp. 273–275. -/
theorem wf_haploid_partial_mean_absorption (hM : 0 < M) (hB : B ≤ M) (h : 0 < B ∨ M = 1) :
    MeanTimeSpec (model hM hB).countChain (fixationBoundary M) :=
  mean_of_boundary (canningsChain_absorbing _) ((haploid_partial_reaches_iff hM hB).2 h)

end Rhone.MarkovChain.GlobalPartialReplacement
