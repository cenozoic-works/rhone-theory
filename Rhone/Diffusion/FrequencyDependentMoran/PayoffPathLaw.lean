/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffKernel
public import Rhone.Diffusion.ChainPathLimit

/-!
# Moran frequencies, update clock and continuous path laws

Source: traulsen2005, “before eq. (8)”; traulsen2005, p. 2. -/

@[expose] public section

namespace Rhone.Diffusion

open MarkovChain MeasureTheory Filter Topology Set Probability
open scoped NNReal

/-- Source: traulsen2005, “before eq. (8)”; traulsen2005, p. 2. -/
noncomputable def moranFrequency (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  ((i : ℕ) : ℝ) / (N : ℝ)

/-- Source: traulsen2005, “before eq. (8)”; traulsen2005, p. 2. -/
noncomputable def moranUpdateClock (N : ℕ) : ℝ :=
  ((max N 1 : ℕ) : ℝ)

noncomputable def moranPayoffPathLaw (w a b c d : ℝ)
    (h : moranPayoffAdmissible w a b c d) (N : ℕ)
    (i : Fin (N + 1)) : ProbabilityMeasure C(ℝ≥0, ℝ) :=
  chainPathLaw (moranPayoffChain w a b c d h N)
    (moranFrequency N) (moranUpdateClock N) i

theorem moranFrequency_mem_Icc (N : ℕ) (i : Fin (N + 1)) :
    moranFrequency N i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    simp [moranFrequency]
  · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hi : ((i : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hNR.le, (div_le_one₀ hNR).mpr hi⟩

end Rhone.Diffusion
