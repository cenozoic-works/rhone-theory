/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Moran
public import Rhone.MarkovChain.CoreBridge

/-!
# Explicit admissible payoff Moran model -/

@[expose] public section

namespace Rhone.Diffusion

open MarkovChain

def moranPayoffAdmissible (w a b c d : ℝ) : Prop :=
  0 < w ∧ 0 < 1 - w + w * a ∧ 0 < 1 - w + w * d ∧
    0 ≤ 1 - w + w * b ∧ 0 ≤ 1 - w + w * c

/-- Source: traulsen2005, “eq. (2)”; traulsen2005, p. 1. -/
noncomputable def moranExcludedPayoffA (a b : ℝ) (N i : ℕ) : ℝ :=
  (a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1)

/-- Source: traulsen2005, “eq. (2)”; traulsen2005, p. 1. -/
noncomputable def moranExcludedPayoffB (c d : ℝ) (N i : ℕ) : ℝ :=
  (c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1)

/-- Source: traulsen2005, “baseline reproductive-fitness paragraph”; traulsen2005, p. 1. -/
noncomputable def moranExcludedFitnessA (w a b : ℝ) (N i : ℕ) : ℝ :=
  1 - w + w * moranExcludedPayoffA a b N i

/-- Source: traulsen2005, “baseline reproductive-fitness paragraph”; traulsen2005, p. 1. -/
noncomputable def moranExcludedFitnessB (w c d : ℝ) (N i : ℕ) : ℝ :=
  1 - w + w * moranExcludedPayoffB c d N i

/-- Source: traulsen2005, “eqs. (3)–(4) and population-mean paragraph”; traulsen2005, pp. 1–2. -/
noncomputable def moranTotalFitness (w a b c d : ℝ) (N i : ℕ) : ℝ :=
  (i : ℝ) * moranExcludedFitnessA w a b N i +
    ((N : ℝ) - i) * moranExcludedFitnessB w c d N i

/-- Source: traulsen2005, “eq. (3)”; traulsen2005, p. 1. -/
noncomputable def moranPayoffUp (w a b c d : ℝ) (N i : ℕ) : ℝ :=
  moranExcludedFitnessA w a b N i * (i : ℝ) * ((N : ℝ) - i) /
    ((N : ℝ) * moranTotalFitness w a b c d N i)

/-- Source: traulsen2005, “eq. (4)”; traulsen2005, p. 2. -/
noncomputable def moranPayoffDown (w a b c d : ℝ) (N i : ℕ) : ℝ :=
  moranExcludedFitnessB w c d N i * (i : ℝ) * ((N : ℝ) - i) /
    ((N : ℝ) * moranTotalFitness w a b c d N i)

/-- Source: traulsen2005, “stay-probability paragraph after eq. (6)”; traulsen2005, p. 2. -/
noncomputable def moranPayoffStay (w a b c d : ℝ) (N i : ℕ) : ℝ :=
  1 - moranPayoffUp w a b c d N i - moranPayoffDown w a b c d N i

/-- Source: traulsen2005, “eqs. (3)–(4) and paragraph after eq. (6)”; traulsen2005, pp. 1–2. -/
noncomputable def moranPayoffSourceRow (w a b c d : ℝ) (N i j : ℕ) : ℝ :=
  (if j = i then moranPayoffStay w a b c d N i else 0) +
    (if j = i + 1 then moranPayoffUp w a b c d N i else 0) +
    (if i = j + 1 then moranPayoffDown w a b c d N i else 0)

noncomputable def moranPayoffKernel (w a b c d : ℝ) (N : ℕ) : CountKernel N :=
  if 3 ≤ N then
    fun i j => moranPayoffSourceRow w a b c d N (i : ℕ) (j : ℕ)
  else moran N 1

end Rhone.Diffusion
