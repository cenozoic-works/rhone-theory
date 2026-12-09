/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformation/KLFiniteDirectional.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_fisher_8de630ab33b1
  declarations: Rhone.Probability.Fisher.Finite.pLine
    <- FisherInformation.Fisher.pLine;
    Rhone.Probability.Fisher.Finite.fisherScoreDir
    <- FisherInformation.Fisher.fisherScoreDir;
    Rhone.Probability.Fisher.Finite.fisherKLDir
    <- FisherInformation.Fisher.fisherKLDir;
    Rhone.Probability.Fisher.Finite.fisherKLDir_eq_fisherScoreDir
    <- FisherInformation.Fisher.fisherKLDir_eq_fisherScoreDir
  changes: Module system, imports and namespaces adapted; statements retained.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.KLFinite
public import Rhone.Probability.Fisher.RegularFinite

/-! # `Rhone.Probability.Fisher.KLFiniteDirectional` -/

@[expose] public section

open scoped BigOperators

namespace Rhone.Probability.Fisher
namespace Finite

universe uΘ uα

variable {Θ : Type uΘ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {α : Type uα} [Fintype α]

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.Fisher.pLine”. -/
noncomputable def pLine (p : Θ → α → ℝ) (θ v : Θ) : ℝ → α → ℝ :=
  fun t x ↦ p (θ + t • v) x

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.Fisher.fisherScoreDir”. -/
noncomputable def fisherScoreDir (p : Θ → α → ℝ) (θ v : Θ) : ℝ :=
  _root_.Rhone.Probability.Fisher.fisherScore (α := α) (p := pLine (α := α) p θ v) 0

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.Fisher.fisherKLDir”. -/
noncomputable def fisherKLDir (p : Θ → α → ℝ) (θ v : Θ) : ℝ :=
  _root_.Rhone.Probability.Fisher.fisherKL (α := α) (p := pLine (α := α) p θ v) 0

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.Fisher.fisherKLDir_eq_fisherScoreDir”.
-/
theorem fisherKLDir_eq_fisherScoreDir
    (M : _root_.Rhone.Probability.Fisher.RegularDensityModelFinite Θ α)
    (θ v : Θ) :
    fisherKLDir (α := α) M.p θ v = fisherScoreDir (α := α) M.p θ v := by
  classical
  simpa [fisherKLDir, fisherScoreDir, pLine] using!
    (_root_.Rhone.Probability.Fisher.fisherKL_eq_fisherScore (α := α)
      (p := fun t x ↦ M.p (θ + t • v) x)
      (θ := (0 : ℝ))
      (hp0 := by
        intro t x
        exact M.ne_zero (θ := θ + t • v) x)
      (hnorm := by
        intro t
        simpa using M.sum_eq_one (θ := θ + t • v))
      (hp1 := by
        intro x
        simpa using M.line_diff θ v x)
      (hp2 := by
        intro x
        simpa using M.line_diff_deriv θ v x))

end Finite

end Rhone.Probability.Fisher
