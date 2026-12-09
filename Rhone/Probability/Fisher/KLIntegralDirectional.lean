/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformation/KLIntegralDirectional.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_fisher_8de630ab33b1
  declarations: Rhone.Probability.Fisher.pLine
    <- FisherInformation.pLine;
    Rhone.Probability.Fisher.fisherScoreIntegralDir
    <- FisherInformation.fisherScoreIntegralDir;
    Rhone.Probability.Fisher.fisherKLIntegralDir
    <- FisherInformation.fisherKLIntegralDir;
    Rhone.Probability.Fisher.fisherKLIntegralDir_eq_fisherScoreIntegralDir
    <- FisherInformation.fisherKLIntegralDir_eq_fisherScoreIntegralDir
  changes: Module system, imports and namespaces adapted; statements retained.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.KLIntegralRegularAt

/-! # `Rhone.Probability.Fisher.KLIntegralDirectional` -/

@[expose] public section

namespace Rhone.Probability.Fisher
noncomputable section

open TopologicalSpace MeasureTheory Filter Metric
open scoped BigOperators

universe uΘ uX

variable {Θ : Type uΘ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {X : Type uX} [MeasurableSpace X]

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.pLine”. -/
noncomputable def pLine (p : Θ → X → ℝ) (θ v : Θ) : ℝ → X → ℝ :=
  fun t x ↦ p (θ + t • v) x

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.fisherScoreIntegralDir”. -/
noncomputable def fisherScoreIntegralDir (μ : Measure X) (p : Θ → X → ℝ) (θ v : Θ) : ℝ :=
  fisherScoreIntegral (μ := μ) (p := pLine (p := p) θ v) 0

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.fisherKLIntegralDir”. -/
noncomputable def fisherKLIntegralDir (μ : Measure X) (p : Θ → X → ℝ) (θ v : Θ) : ℝ :=
  fisherKLIntegral (μ := μ) (p := pLine (p := p) θ v) 0

/-- Source: benenson_fisher_8de630ab33b1,
“FisherInformation.fisherKLIntegralDir_eq_fisherScoreIntegralDir”. -/
theorem fisherKLIntegralDir_eq_fisherScoreIntegralDir (μ : Measure X) (p : Θ → X → ℝ) (θ v : Θ)
    (h : KLIntegralRegularAt (μ := μ) (pLine (p := p) θ v) 0) :
    fisherKLIntegralDir (μ := μ) p θ v = fisherScoreIntegralDir (μ := μ) p θ v := by
  simpa [fisherKLIntegralDir, fisherScoreIntegralDir, pLine] using
    (fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt (μ := μ)
      (p := pLine (p := p) θ v) (θ := (0 : ℝ)) h)

end

end Rhone.Probability.Fisher
