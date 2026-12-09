/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformation/KLIntegralDirectionalFDeriv.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_fisher_8de630ab33b1
  declarations: Rhone.Probability.Fisher.fisherScoreIntegralDir_eq_integral_fderiv_sq_div
    <- FisherInformation.fisherScoreIntegralDir_eq_integral_fderiv_sq_div;
    Rhone.Probability.Fisher.fisherKLIntegralDir_eq_integral_fderiv_sq_div
    <- FisherInformation.fisherKLIntegralDir_eq_integral_fderiv_sq_div
  changes: Module system, imports and namespaces adapted; statements retained.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Rhone.Probability.Fisher.KLIntegralDirectional

/-! # `Rhone.Probability.Fisher.KLIntegralDirectionalFDeriv` -/

@[expose] public section

namespace Rhone.Probability.Fisher
noncomputable section

open TopologicalSpace MeasureTheory Filter Metric

universe uΘ uX

variable {Θ : Type uΘ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {X : Type uX} [MeasurableSpace X]

/-- Source: benenson_fisher_8de630ab33b1,
“FisherInformation.fisherScoreIntegralDir_eq_integral_fderiv_sq_div”. -/
theorem fisherScoreIntegralDir_eq_integral_fderiv_sq_div (μ : Measure X) (p : Θ → X → ℝ) (θ v : Θ)
    (hp_diff : ∀ x : X, DifferentiableAt ℝ (fun t : Θ ↦ p t x) θ) :
    fisherScoreIntegralDir (μ := μ) p θ v =
      ∫ x, ((fderiv ℝ (fun t : Θ ↦ p t x) θ) v) ^ 2 / p θ x ∂μ := by
  have h_line (x : X) :
      deriv (fun t : ℝ ↦ p (θ + t • v) x) 0 =
        (fderiv ℝ (fun t : Θ ↦ p t x) θ) v := by
    have h :=
      (hp_diff x).lineDeriv_eq_fderiv (x := θ) (v := v) (f := fun t : Θ ↦ p t x)
    simpa [lineDeriv] using h
  simp [fisherScoreIntegralDir, fisherScoreIntegral, pLine, h_line]

/-- Source: benenson_fisher_8de630ab33b1,
“FisherInformation.fisherKLIntegralDir_eq_integral_fderiv_sq_div”. -/
theorem fisherKLIntegralDir_eq_integral_fderiv_sq_div (μ : Measure X) (p : Θ → X → ℝ) (θ v : Θ)
    (h : KLIntegralRegularAt (μ := μ) (pLine (p := p) θ v) 0)
    (hp_diff : ∀ x : X, DifferentiableAt ℝ (fun t : Θ ↦ p t x) θ) :
    fisherKLIntegralDir (μ := μ) p θ v =
      ∫ x, ((fderiv ℝ (fun t : Θ ↦ p t x) θ) v) ^ 2 / p θ x ∂μ := by
  calc
    fisherKLIntegralDir (μ := μ) p θ v
        = fisherScoreIntegralDir (μ := μ) p θ v := by
            simpa using fisherKLIntegralDir_eq_fisherScoreIntegralDir (μ := μ) (p := p) (θ := θ)
              (v := v) h
    _ = ∫ x, ((fderiv ℝ (fun t : Θ ↦ p t x) θ) v) ^ 2 / p θ x ∂μ := by
          simpa using fisherScoreIntegralDir_eq_integral_fderiv_sq_div (μ := μ) (p := p) (θ := θ)
            (v := v) hp_diff

end

end Rhone.Probability.Fisher
