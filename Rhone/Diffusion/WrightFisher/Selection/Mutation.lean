/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.MartingaleProblem

/-!
# The Wright–Fisher generator with selection and two-way mutation

Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

noncomputable def wfDriftGenerator (b : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wfGenerator f x + b x * deriv f x

/-- Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/
noncomputable def wfSelectionMutationGenerator (s theta1 theta2 : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wfGenerator f x +
    (s * x * (1 - x) + (theta1 * (1 - x) - theta2 * x) / 2) * deriv f x

/-- Source: dawson_greven2011_duality, Thm 1, eq. (1.24), p. 7. -/
def IsWrightFisherSelectionMutationDiffusionLaw (s theta1 theta2 x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsMartingaleSolution (wfSelectionMutationGenerator s theta1 theta2)
    polynomialFunctions (Set.Icc 0 1) x P

theorem IsWrightFisherSelectionMutationDiffusionLaw.toGenicDrift
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    IsMartingaleSolution (wfDriftGenerator (fun z => sigma * z * (1 - z)))
      polynomialFunctions (Set.Icc 0 1) x P where
  isProbabilityMeasure := hP.isProbabilityMeasure
  start := hP.start
  mem := hP.mem
  martingale := by
    simpa only [wfSelectionMutationGenerator, wfDriftGenerator, zero_mul, sub_zero,
      zero_div, add_zero] using hP.martingale

end Rhone.Diffusion
