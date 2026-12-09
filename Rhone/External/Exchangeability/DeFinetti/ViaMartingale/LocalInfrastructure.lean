/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/LocalInfrastructure.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.norm_indicator_one_le <- Exchangeability.DeFinetti.ViaMartingale.norm_indicator_one_le, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/LocalInfrastructure.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.integrable_of_bounded_on_prob <- Exchangeability.DeFinetti.ViaMartingale.integrable_of_bounded_on_prob [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/LocalInfrastructure.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/LocalInfrastructure.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.Probability.CondIndep
/-! # Imported exchangeability: DeFinetti / ViaMartingale / LocalInfrastructure -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory _root_.Filter
namespace Exchangeability.DeFinetti.ViaMartingale
section ProbabilityMeasureHelpers
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/LocalInfrastructure.lean: integrable_of_bounded_on_prob”.
-/
lemma integrable_of_bounded_on_prob
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {h : α → ℝ} (hmeas : Measurable h) {C : ℝ}
    (hB : ∀ᵐ x ∂ν, ‖h x‖ ≤ C) : Integrable h ν := by
  by_cases hC : 0 ≤ C
  · apply MeasureTheory.Integrable.of_mem_Icc (-C) C hmeas.aemeasurable
    filter_upwards [hB] with x hx
    rw [Set.mem_Icc]
    rw [Real.norm_eq_abs] at hx
    rwa [abs_le] at hx
  · push Not at hC
    apply MeasureTheory.Integrable.of_mem_Icc 0 0 hmeas.aemeasurable
    filter_upwards [hB] with x hx
    rw [Set.mem_Icc]
    have : ‖h x‖ = 0 := by linarith [norm_nonneg (h x)]
    rw [Real.norm_eq_abs] at this
    simp [abs_eq_zero] at this
    simp [this]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/LocalInfrastructure.lean: norm_indicator_one_le”. -/
lemma norm_indicator_one_le {α : Type*} (S : Set α) (x : α) :
    ‖Set.indicator S (fun _ : α => (1 : ℝ)) x‖ ≤ 1 := by
  simp only [Real.norm_eq_abs]
  by_cases h : x ∈ S
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
end ProbabilityMeasureHelpers
section CondDistribUniqueness
end CondDistribUniqueness
section ConditionalIndependence
end ConditionalIndependence
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
