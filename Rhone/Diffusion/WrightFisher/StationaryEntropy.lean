/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.StationaryPathLaw
public import Rhone.Probability.InitialDensityEntropy

/-! # Entropy monotonicity for initial-density tilts of a stationary Wright–Fisher diffusion -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal

theorem IsWrightFisherSelectionMutationInitialLaw.initialDensity_kl_antitone
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ P)
    (hstationary : ∀ t : ℝ≥0, P.map (fun w => w t) = μ)
    (density : ℝ → ℝ≥0∞) (hd : Measurable density)
    [IsFiniteMeasure (P.withDensity (density ∘ fun w => w 0))] :
    Antitone (fun t : ℝ≥0 => klDiv
      ((P.withDensity (density ∘ fun w => w 0)).map (fun w => w t)) μ) := by
  let : IsProbabilityMeasure P := hP.1
  intro s t hst
  have hMarkov := hP.condIndep_stoppedPast_future_eval s t hst
  have hs0 : (0 : ℝ≥0) ≤ s := by positivity
  have hCI : CondIndepFun (MeasurableSpace.comap
      (fun w : C(ℝ≥0, ℝ) => w s) inferInstance)
      (ContinuousMap.measurable_eval s).comap_le (fun w => w 0) (fun w => w t) P := by
    simpa [Function.comp_def, min_eq_left hs0] using
      hMarkov.comp (ContinuousMap.measurable_eval (0 : ℝ≥0)) measurable_id
  have hkl := Rhone.Probability.klDiv_map_initialDensity_le P
    (ContinuousMap.measurable_eval (0 : ℝ≥0))
    (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval t) hCI density hd
  rw [hstationary s, hstationary t] at hkl
  exact hkl

theorem wrightFisherSelectionMutation_stationaryInitialDensityEntropy_exists
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2
        (wrightMeasureSel sigma theta1 theta2) P ∧
      (∀ t : ℝ≥0, P.map (fun w => w t) = wrightMeasureSel sigma theta1 theta2) ∧
      ∀ (density : ℝ → ℝ≥0∞), Measurable density →
        IsFiniteMeasure (P.withDensity (density ∘ fun w => w 0)) →
        Antitone (fun t : ℝ≥0 => klDiv
          ((P.withDensity (density ∘ fun w => w 0)).map (fun w => w t))
          (wrightMeasureSel sigma theta1 theta2)) := by
  obtain ⟨P, hP, hmarg, _⟩ := wrightFisherSelectionMutation_stationaryPathLaw_exists sigma h1 h2
  refine ⟨P, hP, hmarg, fun density hd hfinite => ?_⟩
  exact hP.initialDensity_kl_antitone hmarg density hd

end Rhone.Diffusion
