/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationMarkov

/-!
# The neutral Wright–Fisher diffusion law is the selection-mutation law at zero rates

Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

/-- Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/
theorem isWrightFisherDiffusionLaw_iff_selectionMutation_zero {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} :
    IsWrightFisherDiffusionLaw x P ↔ IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x P := by
  have hg : wfSelectionMutationGenerator 0 0 0 = wfGenerator := by
    funext f z
    simp [wfSelectionMutationGenerator]
  unfold IsWrightFisherDiffusionLaw IsWrightFisherSelectionMutationDiffusionLaw
  rw [hg]

/-- Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/
theorem IsWrightFisherDiffusionLaw.condIndep_stoppedPast_future_eval
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    letI : IsProbabilityMeasure P := hP.isProbabilityMeasure
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w s) inferInstance)
      (ContinuousMap.measurable_eval s).comap_le
      (fun w : C(ℝ≥0, ℝ) =>
        (⟨fun u : ℝ≥0 => w (min u s),
          w.continuous.comp (continuous_id.min continuous_const)⟩ : C(ℝ≥0, ℝ)))
      (fun w : C(ℝ≥0, ℝ) => w t)
      P :=
  ((isWrightFisherDiffusionLaw_iff_selectionMutation_zero.mp hP).condIndep_stoppedPast_future_eval
    s t hst)

end Rhone.Diffusion
