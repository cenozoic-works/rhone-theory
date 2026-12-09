/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationPathLimit
public import Rhone.Diffusion.WrightFisher.Selection.MutationMomentUniqueness
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection

/-!
# Existence and uniqueness of the selected and mutated Wright–Fisher law

Source: dawson_greven2011_duality, Theorems 1–2, pp. 7, 16–17. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

theorem IsWrightFisherSelectionMutationDiffusionLaw.unique
    {s theta1 theta2 x : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x Q) :
    P = Q := by
  rcases le_total s 0 with hs | hs
  · exact IsWrightFisherSelectionMutationDiffusionLaw.unique_of_nonpos_selection
      hs htheta1 htheta2 hP hQ
  · have href : wfSMReflectLaw P = wfSMReflectLaw Q :=
      IsWrightFisherSelectionMutationDiffusionLaw.unique_of_nonpos_selection
        (neg_nonpos.mpr hs) htheta2 htheta1 hP.reflect hQ.reflect
    have htwice := congrArg wfSMReflectLaw href
    simpa only [wfSMReflectLaw_involutive P, wfSMReflectLaw_involutive Q] using htwice

theorem wrightFisherSelectionMutationDiffusionLaw_existsUnique
    (s : ℝ) {theta1 theta2 x : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P := by
  obtain ⟨P, hP⟩ := wrightFisherSelectionMutationDiffusionLaw_exists s htheta1 htheta2 hx
  refine ⟨P, hP, ?_⟩
  intro Q hQ
  exact IsWrightFisherSelectionMutationDiffusionLaw.unique htheta1 htheta2 hQ hP

end Rhone.Diffusion
