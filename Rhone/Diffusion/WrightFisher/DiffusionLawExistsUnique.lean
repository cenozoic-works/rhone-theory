/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WrightFisherPathLimit
public import Rhone.Diffusion.WrightFisherUniqueness

/-!
# Existence and uniqueness of the Wright–Fisher diffusion law

Source: ethier_kurtz1986, ch. 8, ch. 10, sec. 1. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

/-- Source: ethier_kurtz1986, ch. 8, ch. 10, sec. 1. -/
theorem wrightFisherDiffusionLaw_existsUnique {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P := by
  obtain ⟨P, hP⟩ := wrightFisherDiffusionLaw_exists hx
  exact ⟨P, hP, fun Q hQ => hQ.unique hP⟩

end Rhone.Diffusion
