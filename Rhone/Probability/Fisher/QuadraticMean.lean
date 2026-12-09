/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.QMD
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Directional Fisher information of quadratic-mean differentiable models -/

@[expose] public section

namespace Rhone.Probability.Fisher

open MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {θ : E}

structure QuadraticMeanModelAt (μ : Measure Ω) (θ : E) where
  law : E → Measure Ω
  probability : ∀ t, IsProbabilityMeasure (law t)
  dominated : ∀ t, law t ≪ μ
  score : E →L[ℝ] (Ω →₂[law θ] ℝ)
  hasQMD : QMD.HasQuadraticMeanDerivWithinAt law μ Set.univ θ score.toLinearMap

noncomputable def qmdInformation (M : QuadraticMeanModelAt μ θ) (v : E) : ℝ :=
  ‖M.score v‖ ^ 2

theorem qmdInformation_eq_integral (M : QuadraticMeanModelAt μ θ) (v : E) :
    qmdInformation M v = ∫ ω, (M.score v ω) ^ 2 ∂M.law θ := by
  rw [qmdInformation, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem qmdInformation_smul (M : QuadraticMeanModelAt μ θ) (c : ℝ) (v : E) :
    qmdInformation M (c • v) = c ^ 2 * qmdInformation M v := by
  simp only [qmdInformation, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end Rhone.Probability.Fisher
