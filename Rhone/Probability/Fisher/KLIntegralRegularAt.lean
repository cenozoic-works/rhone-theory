/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformation/KLIntegralRegularAt.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_fisher_8de630ab33b1
  declarations: Rhone.Probability.Fisher.KLIntegralRegularAt
    <- FisherInformation.KLIntegralRegularAt;
    Rhone.Probability.Fisher.fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt
    <- FisherInformation.fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt
  changes: Module system, imports and namespaces adapted; statements retained.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.KLIntegral

/-! # `Rhone.Probability.Fisher.KLIntegralRegularAt` -/

@[expose] public section

namespace Rhone.Probability.Fisher
noncomputable section

open TopologicalSpace MeasureTheory Filter Metric

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.KLIntegralRegularAt”. -/
structure KLIntegralRegularAt (p : ℝ → α → ℝ) (θ : ℝ) : Type _ where
  ε : ℝ
  ε_pos : 0 < ε
  hp0 : ∀ t : ℝ, ∀ x : α, p t x ≠ 0
  hp1 : ∀ x : α, ∀ t ∈ ball θ ε, DifferentiableAt ℝ (fun u ↦ p u x) t
  hp2 : ∀ x : α, ∀ t ∈ ball θ ε, DifferentiableAt ℝ (fun u ↦ deriv (fun s ↦ p s x) u) t
  hKL_meas :
    ∀ t ∈ ball θ ε,
      AEStronglyMeasurable (fun x ↦ p θ x * Real.log (p θ x / p t x)) μ
  hKL_int :
    ∀ t ∈ ball θ ε, Integrable (fun x ↦ p θ x * Real.log (p θ x / p t x)) μ
  hKL'_meas :
    ∀ t ∈ ball θ ε,
      AEStronglyMeasurable (fun x ↦ (-(p θ x) * (deriv (fun u ↦ p u x) t / p t x))) μ
  bound₁ : α → ℝ
  h_bound₁ :
    ∀ᵐ x ∂μ, ∀ t ∈ ball θ ε, ‖-(p θ x) * (deriv (fun u ↦ p u x) t / p t x)‖ ≤ bound₁ x
  bound₁_int : Integrable bound₁ μ
  hKL'_int :
    Integrable (fun x ↦ (-(p θ x) * (deriv (fun u ↦ p u x) θ / p θ x))) μ
  hKL''_meas :
    AEStronglyMeasurable
      (fun x ↦
        (-(p θ x) *
          ((deriv (fun u ↦ deriv (fun s ↦ p s x) u) θ * p θ x -
                  deriv (fun u ↦ p u x) θ * deriv (fun u ↦ p u x) θ) / (p θ x) ^ 2))) μ
  bound₂ : α → ℝ
  h_bound₂ :
    ∀ᵐ x ∂μ, ∀ t ∈ ball θ ε,
      ‖-(p θ x) *
          ((deriv (fun u ↦ deriv (fun s ↦ p s x) u) t * p t x -
                  deriv (fun u ↦ p u x) t * deriv (fun u ↦ p u x) t) / (p t x) ^ 2)‖
        ≤ bound₂ x
  bound₂_int : Integrable bound₂ μ
  hScore_int : Integrable (fun x ↦ (deriv (fun t ↦ p t x) θ) ^ 2 / p θ x) μ
  hSecond_int : Integrable (fun x ↦ deriv (fun u ↦ deriv (fun s ↦ p s x) u) θ) μ
  hInt_second : (∫ x, deriv (fun u ↦ deriv (fun s ↦ p s x) u) θ ∂μ) = 0

/-- Source: benenson_fisher_8de630ab33b1,
“FisherInformation.fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt”. -/
theorem fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt
    (p : ℝ → α → ℝ) (θ : ℝ) (h : KLIntegralRegularAt (μ := μ) p θ) :
    fisherKLIntegral (μ := μ) p θ = fisherScoreIntegral (μ := μ) p θ := by
  classical
  exact
    fisherKLIntegral_eq_fisherScoreIntegral (μ := μ) (p := p) (θ := θ) (ε := h.ε) h.ε_pos
      h.hp0 h.hp1 h.hp2 h.hKL_meas h.hKL_int h.hKL'_meas h.bound₁ h.h_bound₁ h.bound₁_int
      h.hKL'_int h.hKL''_meas h.bound₂ h.h_bound₂ h.bound₂_int h.hScore_int h.hSecond_int
      h.hInt_second

end

end Rhone.Probability.Fisher
