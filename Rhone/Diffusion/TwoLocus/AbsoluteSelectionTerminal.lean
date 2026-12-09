/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.TwoLocus.OppositeSelectionLaw
public import Rhone.Diffusion.TwoLocus.ConditioningSignSymmetry
public import Rhone.Diffusion.TwoLocus.StrongSelectionTerminal

/-!
# Actual terminal marker mean bound in absolute selection -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_mean_le_abs_selection
    (sigma : ℝ) (hSigma : 1 ≤ |sigma|)
    {KA KB : ℕ} {rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j0 : Fin KB} {x0 : gameteSimplex KA KB}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hFounder : ∀ j : Fin KB, j ≠ j0 →
      (x0 : Fin KA × Fin KB → ℝ) (i0, j) = 0)
    (hp0 : 0 < MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
      (margA (KB := KB) i0)) :
    Integrable (fun w => 1 - ∑ j : Fin KB,
      (∑ i : Fin KA,
        w ((wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) /
          (2 : ℝ≥0∞)).toNNReal) (i, j)) ^ 2)
      (ProbabilityTheory.cond P
        ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero)) ∧
      (∫ w, 1 - ∑ j : Fin KB,
        (∑ i : Fin KA,
          w ((wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) /
            (2 : ℝ≥0∞)).toNNReal) (i, j)) ^ 2
        ∂ProbabilityTheory.cond P
          ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero)) ≤
        min (rho * (1 - MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
          (margA (KB := KB) i0))) (4 * rho * (1 + Real.log |sigma|) / |sigma|) := by
  by_cases hs : 0 ≤ sigma
  · have hpos : 1 ≤ sigma := by simpa only [abs_of_nonneg hs] using hSigma
    simpa only [abs_of_nonneg hs] using
      twoLocus_successful_terminal_marker_mean_le_strong_selection
        sigma hpos hRho hP hFounder hp0
  · have hneg : sigma < 0 := lt_of_not_ge hs
    have hpos : 1 ≤ -sigma := by simpa only [abs_of_neg hneg] using hSigma
    obtain ⟨Q, _hMixture, hQ⟩ := twoLocus_oppositeSelectionLaw_exists hRho hP hp0
    have hcond := twoLocus_successful_pathLaw_sign_symmetry hRho hP hQ hp0
    have hbound := twoLocus_successful_terminal_marker_mean_le_strong_selection
      (-sigma) hpos hRho hQ hFounder hp0
    simpa only [hcond, abs_of_neg hneg] using hbound

end Rhone.Diffusion
