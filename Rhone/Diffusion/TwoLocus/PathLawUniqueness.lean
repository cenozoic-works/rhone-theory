/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness

/-!
# Uniqueness of two-locus polynomial diffusion path laws -/

@[expose] public section

open MeasureTheory
open scoped NNReal BoundedContinuousFunction

namespace Rhone.Diffusion

theorem twoLocus_polynomialDiffusionLaw_unique
    {KA KB : ℕ} {thetaA thetaB rho sigma : ℝ}
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ} {i0 : Fin KA}
    {x0 : Fin KA × Fin KB → ℝ}
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = x0) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hQ : IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, w 0 = x0) ∧
      (∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator thetaA thetaB rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂Q) = 0)) :
    P = Q := by
  classical
  have := hP.1
  have := hQ.1
  apply simplexDiffusion_polynomialDrift_unique
    (twoLocusDrift thetaA thetaB rho piA piB i0 sigma)
  · refine ⟨hP.1, hP.2.2.1, ?_⟩
    intro f s t hst k r hr h
    simpa only [twoLocusGenerator_eq_simplexDiffusionOp] using
      hP.2.2.2 f s t hst k r hr h
  · refine ⟨hQ.1, hQ.2.2.1, ?_⟩
    intro f s t hst k r hr h
    simpa only [twoLocusGenerator_eq_simplexDiffusionOp] using
      hQ.2.2.2 f s t hst k r hr h
  · calc
      P.map (fun w : C(ℝ≥0, Fin KA × Fin KB → ℝ) => w 0) =
          P.map (fun _ => x0) := Measure.map_congr hP.2.1
      _ = Q.map (fun _ => x0) := by simp
      _ = Q.map (fun w : C(ℝ≥0, Fin KA × Fin KB → ℝ) => w 0) :=
        (Measure.map_congr hQ.2.1).symm

end Rhone.Diffusion
