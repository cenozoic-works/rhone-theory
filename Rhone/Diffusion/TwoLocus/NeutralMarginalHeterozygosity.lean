/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.TwoLocus.PathLawKernel
public import Rhone.Diffusion.WrightFisher.Mutation.Diversity

/-! # Neutral marginal heterozygosity on the two-locus diffusion clocks -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial
open scoped NNReal BoundedContinuousFunction

/-- With-replacement heterozygosity of the first-locus marginal at the tagged allele. -/
noncomputable def twoLocusMarginalHeterozygosity (i : Fin 2)
    (x : Fin 2 × Fin 2 → ℝ) : ℝ :=
  let p := eval x (margA (KB := 2) i)
  2 * (p * (1 - p))

/-- The first-locus marginal heterozygosity has eigenvalue `-1` on the half clock. -/
theorem twoLocusGenerator_neutralMarginalHeterozygosity_half
    (rho : ℝ) (piA piB : Fin 2 → ℝ) (hPiB : ∑ j, piB j = 1) (i : Fin 2)
    {x : Fin 2 × Fin 2 → ℝ} (hx : x ∈ gameteSimplex 2 2) :
    eval x (twoLocusGenerator 0 0 rho piA piB i 0
      ((Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2) : Polynomial ℝ).eval₂
        MvPolynomial.C (margA (KB := 2) i))) / 2 = -twoLocusMarginalHeterozygosity i x := by
  let p : Polynomial ℝ := Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2)
  have hg := twoLocusGenerator_favoredMarginal_half 0 0 rho piA hPiB i 0 hx.2 p
  change eval x (twoLocusGenerator 0 0 rho piA piB i 0
    (p.eval₂ MvPolynomial.C (margA (KB := 2) i))) / 2 = -twoLocusMarginalHeterozygosity i x
  rw [hg, wfSelectionMutationGenerator, wfGenerator_eval]
  simp [p, Polynomial.derivative_mul, twoLocusMarginalHeterozygosity]
  ring

/-- The polynomial martingale problem for the neutral, unhalved two-locus generator. -/
def IsNeutralTwoLocusPolynomialLaw (rho : ℝ) (piA piB : Fin 2 → ℝ) (i : Fin 2)
    (x0 : Fin 2 × Fin 2 → ℝ) (P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ w ∂P, w 0 = x0) ∧
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
    (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
      ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
        (∫ w, (eval (w t) f - eval (w s) f -
          ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
            (twoLocusGenerator 0 0 rho piA piB i 0 f)) *
            h (fun j => w (r j)) ∂P) = 0)

/-- The original path law at time `t/2` and the same law at time `t` give the two rates. -/
theorem IsNeutralTwoLocusPolynomialLaw.integral_marginalHeterozygosity
    {rho : ℝ} {piA piB : Fin 2 → ℝ} {i : Fin 2}
    {x0 : Fin 2 × Fin 2 → ℝ} {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsNeutralTwoLocusPolynomialLaw rho piA piB i x0 P)
    (hPiB : ∑ j, piB j = 1) (t : ℝ≥0) :
    (∫ w, twoLocusMarginalHeterozygosity i (w ((1 / 2 : ℝ≥0) * t)) ∂P) =
      Real.exp (-(t : ℝ)) * twoLocusMarginalHeterozygosity i x0 ∧
    (∫ w, twoLocusMarginalHeterozygosity i (w t) ∂P) =
      Real.exp (-2 * (t : ℝ)) * twoLocusMarginalHeterozygosity i x0 := by
  let y : (Fin 2 × Fin 2 → ℝ) → ℝ := fun x => eval x (margA (KB := 2) i)
  let H : ℝ → ℝ := fun p => 2 * (p * (1 - p))
  have hy : Continuous y := MvPolynomial.continuous_eval _
  have hPath : Continuous (twoLocusFavoredHalfPath (KB := 2) i) :=
    (ContinuousMap.continuous_postcomp ⟨y, hy⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun s : ℝ≥0 => (1 / 2 : ℝ≥0) * s,
        continuous_const.mul continuous_id⟩)
  have hH : Continuous H := by
    dsimp [H]
    fun_prop
  have hScalar : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 (y x0)
      (twoLocusFavoredHalfLaw i P) := by
    simpa [y] using twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
      (sigma := 0) (rho := rho) (piA := piA) (i0 := i) (x0 := x0) hPiB hP
  have hHalf (s : ℝ≥0) :
      (∫ w, twoLocusMarginalHeterozygosity i (w ((1 / 2 : ℝ≥0) * s)) ∂P) =
        Real.exp (-(s : ℝ)) * twoLocusMarginalHeterozygosity i x0 := by
    have hMoment : (∫ v, v s * (1 - v s) ∂twoLocusFavoredHalfLaw i P) =
        y x0 * (1 - y x0) * Real.exp (-(s : ℝ)) := by
      simpa using hScalar.mutation_diversity le_rfl le_rfl hScalar.start_mem s
    have hMap := integral_map hPath.measurable.aemeasurable
      (hH.comp (continuous_eval_const s)).aestronglyMeasurable
        (μ := P)
    change (∫ v, H (v s) ∂twoLocusFavoredHalfLaw i P) =
      (∫ w, twoLocusMarginalHeterozygosity i (w ((1 / 2 : ℝ≥0) * s)) ∂P) at hMap
    rw [← hMap]
    change (∫ v, 2 * (v s * (1 - v s)) ∂twoLocusFavoredHalfLaw i P) =
      Real.exp (-(s : ℝ)) * (2 * (y x0 * (1 - y x0)))
    rw [integral_const_mul, hMoment]
    ring
  refine ⟨hHalf t, ?_⟩
  have h := hHalf (2 * t)
  rw [← mul_assoc, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_mul] at h
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, neg_mul] using h

/-- At one matched generation, the literal finite-census factor is strictly too small. -/
theorem IsNeutralTwoLocusPolynomialLaw.oneGeneration_marginalHeterozygosity_gt_literal
    {rho : ℝ} {piA piB : Fin 2 → ℝ} {i : Fin 2}
    {x0 : Fin 2 × Fin 2 → ℝ} {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsNeutralTwoLocusPolynomialLaw rho piA piB i x0 P)
    (hPiB : ∑ j, piB j = 1) {N : ℕ} (hN : 0 < N)
    (hH : 0 < twoLocusMarginalHeterozygosity i x0) :
    (1 - 1 / ((2 * N : ℕ) : ℝ)) * twoLocusMarginalHeterozygosity i x0 <
      ∫ w, twoLocusMarginalHeterozygosity i
        (w ((1 / 2 : ℝ≥0) * (1 / ((2 * N : ℕ) : ℝ≥0)))) ∂P := by
  rw [(hP.integral_marginalHeterozygosity hPiB (1 / ((2 * N : ℕ) : ℝ≥0))).1]
  have hM : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hN
  have h := Real.one_sub_lt_exp_neg (ne_of_gt (one_div_pos.mpr hM))
  apply mul_lt_mul_of_pos_right _ hH
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using h

/-- The neutral recombining path-law kernel realizes the half-clock and unhalved laws. -/
theorem twoLocus_neutralMarginalHeterozygosity_pathLaw
    {rho : ℝ} (hRho : 0 ≤ rho) {piA piB : Fin 2 → ℝ}
    (hPiA0 : ∀ i, 0 ≤ piA i) (hPiB0 : ∀ j, 0 ≤ piB j)
    (hPiA : ∑ i, piA i = 1) (hPiB : ∑ j, piB j = 1) (i : Fin 2) :
    ∃ K : ProbabilityTheory.Kernel (gameteSimplex 2 2) C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      ∀ x0 : gameteSimplex 2 2,
        IsNeutralTwoLocusPolynomialLaw rho piA piB i x0 (K x0) ∧
        ∀ t : ℝ≥0,
          (∫ w, twoLocusMarginalHeterozygosity i (w ((1 / 2 : ℝ≥0) * t)) ∂K x0) =
            Real.exp (-(t : ℝ)) * twoLocusMarginalHeterozygosity i x0 ∧
          (∫ w, twoLocusMarginalHeterozygosity i (w t) ∂K x0) =
            Real.exp (-2 * (t : ℝ)) * twoLocusMarginalHeterozygosity i x0 := by
  obtain ⟨K, hK⟩ := twoLocus_fixedStart_pathLaw_kernel_exists le_rfl le_rfl hRho
    hPiA0 hPiB0 hPiA hPiB i 0
  refine ⟨K, fun x0 => ⟨hK x0, fun t => ?_⟩⟩
  exact IsNeutralTwoLocusPolynomialLaw.integral_marginalHeterozygosity
    (hK x0) hPiB t

end Rhone.Diffusion
