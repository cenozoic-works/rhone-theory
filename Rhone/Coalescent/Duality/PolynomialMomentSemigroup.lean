/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BudgetProcessDual
public import Rhone.Diffusion.MartingaleProblem

/-! # Lifting polynomial generator duals to cylinder-weighted moment semigroups -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Rhone.MarkovChain
open scoped NNReal BoundedContinuousFunction Matrix

theorem polynomial_martingale_history_duality
    {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)
    {A : (ℝ → ℝ) → ℝ → ℝ} {E : Set ℝ} (hE : IsCompact E)
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsMartingaleSolution A polynomialFunctions E x P)
    (p : S → ℝ[X])
    (hgen : ∀ i z, A (fun y => (p i).eval y) z = ∑ j, R.Q i j * (p j).eval z)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    let m : ℝ≥0 → S → ℝ := fun u i =>
      ∫ w, (p i).eval (w u) * h (fun j => w (r j)) ∂P
    m t = R.semigroup ((t : ℝ) - s) *ᵥ m s := by
  let _ := hP.isProbabilityMeasure
  let f (i : S) (y : ℝ) := (p i).eval y
  let H (w : C(ℝ≥0, ℝ)) := h (fun j => w (r j))
  have hf (i : S) : Continuous (f i) := (p i).continuous
  have hH : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  refine R.continuousPath_history_evolution hE hP.mem f hf H hH ‖h‖
    (fun w => h.norm_coe_le_norm _) s t hst ?_
  intro i u hsu
  have hm := hP.martingale (f i) ⟨p i, rfl⟩ s u hsu k r hr h
  refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans hm
  congr 2
  apply intervalIntegral.integral_congr
  intro v _
  exact (hgen i (w v.toNNReal)).symm

end Rhone.Diffusion
