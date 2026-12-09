/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BudgetProcessDual
public import Rhone.Diffusion.TwoLocus.PathLawKernel

/-! # Measurable two-locus Wright–Fisher laws with finite sampling duals -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Rhone.Diffusion Rhone.MarkovChain
open scoped NNReal BoundedContinuousFunction Matrix

open Classical in
theorem locusBudget_dual_pathLaw_kernel_exists
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) :
    ∃ K : ProbabilityTheory.Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ),
      ∀ x0 : gameteSimplex KA KB,
        IsProbabilityMeasure (K x0) ∧
        (∀ᵐ w ∂K x0, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
        (∀ᵐ w ∂K x0, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
        (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
          ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
            (∫ w, (eval (w t) f - eval (w s) f -
              ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
                (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
                h (fun j => w (r j)) ∂K x0) = 0) ∧
        (∀ (A B : ℕ) (t : ℝ≥0) (a : Option (LocusBudgetConfig KA KB A B)),
          (∫ w, locusBudgetTest (w t) a ∂K x0) =
            ((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).semigroup
              t *ᵥ locusBudgetTest (x0 : Fin KA × Fin KB → ℝ)) a) := by
  obtain ⟨K, hK⟩ :=
    twoLocus_fixedStart_pathLaw_kernel_exists hθA hθB hρ hπA hπB hsA hsB i0 0
  refine ⟨K, fun x0 => ⟨(hK x0).1, (hK x0).2.1, (hK x0).2.2.1, (hK x0).2.2.2, ?_⟩⟩
  intro A B t a
  exact locusBudget_pathLaw_duality hθA hθB hρ hπA hsA hπB hsB i0 (hK x0) t a

end Rhone.Coalescent
