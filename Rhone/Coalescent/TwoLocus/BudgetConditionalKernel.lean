/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BudgetConditionalDual
public import Rhone.Coalescent.TwoLocus.BudgetDualKernel

/-! # Conditional sampling moments for the neutral two-locus Wright–Fisher kernel -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory ContinuousMap MvPolynomial Rhone.Diffusion
open scoped NNReal BoundedContinuousFunction

open Classical in
theorem locusBudget_condExp_pathLaw_kernel_exists
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) :
    let E := C(ℝ≥0, Fin KA × Fin KB → ℝ)
    let Y (u : ℝ≥0) (w : E) := w u
    let F := Filtration.natural Y (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
    ∃ K : Kernel (gameteSimplex KA KB) E,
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
        (∀ (A B : ℕ) (s t : ℝ≥0), s ≤ t →
          ∀ a : Option (LocusBudgetConfig KA KB A B),
            (K x0)[(fun w => locusBudgetTest (w t) a) | F s] =ᵐ[K x0] fun w =>
              if hx : w s ∈ gameteSimplex KA KB then
                ∫ v, locusBudgetTest (v (t - s)) a ∂K ⟨w s, hx⟩
              else 0) := by
  obtain ⟨K, hK⟩ := locusBudget_dual_pathLaw_kernel_exists hθA hθB hρ hπA hsA hπB hsB i0
  refine ⟨K, fun x0 => ⟨(hK x0).1, (hK x0).2.1, (hK x0).2.2.1, (hK x0).2.2.2.1, ?_⟩⟩
  intro A B s t hst a
  have : IsProbabilityMeasure (K x0) := (hK x0).1
  have hSupport := (hK x0).2.2.1
  have hCond := locusBudget_condExp_natural_duality hθA hθB hρ hπA hsA hπB hsB i0
    hSupport s t hst (fun f u hu => (hK x0).2.2.2.1 f s u hu) a
  apply hCond.trans
  filter_upwards [hSupport] with w hw
  rw [dite_eq_left (hw s), (hK ⟨w s, hw s⟩).2.2.2.2 A B (t - s) a, NNReal.coe_sub hst]

end Rhone.Coalescent
