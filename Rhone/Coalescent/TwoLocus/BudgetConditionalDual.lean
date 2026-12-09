/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BudgetProcessDual
public import Rhone.Probability.ProcessConstruction.NaturalFiltrationCylinder
public import Mathlib.Probability.Process.Adapted

/-! # Conditional duality for the neutral two-locus budget chain -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory ContinuousMap MvPolynomial Rhone.Diffusion Rhone.MarkovChain
open scoped NNReal BoundedContinuousFunction Matrix

variable {KA KB A B : ℕ}

open Classical in
theorem locusBudget_condExp_natural_duality
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA)
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hMart : ∀ f : MvPolynomial (Fin KA × Fin KB) ℝ, ∀ u : ℝ≥0, s ≤ u →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
        (∫ w, (eval (w u) f - eval (w s) f -
          ∫ v in (s : ℝ)..u, eval (w v.toNNReal)
            (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
              h (fun j => w (r j)) ∂P) = 0)
    (a : Option (LocusBudgetConfig KA KB A B)) :
    let Y (u : ℝ≥0) (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) := w u
    let F := Filtration.natural Y (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
    P[(fun w => locusBudgetTest (w t) a) | F s] =ᵐ[P] fun w =>
      ((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).semigroup
        ((t : ℝ) - s) *ᵥ locusBudgetTest (w s)) a := by
  classical
  let E := C(ℝ≥0, Fin KA × Fin KB → ℝ)
  let R : RateChain (Option (LocusBudgetConfig KA KB A B)) :=
    locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB
  let T := R.semigroup ((t : ℝ) - s)
  let Y (u : ℝ≥0) (w : E) := w u
  let hY (u : ℝ≥0) : StronglyMeasurable (Y u) :=
    (ContinuousMap.measurable_eval u).stronglyMeasurable
  let F := Filtration.natural Y hY
  let d (b : Option (LocusBudgetConfig KA KB A B)) (x : Fin KA × Fin KB → ℝ) :=
    locusBudgetTest x b
  have hd (b : Option (LocusBudgetConfig KA KB A B)) : Continuous (d b) := by
    cases b with
    | none => exact continuous_const
    | some ξ => exact MvPolynomial.continuous_eval _
  have hneed (f : (Fin KA × Fin KB → ℝ) → ℝ) (hf : Continuous f) (u : ℝ≥0) :
      Integrable (fun w : E => f (w u)) P := by
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound (hf.comp (continuous_eval_const u)).aestronglyMeasurable C ?_
    exact hP.mono fun w hw => hC _ (hw u)
  let g (x : Fin KA × Fin KB → ℝ) := (T *ᵥ locusBudgetTest x) a
  have hgc : Continuous g :=
    continuous_finsetSum _ fun b _ => continuous_const.mul (hd b)
  have hg : AEStronglyMeasurable[F s] (fun w : E => g (w s)) P :=
    (hgc.measurable.comp (Filtration.stronglyAdapted_natural hY s).measurable).stronglyMeasurable
      |>.aestronglyMeasurable
  apply Rhone.Probability.condExp_natural_eq_of_integral_mul_cylinder_eq Y hY
    (hneed (d a) (hd a) t) (hneed g hgc s) s hg
  intro k r hr H
  have he := locusBudget_history_duality (A := A) (B := B) hθA hθB hρ
    hπA hsA hπB hsB i0 hP s t hst k r H (fun f u hu => hMart f u hu k r hr H)
  have he' := congrFun he a
  let W (w : E) := H (fun j => w (r j))
  have hWm : Measurable W :=
    H.continuous.measurable.comp (Measurable.of_eval fun j => ContinuousMap.measurable_eval (r j))
  have hWb : ∀ᵐ w ∂P, ‖W w‖ ≤ ‖H‖ := ae_of_all _ fun _ => H.norm_coe_le_norm _
  change (∫ w, d a (w t) * W w ∂P) = ∫ w, g (w s) * W w ∂P
  change (∫ w, d a (w t) * W w ∂P) =
    (T *ᵥ (fun b => ∫ w, d b (w s) * W w ∂P)) a at he'
  rw [he']
  simp only [g, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun b _ =>
    ((hneed (d b) (hd b) s).mul_bdd hWm.aestronglyMeasurable hWb).const_mul (T a b))]
  simp only [integral_const_mul, d]
  rfl

end Rhone.Coalescent
