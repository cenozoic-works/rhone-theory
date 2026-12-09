/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusGenealogy.Bounds
public import Rhone.Diffusion.TwoLocus.BudgetGenerator
public import Rhone.MarkovChain.RateChain

/-! # A finite two-locus generator dual with separate locus budgets -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent

open Finset MvPolynomial Rhone.Diffusion Rhone.MarkovChain Rhone.LinearAlgebra.Recursion
variable {KA KB A B : ℕ}

theorem locusBudgetGain_row_le_diag (θA θB ρ : ℝ) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (ξ : LocusBudgetConfig KA KB A B) :
    (∑ ζ, locusBudgetGain θA θB ρ πA πB ξ ζ) ≤ diag θA θB ρ ξ.val := by
  have h := TwoLocusGenealogy.rhs_one_le_diag (ρ := ρ) hθA hθB hπA hsA hπB hsB ξ.val
  rw [rhs_eq_sum_locusBudgetGain θA θB ρ πA πB ξ] at h
  simpa only [mul_one] using h

open Classical in
def locusBudgetQ (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) :
    Matrix (Option (LocusBudgetConfig KA KB A B)) (Option (LocusBudgetConfig KA KB A B)) ℝ
  | none, _ => 0
  | some ξ, none => diag θA θB ρ ξ.val - ∑ ζ, locusBudgetGain θA θB ρ πA πB ξ ζ
  | some ξ, some ζ =>
    locusBudgetGain θA θB ρ πA πB ξ ζ - if ξ = ζ then diag θA θB ρ ξ.val else 0

def locusBudgetRateChain (θA θB ρ : ℝ) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1) :
    RateChain (Option (LocusBudgetConfig KA KB A B)) where
  Q := locusBudgetQ θA θB ρ πA πB
  off_diag_nonneg u v h := by
    cases u with
    | none => simp [locusBudgetQ]
    | some ξ =>
      cases v with
      | none =>
        exact sub_nonneg.mpr
          (locusBudgetGain_row_le_diag θA θB ρ hθA hθB hπA hsA hπB hsB ξ)
      | some ζ =>
        have hne : ξ ≠ ζ := fun he => h (congrArg some he)
        simpa [locusBudgetQ, hne] using
          locusBudgetGain_nonneg θA θB ρ hθA hθB hρ πA πB hπA hπB ξ ζ
  row_sum u := by
    classical
    cases u with
    | none => simp [locusBudgetQ]
    | some ξ =>
      rw [Fintype.sum_option]
      simp only [locusBudgetQ, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
      ring

def locusBudgetTest (x : Fin KA × Fin KB → ℝ) :
    Option (LocusBudgetConfig KA KB A B) → ℝ
  | none => 0
  | some ξ => eval x (sampleMonomial ξ.val)

theorem eval_neutralGenerator_locusBudgetRateChain (θA θB ρ : ℝ)
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    {x : Fin KA × Fin KB → ℝ} (hx : ∑ g, x g = 1) (ξ : LocusBudgetConfig KA KB A B) :
    eval x (neutralGenerator θA θB ρ πA πB (sampleMonomial ξ.val)) =
      ∑ v, (locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).Q (some ξ) v *
        locusBudgetTest x v := by
  classical
  rw [eval_neutralGenerator_locusBudget θA θB ρ hsA hsB hx, Fintype.sum_option]
  simp only [locusBudgetRateChain, locusBudgetQ, locusBudgetTest, mul_zero, zero_add, sub_mul,
    sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

end Rhone.Coalescent
