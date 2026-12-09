/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.WrightFisherWeylDual
public import Rhone.Coalescent.Duality.PolynomialMomentSemigroup

/-! # Mutation moment semigroups from the Weyl generator intertwining -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial MeasureTheory Rhone.MarkovChain
open scoped NNReal BoundedContinuousFunction Matrix

noncomputable def wfWeylMomentPolynomial (K : ℕ) : wfTruncatedDualState K → ℝ[X]
  | none => 0
  | some n => X ^ n.val

theorem eval_wfWeylMomentPolynomial (K : ℕ) (i : wfTruncatedDualState K) (z : ℝ) :
    (wfWeylMomentPolynomial K i).eval z = wfTruncatedDualMonomial K z i := by
  cases i <;> simp [wfWeylMomentPolynomial, wfTruncatedDualMonomial]

theorem wfMutationWeylGenerator_duality (K : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : wfTruncatedDualState K) (z : ℝ) :
    wfSelectionMutationGenerator 0 a b (fun y => wfTruncatedDualMonomial K y i) z =
      ∑ j, (wfTruncatedDualChain 0 a b le_rfl ha hb K).Q i j *
        wfTruncatedDualMonomial K z j := by
  cases i with
  | none =>
    simp_rw [← eval_wfWeylMomentPolynomial]
    rw [← eval_wfWeylOperator]
    simp [wfWeylMomentPolynomial, wfTruncatedDualChain, wfTruncatedDualMatrix]
  | some n =>
    change wfSelectionMutationGenerator 0 a b (fun y => y ^ n.val) z =
      ∑ j, wfTruncatedDualMatrix 0 a b K (some n) j * wfTruncatedDualMonomial K z j
    rw [wfSelectionMutationGenerator_monomial_via_weyl, wfTruncatedDualMatrix_apply]
    simp [wfTruncatedDualDown, wfTruncatedDualMonomial, sub_eq_add_neg]

theorem wfMutationWeyl_history_duality
    {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 a b x P)
    (K : ℕ) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    let m : ℝ≥0 → wfTruncatedDualState K → ℝ := fun u i =>
      ∫ w, wfTruncatedDualMonomial K (w u) i * h (fun j => w (r j)) ∂P
    m t = (wfTruncatedDualChain 0 a b le_rfl ha hb K).semigroup ((t : ℝ) - s) *ᵥ m s := by
  have hM := polynomial_martingale_history_duality
    (wfTruncatedDualChain 0 a b le_rfl ha hb K) isCompact_Icc hP
    (wfWeylMomentPolynomial K) (by
      intro i z
      simp only [eval_wfWeylMomentPolynomial]
      exact wfMutationWeylGenerator_duality K a b ha hb i z)
    s t hst k r hr h
  simpa only [eval_wfWeylMomentPolynomial] using hM

theorem wfNeutralWeyl_history_duality
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (N : ℕ) (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    let m : ℝ≥0 → Fin (N + 1) → ℝ := fun u i =>
      ∫ w, w u ^ i.val * h (fun j => w (r j)) ∂P
    m t = (Coalescent.blockChain N).semigroup ((t : ℝ) - s) *ᵥ m s := by
  have hM := polynomial_martingale_history_duality (Coalescent.blockChain N) isCompact_Icc hP
    (fun i => X ^ i.val) (by
      intro i z
      simp only [eval_pow, eval_X]
      exact wfGenerator_blockChain_duality_via_weyl N i z) s t hst k r hr h
  simpa only [eval_pow, eval_X] using hM

theorem integral_pow_eq_wfMutationWeyl_semigroup
    {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 a b x P)
    (K : ℕ) (n : Fin (K + 1)) (t : ℝ≥0) :
    (∫ w, w t ^ n.val ∂P) =
      ∑ j, (wfTruncatedDualChain 0 a b le_rfl ha hb K).semigroup t (some n) j *
        wfTruncatedDualMonomial K x j := by
  let _ := hP.isProbabilityMeasure
  have he := congrFun
    (wfMutationWeyl_history_duality ha hb hP K 0 t zero_le 0 Fin.elim0 (fun i => i.elim0)
      (BoundedContinuousFunction.const _ 1)) (some n)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero, sub_zero,
    Matrix.mulVec, dotProduct, wfTruncatedDualMonomial] at he ⊢
  refine he.trans (Finset.sum_congr rfl fun j _ => congrArg (fun v => _ * v) ?_)
  have h0 : (∫ w, wfTruncatedDualMonomial K (w 0) j ∂P) = wfTruncatedDualMonomial K x j := by
    rw [integral_congr_ae (g := fun _ => wfTruncatedDualMonomial K x j)
      (hP.start.mono fun w hw => by rw [hw])]
    simp
  exact h0

end Rhone.Diffusion
