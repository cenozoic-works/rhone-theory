/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.Probability.Fisher.ChainRule

/-! # Exact finite-chain path scores and Fisher information -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def finitePathMass (C : FinChain S) :
    (n : ℕ) → S → (Fin n → S) → ℝ
  | 0, _, _ => 1
  | n + 1, x, ω => C.P x (ω 0) * finitePathMass C n (ω 0) (fun i => ω i.succ)

omit [DecidableEq S] in
theorem finitePathMass_nonneg (C : FinChain S) (n : ℕ) (x : S) (ω : Fin n → S) :
    0 ≤ finitePathMass C n x ω := by
  induction n generalizing x with
  | zero => simp [finitePathMass]
  | succ n ih => exact mul_nonneg (C.nonneg x (ω 0)) (ih (ω 0) (fun i => ω i.succ))

omit [DecidableEq S] in
theorem sum_finitePathMass (C : FinChain S) (n : ℕ) (x : S) :
    (∑ ω : Fin n → S, finitePathMass C n x ω) = 1 := by
  classical
  induction n generalizing x with
  | zero => simp [finitePathMass]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => S))
      (finitePathMass C (n + 1) x)]
    change (∑ z : S × (Fin n → S), C.P x z.1 * finitePathMass C n z.1 z.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact C.row_sum x

noncomputable def finitePathLaw (C : FinChain S) (n : ℕ) (x : S) :
    FiniteLaw (Fin n → S) :=
  { mass := finitePathMass C n x
    nonneg := finitePathMass_nonneg C n x
    total := sum_finitePathMass C n x }

omit [DecidableEq S] in
theorem finitePathMass_eq_prod (C : FinChain S) (n : ℕ) (z : ℕ → S) :
    finitePathMass C n (z 0) (fun i => z (i + 1)) =
      ∏ k ∈ Finset.range n, C.P (z k) (z (k + 1)) := by
  induction n generalizing z with
  | zero => simp [finitePathMass]
  | succ n ih =>
    have h := congrArg (fun a : ℝ => C.P (z 0) (z 1) * a) (ih (fun k => z (k + 1)))
    simpa only [finitePathMass, Finset.prod_range_succ', Fin.val_zero, zero_add,
      Fin.val_succ, Nat.add_assoc, mul_comm] using h

theorem pathLaw_real_cylinder_finitePathMass [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : FinChain S) (n : ℕ) (x : S) (z : ℕ → S) :
    (C.pathLaw x).real {ω | ∀ i ≤ n, ω i = z i} =
      (if x = z 0 then 1 else 0) * finitePathMass C n (z 0) (fun i => z (i + 1)) := by
  rw [pathLaw_real_cylinder, finitePathMass_eq_prod]

noncomputable def finitePathScore (C : ℝ → FinChain S) (θ : ℝ) :
    (n : ℕ) → S → (Fin n → S) → ℝ
  | 0, _, _ => 0
  | n + 1, x, ω => deriv (fun t => (C t).P x (ω 0)) θ / (C θ).P x (ω 0) +
      finitePathScore C θ n (ω 0) (fun i => ω i.succ)

omit [DecidableEq S] in
theorem finitePathMass_differentiableAt (C : ℝ → FinChain S) (θ : ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun t => (C t).P x y) θ)
    (n : ℕ) (x : S) (ω : Fin n → S) :
    DifferentiableAt ℝ (fun t => finitePathMass (C t) n x ω) θ := by
  induction n generalizing x with
  | zero => simpa only [finitePathMass] using differentiableAt_const (1 : ℝ)
  | succ n ih =>
    simpa only [finitePathMass] using!
      (hd x (ω 0)).mul (ih (ω 0) (fun i => ω i.succ))

omit [DecidableEq S] in
theorem deriv_finitePathMass (C : ℝ → FinChain S) (θ : ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun t => (C t).P x y) θ)
    (n : ℕ) (x : S) (ω : Fin n → S) :
    deriv (fun t => finitePathMass (C t) n x ω) θ =
      finitePathMass (C θ) n x ω * finitePathScore C θ n x ω := by
  induction n generalizing x with
  | zero => simp [finitePathMass, finitePathScore]
  | succ n ih =>
    change deriv (fun t => (C t).P x (ω 0) *
      finitePathMass (C t) n (ω 0) (fun i => ω i.succ)) θ = _
    rw [((hd x (ω 0)).hasDerivAt.fun_mul
      (finitePathMass_differentiableAt C θ hd n (ω 0) (fun i => ω i.succ)).hasDerivAt).deriv,
      ih]
    have hrow : (C θ).P x (ω 0) *
        (deriv (fun t => (C t).P x (ω 0)) θ / (C θ).P x (ω 0)) =
        deriv (fun t => (C t).P x (ω 0)) θ := by
      by_cases hz : (C θ).P x (ω 0) = 0
      · have hm : IsLocalMin (fun t => (C t).P x (ω 0)) θ :=
          Filter.Eventually.of_forall fun t => by simpa [hz] using (C t).nonneg x (ω 0)
        simp [hz, hm.deriv_eq_zero]
      · field_simp [hz]
    dsimp [finitePathMass, finitePathScore]
    linear_combination -finitePathMass (C θ) n (ω 0) (fun i => ω i.succ) * hrow

noncomputable def pathFisherInformation (C : ℝ → FinChain S) (θ : ℝ) (n : ℕ) (x : S) : ℝ :=
  fisherScore (fun t ω => finitePathMass (C t) n x ω) θ

omit [DecidableEq S] in
theorem pathFisherInformation_succ (C : ℝ → FinChain S) (θ : ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun t => (C t).P x y) θ) (n : ℕ) (x : S) :
    pathFisherInformation C θ (n + 1) x =
      fisherScore (fun t y => (C t).P x y) θ +
        ∑ y, (C θ).P x y * pathFisherInformation C θ n y := by
  classical
  let p : ℝ → FiniteLaw S := fun t =>
    { mass := (C t).P x, nonneg := (C t).nonneg x, total := (C t).row_sum x }
  let K : ℝ → S → FiniteLaw (Fin n → S) := fun t y => finitePathLaw (C t) n y
  have h := fisherScore_jointLaw p K θ (fun y => hd x y)
    (fun y ω => finitePathMass_differentiableAt C θ hd n y ω)
  unfold pathFisherInformation fisherScore
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => S))
    (fun ω => deriv (fun t => finitePathMass (C t) (n + 1) x ω) θ ^ 2 /
      finitePathMass (C θ) (n + 1) x ω)]
  exact h

theorem pathFisherInformation_eq_sum (C : ℝ → FinChain S) (θ : ℝ)
    (hd : ∀ x y, DifferentiableAt ℝ (fun t => (C t).P x y) θ) (n : ℕ) (x : S) :
    pathFisherInformation C θ n x =
      ∑ k ∈ Finset.range n,
        (C θ).expectN k (fun y => fisherScore (fun t z => (C t).P y z) θ) x := by
  classical
  induction n generalizing x with
  | zero => simp [pathFisherInformation, fisherScore, finitePathMass]
  | succ n ih =>
    rw [pathFisherInformation_succ C θ hd, Finset.sum_range_succ']
    simp only [expectN_zero]
    conv_rhs => rw [add_comm]
    congr 1
    simp only [ih, expectN_succ, expect_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
end Rhone.MarkovChain.FinChain
