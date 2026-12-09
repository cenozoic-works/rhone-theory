/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FiniteDimLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Finite-dimensional Markov identities for finite-state rate chains -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset MeasureTheory Filter
open scoped NNReal ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem cons_snoc_castSucc {A : Type*} {k : ℕ} (a b : A)
    (w : Fin (k + 1) → A) (i : Fin (k + 2)) :
    (Fin.cons a (Fin.snoc w b) : Fin (k + 3) → A) i.castSucc =
      (Fin.cons a w : Fin (k + 2) → A) i := by
  induction i using Fin.cases with
  | zero => simp
  | succ i => rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

/-- Source: ethier_kurtz1986, ch. 4, sec. 1. -/
theorem fddMass_snoc (R : RateChain S) (x : S) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (z : Fin (k + 1) → S) (u : ℝ) (y : S) :
    R.fddMass x (Fin.snoc t u) (Fin.snoc z y) =
      R.fddMass x t z * R.semigroup (u - t (Fin.last k)) (z (Fin.last k)) y := by
  unfold fddMass
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
      cons_snoc_castSucc 0 u t i.castSucc, cons_snoc_castSucc x y z i.castSucc]
  · rw [Fin.snoc_last, Fin.snoc_last, ← Fin.succ_last, ← Fin.succ_castSucc, Fin.cons_succ,
      Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

private theorem integral_fdd (R : RateChain S) (x : S) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (g : (Fin k → S) → ℝ) :
    ∫ z, g z ∂R.fdd x (fun i => (t i : ℝ)) =
      ∑ z, R.fddMass x (fun i => (t i : ℝ)) z * g z := by
  have hm : Monotone (fun i => (t i : ℝ)) := fun _ _ h => ht h
  have : IsProbabilityMeasure (R.fdd x (fun i => (t i : ℝ))) :=
    R.isProbabilityMeasure_fdd x hm (fun i => (t i).property)
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, fdd_apply_singleton, smul_eq_mul,
    ENNReal.toReal_ofReal (R.fddMass_nonneg x hm (fun i => (t i).property) _)]

private theorem monotone_snoc {k : ℕ} (v : Fin (k + 1) → ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k) ≤ u) : Monotone (Fin.snoc v u) := by
  intro i j hij
  induction j using Fin.lastCases with
  | cast j =>
    induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hv (Fin.castSucc_le_castSucc_iff.mp hij)
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
  | last =>
    induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (hv (Fin.le_last i)).trans hu
    | last => exact le_rfl

/-- Source: ethier_kurtz1986, ch. 4, sec. 1. -/
theorem HasFDD.setIntegral_future_eq {R : RateChain S} {x : S}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hX : R.HasFDD x μ X) {k : ℕ} (v : Fin (k + 1) → ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k) ≤ u)
    (A : Set (Fin (k + 1) → S)) (g : S → ℝ) :
    (∫ ω in {ω | (fun i => X (v i) ω) ∈ A}, g (X u ω) ∂μ) =
      ∫ ω in {ω | (fun i => X (v i) ω) ∈ A},
        (R.semigroupChain ((u : ℝ) - v (Fin.last k)) (sub_nonneg.mpr hu)).expect
          g (X (v (Fin.last k)) ω) ∂μ := by
  classical
  let s := v (Fin.last k)
  let C := R.semigroupChain ((u : ℝ) - s) (sub_nonneg.mpr hu)
  let p (ω : Ω) (i : Fin (k + 1)) := X (v i) ω
  let V : Fin (k + 2) → ℝ≥0 := Fin.snoc v u
  let q (ω : Ω) (i : Fin (k + 2)) := X (V i) ω
  have hp : Measurable p := Measurable.of_eval fun i => hX.measurable (v i)
  have hq : Measurable q := Measurable.of_eval fun i => hX.measurable (V i)
  let B := p ⁻¹' A
  have hB : MeasurableSet B := hp MeasurableSet.of_discrete
  let H (w : Fin (k + 2) → S) : ℝ :=
    (Fin.init ⁻¹' A).indicator (fun w => g (w (Fin.last (k + 1)))) w
  let G (w : Fin (k + 1) → S) : ℝ :=
    A.indicator (fun w => C.expect g (w (Fin.last k))) w
  have he1 : (B.indicator (fun ω => g (X u ω))) = H ∘ q := by
    funext ω
    have hi : Fin.init (q ω) = p ω := by
      funext i
      exact congrArg (fun t => X t ω) (Fin.snoc_castSucc _ _ i)
    simp [H, B, Set.indicator, hi, q, V]
  have he2 : B.indicator (fun ω => C.expect g (X s ω)) = G ∘ p := by
    funext ω
    rfl
  change (∫ ω in B, g (X u ω) ∂μ) = ∫ ω in B, C.expect g (X s ω) ∂μ
  rw [← integral_indicator hB, ← integral_indicator hB, he1, he2]
  change (∫ ω, H (q ω) ∂μ) = ∫ ω, G (p ω) ∂μ
  have hH : Measurable H := Measurable.of_discrete
  have hG : Measurable G := Measurable.of_discrete
  rw [← integral_map hq.aemeasurable hH.aestronglyMeasurable,
    ← integral_map hp.aemeasurable hG.aestronglyMeasurable]
  rw [show μ.map q = R.fdd x (fun i => (V i : ℝ)) from hX.map_fdd _ V (monotone_snoc v hv u hu),
    show μ.map p = R.fdd x (fun i => (v i : ℝ)) from hX.map_fdd _ v hv,
    integral_fdd R x V (monotone_snoc v hv u hu),
    integral_fdd R x v hv]
  let e : ((Fin (k + 1) → S) × S) ≃ (Fin (k + 2) → S) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => S))
  rw [← e.sum_comp (fun w => R.fddMass x (fun i => (V i : ℝ)) w * H w),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have hv' : (fun i => (V i : ℝ)) = Fin.snoc (fun i => (v i : ℝ)) (u : ℝ) := by
    funext i
    induction i using Fin.lastCases with
    | cast i => simp only [V, Fin.snoc_castSucc]
    | last => simp only [V, Fin.snoc_last]
  have he (z : Fin (k + 1) → S) (y : S) : e (z, y) = Fin.snoc z y := rfl
  simp only [he, hv', fddMass_snoc, H, G, Set.indicator, Set.mem_preimage,
    Fin.init_snoc, Fin.snoc_last]
  by_cases hz : z ∈ A
  · simp only [ite_eq_left hz, C, FinChain.expect_apply, semigroupChain, s]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · simp [hz]

end Rhone.MarkovChain.RateChain
