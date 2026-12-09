/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryLoss
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryTracking
public import Rhone.MarkovChain.HouseOfCards.PositiveAtomIteration
public import Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError
public import Rhone.MarkovChain.JumpProcesses.FiniteStationaryIterationTracking

/-! # Large-census concentration of the live quasi-stationary law -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

private abbrev FullFrequency (A : Type*) [Fintype A] :=
  {p : Option A → ℝ // (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

private def liftedUpdate (p : FullFrequency A) : FullFrequency A :=
  ⟨mutationSelection ν a S u p.val, mutationSelection_prob ν a S u p.val hν₀ hν hu₀ hu₁
    p.property.1 p.property.2⟩

local notation "D" => liftedUpdate ν a S u hν₀ hν hu₀ hu₁

private theorem liftedUpdate_iterate_val (t : ℕ) (p : FullFrequency A) :
    (((D^[t]) p)).val = ((mutationSelection ν a S u)^[t]) p.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    change mutationSelection ν a S u (((D^[t]) p).val) = _
    rw [ih]

include hν₀ hν hu₀ hu₁ in
private theorem fullUpdate_lipschitz (hS : 0 < S) (b : ℝ) (hb : 0 < b)
    (hfitness : ∀ i, b ≤ fitness a S i) (p q : Option A → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hq₀ : ∀ j, 0 ≤ q j) (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1) :
    finiteArrayL1 (mutationSelection ν a S u p) (mutationSelection ν a S u q) ≤
      (2 / b) * finiteArrayL1 p q := by
  let R := Dynamics.MutationModels.pimTransition u (redraw ν)
  let G : Matrix (Option A) (Option A) ℝ := fun i j => fitness a S i * R i j
  have hn (j : Option A) : 0 ≤ redraw ν j := by cases j with
    | none => exact le_rfl
    | some i => exact hν₀ i
  have hs : ∑ j, redraw ν j = 1 := by simpa [Fintype.sum_option, redraw] using hν
  have hR := Dynamics.MutationModels.pim_markov u (redraw ν) hn hs hu₀ hu₁
  have hG (i j : Option A) : 0 ≤ G i j := mul_nonneg (fitness_pos a S i).le (hR.1 i j)
  have hrow (i : Option A) : ∑ j, G i j = fitness a S i := by
    change (∑ j, fitness a S i * R i j) = _
    rw [← mul_sum, hR.2 i, mul_one]
  have he (v : Option A → ℝ) : mutationSelection ν a S u v = normalizedPositiveMatrixStep G v := by
    funext j
    have hden : (∑ k, ∑ i, v i * G i k) = ∑ i, v i * fitness a S i := by
      rw [sum_comm]
      simp only [← mul_sum, hrow]
    unfold mutationSelection normalizedPositiveMatrixStep
    rw [hden, sum_div]
    apply sum_congr rfl
    intro i _
    change (v i * fitness a S i / (∑ k, v k * fitness a S k)) * R i j =
      (v i * (fitness a S i * R i j)) / (∑ k, v k * fitness a S k)
    ring
  rw [he, he]
  exact normalizedMatrixStep_l1_le G hG b hb
    (fun i => (hrow i).symm ▸ hfitness i) (fun i => (hrow i).symm ▸ fitness_le_one a S hS i)
    p q hp₀ hq₀ hp hq

omit [DecidableEq A] in
private theorem fullFrequency_l1_le_two (p q : FullFrequency A) :
    finiteArrayL1 p.val q.val ≤ 2 := by
  unfold finiteArrayL1
  calc
    _ ≤ ∑ j, (p.val j + q.val j) := sum_le_sum fun j _ => by
      rw [abs_le]
      constructor <;> linarith [p.property.1 j, q.property.1 j]
    _ = _ := by rw [sum_add_distrib, p.property.2, q.property.2]; norm_num

variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁

private def fullCensusFrequency (x : CensusRoster N A) : FullFrequency A :=
  ⟨censusFrequency x, censusFrequency_nonneg x, censusFrequency_sum hN x⟩

theorem census_quasiStationary_l1_tracking_le (hS : 0 < S) (b : ℝ) (hb : 0 < b)
    (hfitness : ∀ i, b ≤ fitness a S i) {r : ℝ} {π : LiveCensus N A → ℝ}
    (hπ : IsPositiveMatrixEigenlaw (K) r π)
    (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1)
    (ε : ℝ) (hgap : 0 < 1 - ((1 - u) / b) * ε) (t : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hclose : ∀ f : Option A → ℝ, (∀ j, 0 ≤ f j) → (∑ j, f j = 1) → ε ≤ f none →
      finiteArrayL1 (((mutationSelection ν a S u)^[t]) f) p ≤ B) :
    r ^ t * (∑ x : LiveCensus N A, π x * finiteArrayL1 (censusFrequency x.val) p) ≤
      (Fintype.card (Option A) : ℝ) * Real.sqrt (1 / (4 * (N : ℝ))) *
        (∑ j ∈ range t, (2 / b) ^ j) + B + 2 * ((1 - r) / (1 - ((1 - u) / b) * ε) ^ N) := by
  classical
  let F := fullCensusFrequency (A := A) hN
  let q : FullFrequency A := ⟨p, hp₀, hp⟩
  let d (x y : FullFrequency A) := finiteArrayL1 x.val y.val
  let η := (Fintype.card (Option A) : ℝ) * Real.sqrt (1 / (4 * (N : ℝ)))
  let E := η * ∑ j ∈ range t, (2 / b) ^ j
  let g (x : CensusRoster N A) := d (F x) q
  have hη (x : CensusRoster N A) : (C).expect (fun y => d (F y) (D (F x))) x ≤ η := by
    simpa only [d, F, η, fullCensusFrequency, liftedUpdate, finiteArrayL1, card_univ] using
      censusFrequency_expect_sum_abs_le ν a S u hN hν₀ hν hu₀ hu₁ x univ
  have hpoint (x : CensusRoster N A) :
      (C).expectN t g x ≤ E + (B + if censusFrequency x none ≤ ε then 2 else 0) := by
    have ht := FinChain.expectN_iteration_tracking_le (C) F D d
      (fun x => finiteArrayL1_self x.val) (fun x y z => finiteArrayL1_triangle x.val y.val z.val)
      (2 / b) η (by positivity)
      (fun x y => fullUpdate_lipschitz ν a S u hν₀ hν hu₀ hu₁ hS b hb hfitness x.val y.val
        x.property.1 y.property.1 x.property.2 y.property.2) hη t x
    let z := (D^[t]) (F x)
    have hdet : d z q ≤ B + if censusFrequency x none ≤ ε then 2 else 0 := by
      by_cases hl : censusFrequency x none ≤ ε
      · rw [ite_eq_left hl]
        exact (fullFrequency_l1_le_two z q).trans (by linarith)
      · rw [ite_eq_right hl, add_zero]
        change finiteArrayL1 z.val p ≤ B
        dsimp [z]
        rw [liftedUpdate_iterate_val]
        exact hclose (F x).val (F x).property.1 (F x).property.2 (le_of_not_ge hl)
    calc
      _ ≤ (C).expectN t (fun y =>
          d (F y) z + (B + if censusFrequency x none ≤ ε then 2 else 0)) x :=
        (C).expectN_mono t (fun y => (finiteArrayL1_triangle (F y).val z.val q.val).trans
          (add_le_add le_rfl hdet)) x
      _ ≤ _ := by
        let h := B + if censusFrequency x none ≤ ε then 2 else 0
        change (C).expectN t ((fun y => d (F y) z) + (fun _ => h)) x ≤ E + h
        rw [FinChain.expectN_add_fun, FinChain.expectN_const]
        exact add_le_add ht le_rfl
  have hnon (x : CensusRoster N A) : 0 ≤ g x := sum_nonneg fun _ _ => abs_nonneg _
  apply (census_quasiStationary_expectN_ge_alive ν a S u hN hν₀ hν hu₀ hu₁ hπ t g hnon).trans
  calc
    _ ≤ ∑ x : LiveCensus N A, π x * (E + (B + if censusFrequency x.val none ≤ ε then 2 else 0)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x.val) (hπ.2.1 x).le
    _ = E + B + 2 * ∑ x with censusFrequency x.val none ≤ ε, π x := by
      have hsplit : (∑ x : LiveCensus N A, π x *
          (if censusFrequency x.val none ≤ ε then 2 else 0)) =
          2 * ∑ x with censusFrequency x.val none ≤ ε, π x := by
        rw [mul_sum, sum_filter]
        exact sum_congr rfl fun x _ => by
          split_ifs <;> ring
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hπ.2.2.1, one_mul, hsplit]
      ring
    _ ≤ _ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (census_quasiStationary_low_frequency_le ν a S u hN hν₀ hν hu₀ hu₁
          b hb hfitness ε hgap hπ) (by norm_num))

end Rhone.MarkovChain.HouseOfCards
