/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCardsMoments
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Near-optimal effect frequencies and the stationary house-of-cards atom -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Filter Finset
open scoped Topology

def inverseEffectSecondMoment {A : Type*} [Fintype A] (ν a : A → ℝ) : ℝ :=
  ∑ i, ν i / (a i)^2

theorem optimumMass_inverseEffectSecondMoment_bounds {A : Type*} [Fintype A]
    (ν a : A → ℝ) (S u : ℝ) (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1)
    (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hu : 0 ≤ u) :
    1 - u - 2 * S * (u * inverseEffectSecondMoment ν a) ≤ optimumMass ν a S u ∧
      optimumMass ν a S u ≤ 1 - 2 * S * (u * inverseEffectSecondMoment ν a) := by
  have h (i : A) :
      2 * S * (ν i / (a i)^2) ≤ ν i / (1 - Real.exp (-(a i)^2 / (2 * S))) ∧
      ν i / (1 - Real.exp (-(a i)^2 / (2 * S))) ≤
        ν i + 2 * S * (ν i / (a i)^2) := by
    have hi := selection_cost_ratio_bounds (a i) S hS (ha i)
    have hνi : 0 ≤ ν i / (a i)^2 := div_nonneg (hν₀ i) (sq_nonneg _)
    have hs : ν i / (1 - Real.exp (-(a i)^2 / (2 * S))) =
        ((a i)^2 / (1 - Real.exp (-(a i)^2 / (2 * S)))) * (ν i / (a i)^2) := by
      have hd : 1 - Real.exp (-(a i)^2 / (2 * S)) ≠ 0 := sub_ne_zero.mpr (ne_of_gt
        (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos
          (sq_pos_of_ne_zero (ha i))) (by positivity))))
      field_simp [hd, ha i]
    rw [hs]
    refine ⟨mul_le_mul_of_nonneg_right hi.1 hνi, ?_⟩
    have he : ((2 * S + (a i)^2) * (ν i / (a i)^2)) = ν i + 2 * S * (ν i / (a i)^2) := by
      field_simp [ha i]
      ring
    simpa only [he] using mul_le_mul_of_nonneg_right hi.2 hνi
  have hlo := sum_le_sum fun i (_ : i ∈ univ) => (h i).1
  have hhi := sum_le_sum fun i (_ : i ∈ univ) => (h i).2
  rw [← mul_sum, ← inverseEffectSecondMoment] at hlo
  rw [sum_add_distrib, ← mul_sum, hν, ← inverseEffectSecondMoment] at hhi
  unfold optimumMass
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hhi hu]
  · nlinarith [mul_le_mul_of_nonneg_left hlo hu]

theorem tendsto_optimumMass_of_scaled_inverseEffectSecondMoment
    {A : ℕ → Type*} [∀ n, Fintype (A n)] (ν a : ∀ n, A n → ℝ)
    (S : ℝ) (hS : 0 < S) (u : ℕ → ℝ)
    (hν₀ : ∀ n i, 0 ≤ ν n i) (hν : ∀ n, ∑ i, ν n i = 1)
    (ha : ∀ n i, a n i ≠ 0) (hu : ∀ n, 0 ≤ u n)
    (hulim : Tendsto u atTop (𝓝 0))
    {L : ℝ} (hscaled : Tendsto (fun n => u n * inverseEffectSecondMoment (ν n) (a n))
      atTop (𝓝 L)) :
    Tendsto (fun n => optimumMass (ν n) (a n) S (u n)) atTop (𝓝 (1 - 2 * S * L)) := by
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hhi := hone.sub (hscaled.const_mul (2 * S))
  have hlo := (hone.sub hulim).sub (hscaled.const_mul (2 * S))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => 1 - u n - 2 * S * (u n * inverseEffectSecondMoment (ν n) (a n)))
      atTop (𝓝 (1 - 2 * S * L)) by simpa only [sub_zero] using hlo) hhi
  · exact fun n => (optimumMass_inverseEffectSecondMoment_bounds
      (ν n) (a n) S (u n) (hν₀ n) (hν n) hS (ha n) (hu n)).1
  · exact fun n => (optimumMass_inverseEffectSecondMoment_bounds
      (ν n) (a n) S (u n) (hν₀ n) (hν n) hS (ha n) (hu n)).2

theorem stationary_eq_equilibrium_of_optimum_pos {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ) (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hu : u < 1)
    (p : Option A → ℝ) (hp : ∑ i, p i = 1) (hp₀ : ∀ i, 0 ≤ p i)
    (hpnone : 0 < p none) (hstat : mutationSelection ν a S u p = p) :
    p = equilibrium ν a S u := by
  let m := ∑ i, p i * fitness a S i
  have hmpos : 0 < m := by
    unfold m
    rw [Fintype.sum_option, fitness, mul_one]
    apply add_pos_of_pos_of_nonneg hpnone
    exact sum_nonneg fun i _ => mul_nonneg (hp₀ _) (Real.exp_nonneg _)
  have hm0 := ne_of_gt hmpos
  have hstep (j : Option A) :
      p j = (1 - u) * (p j * fitness a S j / m) + u * redraw ν j := by
    nth_rw 1 [← congrFun hstat j]
    unfold mutationSelection
    change (∑ i, p i * fitness a S i / m *
      Rhone.Dynamics.MutationModels.pimTransition u (redraw ν) i j) = _
    simp only [Rhone.Dynamics.MutationModels.pimTransition, mul_add, sum_add_distrib]
    have hsum : (∑ i, p i * fitness a S i / m) = 1 := by rw [← sum_div]; exact div_self hm0
    rw [← sum_mul, hsum, one_mul]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have hm : m = 1 - u := by
    have h := hstep none
    change p none = (1 - u) * (p none * 1 / m) + u * 0 at h
    have hdiv : p none = ((1 - u) * p none) / m := by simpa [mul_div_assoc] using h
    have hc := (eq_div_iff hm0).1 hdiv
    exact mul_left_cancel₀ (ne_of_gt hpnone) (by nlinarith)
  have hsome (i : A) : p (some i) = equilibrium ν a S u (some i) := by
    have h := hstep (some i)
    rw [hm] at h
    have hu0 := ne_of_gt (sub_pos.mpr hu)
    have hcancel (r : ℝ) : (1 - u) * (r / (1 - u)) = r := by field_simp
    rw [hcancel] at h
    change p (some i) = p (some i) * Real.exp (-(a i)^2 / (2 * S)) + u * ν i at h
    change p (some i) = u * ν i / (1 - Real.exp (-(a i)^2 / (2 * S)))
    apply (eq_div_iff ?_).2
    · nlinarith
    · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (ha i))) (by positivity))).ne'
  funext j
  cases j with
  | some i => exact hsome i
  | none =>
    have he := equilibrium_total ν a S u
    rw [Fintype.sum_option] at hp he
    simp_rw [hsome] at hp
    linarith

theorem exists_stationary_optimum_pos_iff {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ) (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1)
    (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    (∃ p : Option A → ℝ, (∑ i, p i = 1) ∧ (∀ i, 0 ≤ p i) ∧ 0 < p none ∧
      mutationSelection ν a S u p = p) ↔ 0 < optimumMass ν a S u := by
  constructor
  · rintro ⟨p, hp, hp₀, hpos, hstat⟩
    rw [stationary_eq_equilibrium_of_optimum_pos ν a S u hS ha hu₁ p hp hp₀ hpos hstat] at hpos
    exact hpos
  · intro hm
    exact ⟨equilibrium ν a S u, equilibrium_total ν a S u,
      equilibrium_nonneg ν a S u hν₀ hS ha hu₀ hm.le, hm,
      equilibrium_stationary ν a S u hν hS ha hu₁⟩

theorem eventually_exists_stationary_optimum_pos_iff_of_tendsto
    {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    (ν a : ∀ n, A n → ℝ) (S : ℝ) (hS : 0 < S) (u : ℕ → ℝ)
    (hν₀ : ∀ n i, 0 ≤ ν n i) (hν : ∀ n, ∑ i, ν n i = 1)
    (ha : ∀ n i, a n i ≠ 0) (hu₀ : ∀ n, 0 ≤ u n)
    (hu₁ : ∀ᶠ n in atTop, u n < 1)
    {L : ℝ} (hL : L ≠ 0)
    (hlim : Tendsto (fun n => optimumMass (ν n) (a n) S (u n)) atTop (𝓝 L)) :
    ∀ᶠ n in atTop,
      (∃ p : Option (A n) → ℝ, (∑ i, p i = 1) ∧ (∀ i, 0 ≤ p i) ∧ 0 < p none ∧
        mutationSelection (ν n) (a n) S (u n) p = p) ↔ 0 < L := by
  rcases hL.lt_or_gt with hneg | hpos
  · filter_upwards [hu₁, hlim.eventually_lt_const hneg] with n hn hmass
    rw [exists_stationary_optimum_pos_iff (ν n) (a n) S (u n) (hν₀ n) (hν n) hS (ha n) (hu₀ n) hn]
    exact iff_of_false (not_lt_of_gt hmass) (not_lt_of_gt hneg)
  · filter_upwards [hu₁, hlim.eventually_const_lt hpos] with n hn hmass
    rw [exists_stationary_optimum_pos_iff (ν n) (a n) S (u n) (hν₀ n) (hν n) hS (ha n) (hu₀ n) hn]
    exact iff_of_true hmass hpos

theorem eventually_optimumMass_neg_of_scaled_inverseEffectSecondMoment_atTop
    {A : ℕ → Type*} [∀ n, Fintype (A n)] (ν a : ∀ n, A n → ℝ)
    (S : ℝ) (hS : 0 < S) (u : ℕ → ℝ)
    (hν₀ : ∀ n i, 0 ≤ ν n i) (hν : ∀ n, ∑ i, ν n i = 1)
    (ha : ∀ n i, a n i ≠ 0) (hu : ∀ n, 0 ≤ u n)
    (hscaled : Tendsto (fun n => u n * inverseEffectSecondMoment (ν n) (a n)) atTop atTop) :
    ∀ᶠ n in atTop, optimumMass (ν n) (a n) S (u n) < 0 := by
  have hS' : 0 < 2 * S := by positivity
  have hlim := hscaled.const_mul_atTop hS'
  filter_upwards [(tendsto_atTop.1 hlim (2 : ℝ))] with n hn
  have h := (optimumMass_inverseEffectSecondMoment_bounds (ν n) (a n) S (u n)
    (hν₀ n) (hν n) hS (ha n) (hu n)).2
  linarith

end Rhone.MarkovChain.HouseOfCards
