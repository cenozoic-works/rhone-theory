/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.PositiveAtomAttraction
public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1

/-! # Uniform deterministic attraction away from the optimum-free face -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem frequency_l1_le_twice_ratio_l1 (p q : Option A → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hq₀ : ∀ j, 0 ≤ q j)
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1) (hpp : 0 < p none) (hqp : 0 < q none) :
    finiteArrayL1 p q ≤ 2 * finiteArrayL1 (optimumRatio p) (optimumRatio q) := by
  let P (j : Option A) := p j / p none
  let Q (j : Option A) := q j / q none
  have hP (j : Option A) : p none * P j = p j := by dsimp [P]; field_simp [hpp.ne']
  have hQ (j : Option A) : q none * Q j = q j := by dsimp [Q]; field_simp [hqp.ne']
  have hsP : ∑ j, P j = 1 / p none := by unfold P; rw [← sum_div, hp]
  have hsQ : ∑ j, Q j = 1 / q none := by unfold Q; rw [← sum_div, hq]
  have hpone : p none ≤ 1 := by
    rw [← hp]
    exact single_le_sum (fun j _ => hp₀ j) (mem_univ none)
  let e := finiteArrayL1 P Q
  have he : |∑ j, (P j - Q j)| ≤ e := Finset.abs_sum_le_sum_abs _ _
  have hdiff : |p none - q none| * (1 / q none) ≤ p none * e := by
    have h : p none * (∑ j, (P j - Q j)) = (q none - p none) / q none := by
      rw [sum_sub_distrib, hsP, hsQ]
      field_simp [hpp.ne', hqp.ne']
    have hab := congrArg abs h
    rw [abs_mul, abs_of_pos hpp, abs_div, abs_of_pos hqp, abs_sub_comm (q none)] at hab
    rw [mul_one_div, ← hab]
    exact mul_le_mul_of_nonneg_left he hpp.le
  have hcoord (j : Option A) :
      |p j - q j| ≤ p none * |P j - Q j| + |p none - q none| * Q j := by
    rw [← hP j, ← hQ j, show p none * P j - q none * Q j =
      p none * (P j - Q j) + (p none - q none) * Q j by ring]
    have h := abs_add_le (p none * (P j - Q j)) ((p none - q none) * Q j)
    rwa [abs_mul, abs_mul, abs_of_pos hpp, abs_of_nonneg (div_nonneg (hq₀ j) hqp.le)] at h
  have hE : e = finiteArrayL1 (optimumRatio p) (optimumRatio q) := by
    unfold e finiteArrayL1
    rw [Fintype.sum_option]
    simp [P, Q, optimumRatio, hpp.ne', hqp.ne']
  calc
    finiteArrayL1 p q ≤ ∑ j, (p none * |P j - Q j| + |p none - q none| * Q j) :=
      sum_le_sum fun j _ => hcoord j
    _ = p none * e + |p none - q none| * (1 / q none) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsQ]
      rfl
    _ ≤ p none * e + p none * e := add_le_add le_rfl hdiff
    _ ≤ 2 * e := by
      have hep : 0 ≤ e := sum_nonneg fun _ _ => abs_nonneg _
      linarith [mul_le_mul_of_nonneg_right hpone hep]
    _ = _ := by rw [hE]

variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "D" => mutationSelection ν a S u

include hν₀ hν hu₀ hu₁ in
private theorem full_iterate_prob (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j)
    (hp : ∑ j, p j = 1) (t : ℕ) :
    (∀ j, 0 ≤ (D^[t]) p j) ∧ ∑ j, (D^[t]) p j = 1 := by
  induction t with
  | zero => exact ⟨hp₀, hp⟩
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁ ih.1 ih.2

include hν₀ hν hu₀ hu₁ in
private theorem full_iterate_optimum_pos (hu : u < 1) (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j)
    (hp : ∑ j, p j = 1) (hpp : 0 < p none) (t : ℕ) :
    0 < (D^[t]) p none := by
  induction t with
  | zero => exact hpp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h := full_iterate_prob ν a S u hν₀ hν hu₀ hu₁ p hp₀ hp t
    exact mutationSelection_optimum_pos ν a S u hu _ h.1 h.2 ih

include hν in
theorem exists_full_iterate_l1_bound_of_optimum_pos
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u) (ε : ℝ) (hε : 0 < ε) :
    ∃ B θ : ℝ, 0 ≤ B ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (p : Option A → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j = 1) → ε ≤ p none →
        ∀ t : ℕ, finiteArrayL1 ((D^[t]) p) (equilibrium ν a S u) ≤ B * θ ^ t := by
  classical
  have hν₀ (i : A) : 0 ≤ ν i := (hνpos i).le
  have hu₀ := hu.le
  have hu₁ := hu'.le
  let q := equilibrium ν a S u
  let s := optimumRatio q
  have hq₀ := equilibrium_nonneg ν a S u (fun i => (hνpos i).le) hS ha hu.le hα.le
  have hq := equilibrium_total ν a S u
  have hs (i : A) : 0 < s i := div_pos (equilibrium_some_pos ν a S u hS hu hνpos ha i) hα
  have hne : (univ : Finset A).Nonempty := by
    by_contra hempty
    have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [he, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, _, hi⟩ := exists_min_image univ s hne
  obtain ⟨θ, hθ, hθ₁, hθB⟩ :=
    exists_optimumRatioLinear_contraction ν a S u hS hu hu' hν hνpos ha hα
  let M := ε⁻¹ / s i + 1
  have hM : 0 ≤ M := add_nonneg (div_nonneg (inv_nonneg.mpr hε.le) (hs i).le) (by norm_num)
  refine ⟨2 * M * ∑ j, s j, θ, mul_nonneg (mul_nonneg (by norm_num) hM)
    (sum_nonneg fun j _ => (hs j).le), hθ, hθ₁, ?_⟩
  intro p hp₀ hp hfloor t
  have hpnone := hε.trans_le hfloor
  have hδ (n : ℕ) (j : A) : |optimumRatio ((D^[n]) p) j - s j| ≤ (M * θ ^ n) * s j := by
    induction n generalizing j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      have hle : p (some j) ≤ 1 := by
        rw [← hp]
        exact single_le_sum (fun k _ => hp₀ k) (mem_univ (some j))
      have hrat : optimumRatio p j ≤ ε⁻¹ := by
        unfold optimumRatio
        simpa [one_div] using div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1) hle hε hfloor
      have hratio₀ : 0 ≤ optimumRatio p j := div_nonneg (hp₀ _) hpnone.le
      have hweight : ε⁻¹ ≤ (ε⁻¹ / s i) * s j := calc
        _ = (ε⁻¹ / s i) * s i := (div_mul_cancel₀ _ (hs i).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hi j (mem_univ j))
          (div_nonneg (inv_nonneg.mpr hε.le) (hs i).le)
      rw [abs_le]
      dsimp [M]
      constructor <;> nlinarith [(hs j).le]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hprob := full_iterate_prob ν a S u hν₀ hν hu₀ hu₁ p hp₀ hp n
      have hpos := full_iterate_optimum_pos ν a S u hν₀ hν hu₀ hu₁ hu' p hp₀ hp hpnone n
      rw [mutationSelection_optimumRatio ν a S u hu' _ hprob.1 hprob.2 hpos]
      have hf := mutationSelection_optimumRatio ν a S u hu' q hq₀ hq hα j
      dsimp [q] at hf
      rw [equilibrium_stationary ν a S u hν hS ha hu'] at hf
      change s j = optimumRatioLinear ν a S u s j + _ at hf
      have hcancel : optimumRatioLinear ν a S u (optimumRatio ((D^[n]) p)) j +
          u * ν j / (1 - u) - s j =
          optimumRatioLinear ν a S u (optimumRatio ((D^[n]) p)) j -
            optimumRatioLinear ν a S u s j := by
        rw [hf]
        ring
      rw [hcancel]
      calc
        _ ≤ (M * θ ^ n) * optimumRatioLinear ν a S u s j :=
          optimumRatioLinear_abs_sub_le ν a S u hν₀ hu₀ hu' _ _ _ _ ih j
        _ ≤ (M * θ ^ n) * (θ * s j) :=
          mul_le_mul_of_nonneg_left (hθB j) (mul_nonneg hM (pow_nonneg hθ _))
        _ = _ := by rw [pow_succ]; ring
  have hpt := full_iterate_prob ν a S u hν₀ hν hu₀ hu₁ p hp₀ hp t
  have hpnt := full_iterate_optimum_pos ν a S u hν₀ hν hu₀ hu₁ hu' p hp₀ hp hpnone t
  apply (frequency_l1_le_twice_ratio_l1 _ _ hpt.1 hq₀ hpt.2 hq hpnt hα).trans
  calc
    _ ≤ 2 * ∑ j, (M * θ ^ t) * s j :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hδ t j) (by norm_num)
    _ = _ := by rw [← mul_sum]; ring

end Rhone.MarkovChain.HouseOfCards
