/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCount

/-! # Simultaneous replacement on a finite set of independent tags -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {I Z : Type*} [DecidableEq I]

def taggedSetUpdate (T : Finset I) (w : Z) (y : I → Z) : I → Z :=
  fun i => if i ∈ T then w else y i

private theorem taggedSetUpdate_insert (T : Finset I) (i : I) (w : Z) (y : I → Z) :
    taggedSetUpdate (insert i T) w y = Function.update (taggedSetUpdate T w y) i w := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [taggedSetUpdate]
  · simp [taggedSetUpdate, hj, Function.update_of_ne]

private theorem taggedSetUpdate_update (T : Finset I) (i : I) (w : Z) (y : I → Z) :
    taggedSetUpdate T w (Function.update y i w) = taggedSetUpdate (insert i T) w y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [taggedSetUpdate]
  · simp [taggedSetUpdate, hj, Function.update_of_ne]

variable [Fintype I] [Fintype Z]

theorem iidExpect_mul_taggedSetUpdate (q a : Z → ℝ) (hq : ∑ z, q z = 1)
    (T : Finset I) (w : Z) (f : (I → Z) → ℝ) :
    iidExpect q (fun y => (∏ i ∈ T, a (y i)) * f (taggedSetUpdate T w y)) =
      (∑ z, q z * a z) ^ T.card * iidExpect q (fun y => f (taggedSetUpdate T w y)) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i T hi ih =>
    let g (y : I → Z) := (∏ j ∈ T, a (y j)) * f (taggedSetUpdate T w y)
    have hg (y : I → Z) : g (Function.update y i w) =
        (∏ j ∈ T, a (y j)) * f (taggedSetUpdate (insert i T) w y) := by
      dsimp [g]
      rw [taggedSetUpdate_update]
      congr 1
      exact prod_congr rfl fun j hj => by
        have hji : j ≠ i := by intro h; subst j; exact hi hj
        rw [Function.update_of_ne hji]
    have he := iidExpect_mul_tagged_update q a hq i w g
    have hleft (y : I → Z) : a (y i) * g (Function.update y i w) =
        (∏ j ∈ insert i T, a (y j)) * f (taggedSetUpdate (insert i T) w y) := by
      rw [hg, prod_insert hi, mul_assoc]
    simp_rw [hleft, hg] at he
    rw [he, card_insert_of_notMem hi, pow_succ']
    have hh := ih (fun y => f (Function.update y i w))
    simp_rw [← taggedSetUpdate_insert] at hh
    rw [hh, mul_assoc]

theorem iidExpect_indicator_eq_taggedSetUpdate [DecidableEq Z] (q : Z → ℝ)
    (hq : ∑ z, q z = 1) (T : Finset I) (w : Z) (f : (I → Z) → ℝ) :
    iidExpect q (fun y => (∏ i ∈ T, if y i = w then (1 : ℝ) else 0) * f y) =
      (q w) ^ T.card * iidExpect q (fun y => f (taggedSetUpdate T w y)) := by
  have hp (y : I → Z) :
      (∏ i ∈ T, if y i = w then (1 : ℝ) else 0) * f (taggedSetUpdate T w y) =
        (∏ i ∈ T, if y i = w then (1 : ℝ) else 0) * f y := by
    by_cases h : ∀ i ∈ T, y i = w
    · have hu : taggedSetUpdate T w y = y := by
        funext i
        by_cases hi : i ∈ T
        · simp [taggedSetUpdate, hi, h i hi]
        · simp [taggedSetUpdate, hi]
      rw [hu]
    · push Not at h
      obtain ⟨i, hi, hy⟩ := h
      rw [prod_eq_zero hi (ite_eq_right hy), zero_mul, zero_mul]
  have h := iidExpect_mul_taggedSetUpdate q (fun z => if z = w then 1 else 0) hq T w f
  simp only [hp, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  exact h

end Rhone.MarkovChain
