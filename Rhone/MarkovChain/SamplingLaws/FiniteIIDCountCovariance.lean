/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCount

/-! # A one-coordinate comparison gives a count covariance lower bound -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Function

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z]

omit [Fintype Z] in
def drawCount (a : Z) (y : I → Z) : ℝ := ∑ i, if y i = a then 1 else 0

omit [DecidableEq Z] in
theorem iidExpect_sub (q : Z → ℝ) (f g : (I → Z) → ℝ) :
    iidExpect q (fun y => f y - g y) = iidExpect q f - iidExpect q g := by
  unfold iidExpect
  simp_rw [mul_sub, sum_sub_distrib]

omit [DecidableEq Z] in
theorem iidExpect_add (q : Z → ℝ) (f g : (I → Z) → ℝ) :
    iidExpect q (fun y => f y + g y) = iidExpect q f + iidExpect q g := by
  unfold iidExpect
  simp_rw [mul_add, sum_add_distrib]

theorem iidExpect_atom_indicator (q : Z → ℝ) (hq : ∑ z, q z = 1) (a : Z) (i : I) :
    iidExpect q (fun y => if y i = a then (1 : ℝ) else 0) = q a := by
  simpa only [mul_one, iidExpect_const q hq 1] using
    iidExpect_indicator_eq_tagged_update q hq i a (fun _ => 1)

theorem iidExpect_drawCount (q : Z → ℝ) (hq : ∑ z, q z = 1) (a : Z) :
    iidExpect q (drawCount (I := I) a) = (Fintype.card I : ℝ) * q a := by
  unfold drawCount
  rw [iidExpect_sum]
  simp only [iidExpect_atom_indicator q hq, sum_const, card_univ, nsmul_eq_mul]

theorem iidExpect_drawCount_covariance_ge (q : Z → ℝ) (hq₀ : ∀ z, 0 ≤ q z)
    (hq : ∑ z, q z = 1) (a : Z) (F : (I → Z) → ℝ) (δ : ℝ)
    (hinc : ∀ y i, δ * (1 - (if y i = a then (1 : ℝ) else 0)) ≤
      F (Function.update y i a) - F y) :
    δ * ((Fintype.card I : ℝ) * q a * (1 - q a)) ≤
      iidExpect q (fun y => (F y - iidExpect q F) *
        (drawCount a y - (Fintype.card I : ℝ) * q a)) := by
  let n := (Fintype.card I : ℝ)
  let μ := iidExpect q F
  let p := q a
  let K := drawCount (I := I) a
  let J (i : I) (y : I → Z) : ℝ := if y i = a then 1 else 0
  have hsingle (i : I) : δ * (p * (1 - p)) ≤
      iidExpect q (fun y => (J i y - p) * F y) := by
    have h := iidExpect_mono q hq₀ _ _ (fun y => hinc y i)
    change iidExpect q (fun y => δ * (1 - J i y)) ≤
      iidExpect q (fun y => F (Function.update y i a) - F y) at h
    rw [iidExpect_const_mul, iidExpect_sub, iidExpect_const q hq,
      iidExpect_sub, iidExpect_atom_indicator q hq] at h
    change δ * (1 - p) ≤ _ - μ at h
    have he (y : I → Z) : (J i y - p) * F y = J i y * F y - p * F y := sub_mul ..
    simp_rw [he]
    rw [iidExpect_sub, iidExpect_const_mul]
    have ht := iidExpect_indicator_eq_tagged_update q hq i a F
    change iidExpect q (fun y => J i y * F y) = p *
      iidExpect q (fun y => F (Function.update y i a)) at ht
    rw [ht]
    nlinarith [mul_le_mul_of_nonneg_left h (hq₀ a)]
  have hsum (y : I → Z) : (∑ i, (J i y - p) * F y) = (K y - n*p) * F y := by
    rw [← sum_mul, sum_sub_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rfl
  have hraw : δ * (n * p * (1-p)) ≤ iidExpect q (fun y => (K y - n*p) * F y) := calc
    _ = ∑ _i : I, δ * (p * (1-p)) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      unfold n
      ring
    _ ≤ ∑ i : I, iidExpect q (fun y => (J i y - p) * F y) :=
      sum_le_sum fun i _ => hsingle i
    _ = _ := by rw [← iidExpect_sum]; simp_rw [hsum]
  have hK : iidExpect q (fun y => K y - n*p) = 0 := by
    rw [iidExpect_sub, iidExpect_const q hq, iidExpect_drawCount q hq]
    exact sub_self _
  have hcenter (y : I → Z) : (F y - μ) * (K y - n*p) =
      (K y - n*p) * F y - μ * (K y - n*p) := by ring
  change δ * (n*p*(1-p)) ≤ iidExpect q (fun y => (F y - μ) * (K y - n*p))
  simp_rw [hcenter]
  rw [iidExpect_sub, iidExpect_const_mul, hK, mul_zero, sub_zero]
  exact hraw

end Rhone.MarkovChain
