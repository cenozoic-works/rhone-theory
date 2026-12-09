/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDCountCovariance
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Laplace comparisons under atom replacement in finite iid arrays -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Function

variable {Z : Type*} [Fintype Z]

private theorem iidExpect_cons {n : ℕ} (q : Z → ℝ) (f : (Fin (n + 1) → Z) → ℝ) :
    iidExpect q f = ∑ z, q z * iidExpect q (fun y => f (Fin.cons z y)) := by
  classical
  unfold iidExpect
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Z)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc, mul_sum]
  rfl

variable [DecidableEq Z]

theorem iidExpect_le_of_atom_mixture (q r : Z → ℝ) (a : Z) (c : ℝ)
    (hr₀ : ∀ z, 0 ≤ r z) (hr : ∑ z, r z = 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hqr : ∀ z, q z = c * r z + if z = a then 1 - c else 0)
    {n : ℕ} (f : (Fin n → Z) → ℝ)
    (hf : ∀ y i, f y ≤ f (Function.update y i a)) :
    iidExpect r f ≤ iidExpect q f := by
  induction n with
  | zero =>
    have hqsum : ∑ z, q z = 1 := by
      simp_rw [hqr, sum_add_distrib, ← mul_sum, hr, mul_one, sum_ite_eq', mem_univ, ite_true]
      ring
    have he : f = fun _ => f Fin.elim0 := funext fun y => congrArg f (Subsingleton.elim y _)
    rw [he, iidExpect_const r hr, iidExpect_const q hqsum]
  | succ n ih =>
    rw [iidExpect_cons, iidExpect_cons]
    let g (z : Z) := iidExpect r (fun y : Fin n → Z => f (Fin.cons z y))
    have hg (z : Z) : g z ≤ g a := by
      apply iidExpect_mono r hr₀
      intro y
      simpa only [Fin.update_cons_zero] using hf (Fin.cons z y) 0
    have hmean : ∑ z, r z * g z ≤ g a := calc
      _ ≤ ∑ z, r z * g a := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hg z) (hr₀ z)
      _ = _ := by rw [← sum_mul, hr, one_mul]
    change (∑ z, r z * g z) ≤ _
    calc
      _ = c * (∑ z, r z * g z) + (1 - c) * (∑ z, r z * g z) := by ring
      _ ≤ c * (∑ z, r z * g z) + (1 - c) * g a :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hc'))
      _ = ∑ z, q z * g z := by
        simp_rw [hqr, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, zero_mul]
        simp
      _ ≤ _ := by
        apply sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (by
          rw [hqr]
          split_ifs
          · exact add_nonneg (mul_nonneg hc (hr₀ z)) (sub_nonneg.mpr hc')
          · exact add_nonneg (mul_nonneg hc (hr₀ z)) le_rfl)
        apply ih
        intro y i
        rw [Fin.cons_update]
        exact hf (Fin.cons z y) i.succ

theorem iidExpect_exp_neg_ge_of_atom_slope (q : Z → ℝ)
    (hq₀ : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1) (a : Z)
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    {n : ℕ} (f : (Fin n → Z) → ℝ)
    (hf : ∀ y i, δ * (1 - (if y i = a then (1 : ℝ) else 0)) ≤
      f (Function.update y i a) - f y) :
    (Real.exp (t * δ * q a) * (1 - q a + q a * Real.exp (-(t * δ)))) ^ n *
        Real.exp (-(t * iidExpect q f)) ≤
      iidExpect q (fun y => Real.exp (-(t * f y))) := by
  let w (z : Z) := Real.exp (-(t * δ * (if z = a then (1 : ℝ) else 0)))
  let c := ∑ z, q z * w z
  let r (z : Z) := q z * w z / c
  let g (y : Fin n → Z) := f y - δ * drawCount a y
  have hc : 0 < c := by
    apply sum_pos'
    · intro z _
      exact mul_nonneg (hq₀ z) (Real.exp_pos _).le
    · by_contra! hnone
      have hqz (z : Z) : q z = 0 := by
        by_contra hh
        exact (not_lt_of_ge (hnone z (mem_univ _)))
          (mul_pos (lt_of_le_of_ne (hq₀ z) (Ne.symm hh)) (Real.exp_pos _))
      simp [hqz] at hq
  have hc' : c ≤ 1 := by
    rw [← hq]
    apply sum_le_sum
    intro z _
    apply mul_le_of_le_one_right (hq₀ z)
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg ht hδ) (by split_ifs <;> norm_num))
  have hceq : c = 1 - q a + q a * Real.exp (-(t * δ)) := by
    unfold c
    rw [← sum_erase_add _ _ (mem_univ a)]
    have hh : ∑ z ∈ univ.erase a, q z * w z = ∑ z ∈ univ.erase a, q z := by
      apply sum_congr rfl
      intro z hz
      simp [w, ne_of_mem_erase hz]
    rw [hh]
    have hhq := sum_erase_add univ q (mem_univ a)
    simp [w]
    linarith
  have hr₀ (z : Z) : 0 ≤ r z :=
    div_nonneg (mul_nonneg (hq₀ z) (Real.exp_pos _).le) hc.le
  have hr : ∑ z, r z = 1 := by
    unfold r
    rw [← sum_div, div_self hc.ne']
  have hmix (z : Z) : q z = c * r z + if z = a then 1 - c else 0 := by
    have hcr : c * r z = q z * w z := by unfold r; field_simp
    rw [hcr]
    by_cases hz : z = a
    · simp [hz, w, hceq]
      ring
    · simp [hz, w]
  have hg (y : Fin n → Z) (i : Fin n) : g y ≤ g (Function.update y i a) := by
    have hcount : drawCount a (Function.update y i a) =
        drawCount a y + (1 - (if y i = a then (1 : ℝ) else 0)) := by
      unfold drawCount
      rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
      have he : ∑ j ∈ univ.erase i, (if Function.update y i a j = a then (1 : ℝ) else 0) =
          ∑ j ∈ univ.erase i, (if y j = a then (1 : ℝ) else 0) :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [he]
      rw [← sum_erase_add _ _ (mem_univ i)]
      simp
    unfold g
    rw [hcount]
    linarith [hf y i]
  have hmean : iidExpect r g ≤ iidExpect q g :=
    iidExpect_le_of_atom_mixture q r a c hr₀ hr hc.le hc' hmix g hg
  have hJ : Real.exp (-(t * iidExpect r g)) ≤
      iidExpect r (fun y => Real.exp (-(t * g y))) := by
    have hpoint (y : Fin n → Z) :
        Real.exp (-(t * iidExpect r g)) * (1 + (-t * (g y - iidExpect r g))) ≤
          Real.exp (-(t * g y)) := by
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t * (g y - iidExpect r g)))
        (Real.exp_pos (-(t * iidExpect r g))).le
      rw [← Real.exp_add] at hh
      convert hh using 1 <;> ring_nf
    have hE := iidExpect_mono r hr₀ _ _ hpoint
    have hz : iidExpect r (fun y => g y - iidExpect r g) = 0 := by
      rw [iidExpect_sub, iidExpect_const r hr, sub_self]
    rw [iidExpect_const_mul, iidExpect_add, iidExpect_const r hr 1,
      iidExpect_const_mul r _ (-t), hz, mul_zero, add_zero, mul_one] at hE
    exact hE
  have hchange : iidExpect q (fun y => Real.exp (-(t * f y))) =
      c ^ n * iidExpect r (fun y => Real.exp (-(t * g y))) := by
    rw [← iidExpect_const_mul]
    unfold iidExpect
    apply sum_congr rfl
    intro y _
    have hw : (∏ i, w (y i)) = Real.exp (-(t * δ * drawCount a y)) := by
      unfold w drawCount
      rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]
    have hp : c ^ n * (∏ i, r (y i)) = (∏ i, q (y i)) * (∏ i, w (y i)) := by
      simp_rw [r, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hc.ne')]
    rw [← mul_assoc, mul_comm (∏ i, r (y i)) (c^n), hp, hw, mul_assoc, ← Real.exp_add]
    congr 2
    unfold g
    ring
  have hge : Real.exp (-(t * iidExpect q g)) ≤
      iidExpect r (fun y => Real.exp (-(t * g y))) := by
    apply le_trans _ hJ
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hmean ht))
  have hgmean : iidExpect q g = iidExpect q f - δ * ((n : ℝ) * q a) := by
    unfold g
    rw [iidExpect_sub, iidExpect_const_mul, iidExpect_drawCount q hq, Fintype.card_fin]
  rw [← hceq, hchange, mul_pow]
  calc
    _ = c ^ n * Real.exp (-(t * iidExpect q g)) := by
      rw [hgmean, ← Real.exp_nat_mul]
      have he : -(t * (iidExpect q f - δ * ((n : ℝ) * q a))) =
          (n : ℝ) * (t * δ * q a) + -(t * iidExpect q f) := by ring
      rw [he, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (pow_nonneg hc.le _)

end Rhone.MarkovChain
