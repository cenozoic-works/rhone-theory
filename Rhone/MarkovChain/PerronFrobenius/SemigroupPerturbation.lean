/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Semigroup
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Finite semigroup perturbation by an omitted jump mechanism -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset Matrix Set

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private theorem RateChain.abs_Q_sum_mul_le_rate (B : RateChain S)
    (a : S) (f : S → ℝ) (h₀ : ∀ b, 0 ≤ f b) (h₁ : ∀ b, f b ≤ 1) :
    |∑ b, B.Q a b * f b| ≤ B.rate a := by
  classical
  have he : (∑ b, B.Q a b * f b) = ∑ b ∈ univ.erase a, B.Q a b * (f b - f a) := by
    have hzero : (∑ b, B.Q a b * (f b - f a)) = ∑ b, B.Q a b * f b := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, B.row_sum, zero_mul, sub_zero]
    rw [← hzero, ← add_sum_erase univ _ (mem_univ a)]
    simp
  rw [he, B.rate_eq_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  have h : 0 ≤ B.Q a b := B.off_diag_nonneg a b (ne_of_mem_erase hb).symm
  rw [abs_mul, abs_of_nonneg h]
  have hbnd : |f b - f a| ≤ 1 := abs_le.mpr ⟨by linarith [h₀ b, h₁ a], by linarith [h₁ b, h₀ a]⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hbnd h

/-- Source: ethier_kurtz1986, ch. 1, sec. 2. -/
theorem RateChain.abs_semigroup_sub_le_of_add (A C B : RateChain S)
    (hQ : A.Q = C.Q + B.Q) {ε t : ℝ} (hε : ∀ a, B.rate a ≤ ε) (ht : 0 ≤ t)
    (x y : S) : |A.semigroup t x y - C.semigroup t x y| ≤ ε * t := by
  let f (s : ℝ) := (A.semigroup s * C.semigroup (t - s)) x y
  let f' (s : ℝ) := (A.semigroup s * (B.Q * C.semigroup (t - s))) x y
  have hd (s : ℝ) : HasDerivAt f (f' s) s := by
    have hsum := HasDerivAt.fun_sum (u := univ) fun z _ =>
      (A.hasDerivAt_semigroup s x z).mul
        ((C.hasDerivAt_semigroup' (t - s) z y).comp s
          ((hasDerivAt_const s t).sub (hasDerivAt_id s)))
    simp only [zero_sub, mul_neg, mul_one, ← sub_eq_add_neg] at hsum
    have he : (∑ z, ((A.semigroup s * A.Q) x z * C.semigroup (t - s) z y -
      A.semigroup s x z * (C.Q * C.semigroup (t - s)) z y)) = f' s := by
      rw [sum_sub_distrib]
      change ((A.semigroup s * A.Q) * C.semigroup (t - s)) x y -
        (A.semigroup s * (C.Q * C.semigroup (t - s))) x y = _
      simp only [hQ, Matrix.mul_add, add_mul, Matrix.add_apply]
      rw [Matrix.mul_assoc (A.semigroup s) C.Q, add_sub_cancel_left, Matrix.mul_assoc]
    change HasDerivAt f (∑ z, ((A.semigroup s * A.Q) x z * C.semigroup (t - s) z y -
      A.semigroup s x z * (C.Q * C.semigroup (t - s)) z y)) s at hsum
    exact he ▸ hsum
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖f' s‖ ≤ ε := by
    have hnonneg := C.semigroup_nonneg (sub_nonneg.mpr hs.2)
    have hunit (v : S) : C.semigroup (t - s) v y ≤ 1 := by
      rw [← C.semigroup_row_sum (t - s) v]
      exact single_le_sum (fun i _ => hnonneg v i) (mem_univ y)
    rw [Real.norm_eq_abs]
    change |∑ z, A.semigroup s x z * (∑ v, B.Q z v * C.semigroup (t - s) v y)| ≤ ε
    calc
      _ ≤ ∑ z, |A.semigroup s x z * (∑ v, B.Q z v * C.semigroup (t - s) v y)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, A.semigroup s x z * ε := by
        apply sum_le_sum
        intro z _
        have hz := A.semigroup_nonneg hs.1 x z
        rw [abs_mul, abs_of_nonneg hz]
        exact mul_le_mul_of_nonneg_left
          ((B.abs_Q_sum_mul_le_rate z _ (fun v => hnonneg v y) hunit).trans (hε z)) hz
      _ = ε := by rw [← sum_mul, A.semigroup_row_sum, one_mul]
  have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simpa [f, A.semigroup_zero, C.semigroup_zero, Real.norm_eq_abs, abs_of_nonneg ht] using h

end Rhone.MarkovChain
