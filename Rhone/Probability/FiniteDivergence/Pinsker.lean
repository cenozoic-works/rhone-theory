/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.Gibbs
public import Rhone.Probability.FiniteDivergence.LeCam
public import Rhone.Probability.FiniteDivergence.DataProcessing
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Pinsker's inequality and the Bretagnolle-Huber inequality -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α : Type*} [Fintype α]

private theorem exp_tangent (c t : ℝ) : Real.exp c * (t - c + 1) ≤ Real.exp t := by
  have h := Real.add_one_le_exp (t - c)
  calc Real.exp c * (t - c + 1) ≤ Real.exp c * Real.exp (t - c) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos c).le
    _ = Real.exp t := by rw [← Real.exp_add]; congr 1; ring

theorem exp_neg_half_kl_le_bc (q p : FiniteLaw α) (hac : AbsCont q p) :
    Real.exp (-(kl q p) / 2) ≤ bc q p := by
  have hy : ∀ x, q.mass x * (Real.log (p.mass x / q.mass x) / 2)
      = -(q.mass x * Real.log (q.mass x / p.mass x)) / 2 := by
    intro x
    rw [← inv_div (q.mass x) (p.mass x), Real.log_inv]
    ring
  have hsum_y : ∑ x, q.mass x * (Real.log (p.mass x / q.mass x) / 2) = -(kl q p) / 2 := by
    rw [Finset.sum_congr rfl (fun x _ => hy x), ← Finset.sum_div, Finset.sum_neg_distrib]
    rfl
  set c : ℝ := -(kl q p) / 2 with hc
  have hterm : ∀ x, q.mass x * (Real.exp c * (Real.log (p.mass x / q.mass x) / 2 - c + 1))
      ≤ Real.sqrt (q.mass x * p.mass x) := by
    intro x
    have h1 : Real.exp c * (Real.log (p.mass x / q.mass x) / 2 - c + 1)
        ≤ Real.exp (Real.log (p.mass x / q.mass x) / 2) := exp_tangent c _
    rcases (q.nonneg x).lt_or_eq with hqpos | hq0
    · have hppos : 0 < p.mass x := by
        rcases (p.nonneg x).lt_or_eq with h | h
        · exact h
        · exact absurd (hac x h.symm) hqpos.ne'
      have hqne : q.mass x ≠ 0 := hqpos.ne'
      have hey : Real.exp (Real.log (p.mass x / q.mass x) / 2) = Real.sqrt (p.mass x / q.mass x) :=
          by
        rw [← Real.log_sqrt (div_nonneg hppos.le hqpos.le),
          Real.exp_log (Real.sqrt_pos.mpr (div_pos hppos hqpos))]
      have hmul : (q.mass x * q.mass x) * (p.mass x / q.mass x) = q.mass x * p.mass x := by
        rw [mul_assoc, mul_div_cancel₀ (p.mass x) hqne]
      have hsq : Real.sqrt (q.mass x * p.mass x) = q.mass x * Real.sqrt (p.mass x / q.mass x) := by
        rw [← hmul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hqpos.le]
      rw [hsq, ← hey]
      exact mul_le_mul_of_nonneg_left h1 hqpos.le
    · rw [← hq0, zero_mul]
      exact Real.sqrt_nonneg _
  have hsum : ∑ x, q.mass x * (Real.exp c * (Real.log (p.mass x / q.mass x) / 2 - c + 1))
      = Real.exp c := by
    have hexp : ∀ x, q.mass x * (Real.exp c * (Real.log (p.mass x / q.mass x) / 2 - c + 1))
        = Real.exp c * (q.mass x * (Real.log (p.mass x / q.mass x) / 2))
          + Real.exp c * (1 - c) * q.mass x := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_y, q.total]
    ring
  calc Real.exp c
      = ∑ x, q.mass x * (Real.exp c * (Real.log (p.mass x / q.mass x) / 2 - c + 1)) := hsum.symm
    _ ≤ ∑ x, Real.sqrt (q.mass x * p.mass x) := Finset.sum_le_sum (fun x _ => hterm x)
    _ = bc q p := rfl

/-- Source: tsybakov2009, ch. 2. -/
theorem bretagnolle_huber (q p : FiniteLaw α) (hac : AbsCont q p) :
    tv q p ≤ Real.sqrt (1 - Real.exp (-(kl q p))) := by
  have h1 := le_cam q p
  have h2 := exp_neg_half_kl_le_bc q p hac
  have h3 : Real.exp (-(kl q p)) ≤ bc q p ^ 2 := by
    have hsq : Real.exp (-(kl q p)) = Real.exp (-(kl q p) / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  calc tv q p ≤ Real.sqrt (1 - bc q p ^ 2) := h1
    _ ≤ Real.sqrt (1 - Real.exp (-(kl q p))) := Real.sqrt_le_sqrt (by linarith)

private theorem pinsker_G_hasDerivAt (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => Real.log y - (y - 1) * (5 * y + 1) / (2 * y * (y + 2)))
      ((y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2)) y := by
  have hy0 : y ≠ 0 := hy.ne'
  have hy2 : y + 2 ≠ 0 := (by linarith : (0 : ℝ) < y + 2).ne'
  have hD0 : 2 * y * (y + 2) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hy0) hy2
  have hN : HasDerivAt (fun y : ℝ => (y - 1) * (5 * y + 1))
      (1 * (5 * y + 1) + (y - 1) * (5 * 1)) y :=
    ((hasDerivAt_id' y).sub_const 1).fun_mul (((hasDerivAt_id' y).const_mul 5).add_const 1)
  have hD : HasDerivAt (fun y : ℝ => 2 * y * (y + 2)) (2 * 1 * (y + 2) + 2 * y * 1) y :=
    ((hasDerivAt_id' y).const_mul 2).fun_mul ((hasDerivAt_id' y).add_const 2)
  have hQ := hN.fun_div hD hD0
  have hL := Real.hasDerivAt_log hy0
  exact (hL.fun_sub hQ).congr_deriv (by field_simp; ring)

private theorem pinsker_log_lower (x : ℝ) (hx : 0 < x) :
    (x - 1) * (5 * x + 1) ≤ 2 * x * (x + 2) * Real.log x := by
  have hcont : ∀ s : Set ℝ, (∀ y ∈ s, 0 < y) →
      ContinuousOn (fun y : ℝ => Real.log y - (y - 1) * (5 * y + 1) / (2 * y * (y + 2))) s :=
    fun s hs y hy => (pinsker_G_hasDerivAt y (hs y hy)).continuousAt.continuousWithinAt
  have hG1 : Real.log 1 - (1 - 1) * (5 * 1 + 1) / (2 * 1 * (1 + 2)) = (0 : ℝ) := by
    rw [Real.log_one]; ring
  have hGx : 0 ≤ Real.log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) := by
    rcases le_total x 1 with hx1 | hx1
    · have hanti : AntitoneOn
          (fun y : ℝ => Real.log y - (y - 1) * (5 * y + 1) / (2 * y * (y + 2)))
          (Set.Ioc 0 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun y : ℝ => (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2))
          (convex_Ioc 0 1) (hcont _ (fun y hy => hy.1))
          (fun y hy => by
            rw [interior_Ioc] at hy
            exact (pinsker_G_hasDerivAt y hy.1).hasDerivWithinAt)
          (fun y hy => by
            rw [interior_Ioc] at hy
            have hy1 : y < 1 := hy.2
            have h1 : (y - 1) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (y - 1)]
            change (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2) ≤ 0
            exact div_nonpos_of_nonpos_of_nonneg h1 (by positivity))
      have h : Real.log 1 - (1 - 1) * (5 * 1 + 1) / (2 * 1 * (1 + 2))
          ≤ Real.log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) :=
        hanti ⟨hx, hx1⟩ ⟨one_pos, le_refl 1⟩ hx1
      linarith [hG1, h]
    · have hmono : MonotoneOn
          (fun y : ℝ => Real.log y - (y - 1) * (5 * y + 1) / (2 * y * (y + 2)))
          (Set.Ici 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun y : ℝ => (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2))
          (convex_Ici 1)
          (hcont _ (fun y hy => lt_of_lt_of_le one_pos (Set.mem_Ici.mp hy)))
          (fun y hy => by
            rw [interior_Ici] at hy
            have hy1 : 1 < y := Set.mem_Ioi.mp hy
            exact (pinsker_G_hasDerivAt y (lt_trans one_pos hy1)).hasDerivWithinAt)
          (fun y hy => by
            rw [interior_Ici] at hy
            have hy1 : 1 < y := Set.mem_Ioi.mp hy
            change 0 ≤ (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2)
            exact div_nonneg (pow_nonneg (by linarith) 3) (by positivity))
      have h : Real.log 1 - (1 - 1) * (5 * 1 + 1) / (2 * 1 * (1 + 2))
          ≤ Real.log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) :=
        hmono (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr hx1) hx1
      linarith [hG1, h]
  have hpos : 0 < 2 * x * (x + 2) := mul_pos (mul_pos two_pos hx) (by linarith)
  have hdiv : (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) ≤ Real.log x := by linarith
  rw [div_le_iff₀ hpos] at hdiv
  linarith [hdiv]

private theorem pinsker_pointwise (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    3 * (a - b) ^ 2 ≤ (2 * a + 4 * b) * (a * Real.log (a / b) - a + b) := by
  rcases ha.lt_or_eq with hapos | ha0
  · have hbpos : 0 < b := by
      rcases hb.lt_or_eq with h | h
      · exact h
      · exact absurd (hab h.symm) hapos.ne'
    have hb0 : b ≠ 0 := hbpos.ne'
    have hxpos : 0 < a / b := div_pos hapos hbpos
    have hscaled := mul_le_mul_of_nonneg_left (pinsker_log_lower (a / b) hxpos) (sq_nonneg b)
    have hab' : a = a / b * b := (div_mul_cancel₀ a hb0).symm
    generalize a / b = x at hscaled hab' ⊢
    subst hab'
    nlinarith [hscaled]
  · rw [← ha0]
    simp only [zero_mul, mul_zero, zero_add, zero_sub, sub_zero]
    nlinarith [sq_nonneg b]

/-- Source: tsybakov2009, ch. 2. -/
theorem pinsker (q p : FiniteLaw α) (hac : AbsCont q p) :
    tv q p ≤ Real.sqrt (kl q p / 2) := by
  have hw : ∀ x, 0 ≤ (2 * q.mass x + 4 * p.mass x) / 3 := fun x =>
    div_nonneg (by linarith [q.nonneg x, p.nonneg x]) (by norm_num)
  have hh : ∀ x, 0 ≤ q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x := fun x => by
    have := gibbs_term (q.mass x) (p.mass x) (q.nonneg x) (p.nonneg x) (hac x)
    linarith
  have hpt : ∀ x, |q.mass x - p.mass x|
      ≤ Real.sqrt ((2 * q.mass x + 4 * p.mass x) / 3)
        * Real.sqrt (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x) := by
    intro x
    have h3 := pinsker_pointwise (q.mass x) (p.mass x) (q.nonneg x) (p.nonneg x) (hac x)
    have hsq : (q.mass x - p.mass x) ^ 2
        ≤ (2 * q.mass x + 4 * p.mass x) / 3 * (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x
        + p.mass x) := by
      nlinarith [h3]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hw x)]
    exact Real.sqrt_le_sqrt hsq
  have hsumw : ∑ x, (2 * q.mass x + 4 * p.mass x) / 3 = 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      q.total, p.total]
    norm_num
  have hsumh : ∑ x, (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x) = kl q p := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, q.total, p.total]
    unfold kl
    ring
  have hCS : (∑ x, Real.sqrt ((2 * q.mass x + 4 * p.mass x) / 3)
        * Real.sqrt (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x)) ^ 2
      ≤ (∑ x, Real.sqrt ((2 * q.mass x + 4 * p.mass x) / 3) ^ 2)
        * ∑ x, Real.sqrt (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hw2 : ∑ x, Real.sqrt ((2 * q.mass x + 4 * p.mass x) / 3) ^ 2 = 2 :=
    (Finset.sum_congr rfl (fun x _ => Real.sq_sqrt (hw x))).trans hsumw
  have hh2 : ∑ x, Real.sqrt (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x) ^ 2 =
      kl q p :=
    (Finset.sum_congr rfl (fun x _ => Real.sq_sqrt (hh x))).trans hsumh
  rw [hw2, hh2] at hCS
  have hsumabs : ∑ x, |q.mass x - p.mass x|
      ≤ ∑ x, Real.sqrt ((2 * q.mass x + 4 * p.mass x) / 3)
        * Real.sqrt (q.mass x * Real.log (q.mass x / p.mass x) - q.mass x + p.mass x) :=
    Finset.sum_le_sum (fun x _ => hpt x)
  have habsnn : 0 ≤ ∑ x, |q.mass x - p.mass x| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  have hsq : (∑ x, |q.mass x - p.mass x|) ^ 2 ≤ 2 * kl q p :=
    le_trans (pow_le_pow_left₀ habsnn hsumabs 2) hCS
  have htv : tv q p = (1 / 2) * ∑ x, |q.mass x - p.mass x| := rfl
  have htvnn : 0 ≤ tv q p := by
    rw [htv]; exact mul_nonneg (by norm_num) habsnn
  have htv2 : tv q p ^ 2 ≤ kl q p / 2 := by
    rw [htv]
    nlinarith [hsq]
  calc tv q p = Real.sqrt (tv q p ^ 2) := (Real.sqrt_sq htvnn).symm
    _ ≤ Real.sqrt (kl q p / 2) := Real.sqrt_le_sqrt htv2

end Rhone.Probability.FiniteDivergence
