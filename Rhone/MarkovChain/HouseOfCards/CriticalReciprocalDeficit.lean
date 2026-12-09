/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.ReciprocalCutoffCovariance

/-! # Short-scale variance and long-scale drift bounds for the reciprocal test -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

theorem reciprocalCutoff_criticalDrift_le {L t : ℝ} (hL : 1 ≤ L) (ht : L ≤ t) :
    reciprocalCutoff L (t / (1 + t / L^2)) ≤
      (1 - (1/3 : ℝ) / L) * reciprocalCutoff L t := by
  have hLp : 0 < L := one_pos.trans_le hL
  have htp := hLp.trans_le ht
  let D := 1 + 1 / (2 * L)
  have hD : 0 < D := by unfold D; positivity
  have hc : 0 < L + t := add_pos hLp htp
  have hdc : 0 < L + t + t / L := by positivity
  have hs : 0 < 1 + t / L^2 := by positivity
  have hst : 0 < L + t / (1 + t / L^2) := by positivity
  have he : reciprocalCutoff L (t / (1 + t / L^2)) = L*t/(L+t+t/L) := by
    unfold reciprocalCutoff
    field_simp [hLp.ne', hdc.ne', hs.ne', hst.ne']
    ring
  have hden : (L+t)*D ≤ L+t+t/L := by
    have hh := div_le_div_of_nonneg_right ht (mul_nonneg (by norm_num : (0:ℝ)≤2) hLp.le)
    have hf : (L+t)*D = L+t + ((L+t)/(2*L)) := by unfold D; ring
    rw [hf]
    nlinarith [show (L+t)/(2*L) = L/(2*L) + t/(2*L) by ring,
      show t/L = 2*(t/(2*L)) by ring]
  have hr : 1/D ≤ 1-(1/3 : ℝ)/L := by
    have hh : (1 / (3*L)) ≤ 1/(2*L+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have he : 1/D = 1 - 1/(2*L+1) := by
      unfold D
      have hp : 0 < 2*L+1 := by positivity
      have hq : 0 < 1 + 1/(2*L) := by positivity
      field_simp [hLp.ne', hp.ne', hq.ne']
      ring
    rw [he]
    nlinarith [show (1/3 : ℝ)/L = 1/(3*L) by ring]
  rw [he]
  calc
    _ ≤ L*t/((L+t)*D) := div_le_div_of_nonneg_left (mul_nonneg hLp.le htp.le)
      (mul_pos hc hD) hden
    _ = (1/D) * reciprocalCutoff L t := by
      unfold reciprocalCutoff
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (div_nonneg (mul_nonneg hLp.le htp.le) hc.le)

namespace FinChain

variable {S : Type*} [Fintype S]

theorem reciprocalCutoff_expect_le_of_cov_small (C : FinChain S) (L : ℝ) (hL : 0 < L)
    (f D : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S)
    (δ v B r : ℝ) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hB : 0 < B) (hr : 0 ≤ r)
    (ha : C.expect f x ≤ L) (hvmean : r * C.expect f x ≤ v)
    (hcov : δ * v ≤ C.expect (fun y => (f y - C.expect f x) * D y) x)
    (hden : C.expect (fun y => (L + f y) * (D y) ^ 2) x ≤ (B * L) * v) :
    C.expect (fun y => reciprocalCutoff L (f y)) x ≤
      (1 - (δ^2*r/(4*B))/L) * reciprocalCutoff L (C.expect f x) := by
  let a := C.expect f x
  have ha₀ : 0 ≤ a := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hf y)
  have hLa : 0 < L+a := add_pos_of_pos_of_nonneg hL ha₀
  have h := reciprocalCutoff_mean_sub_expect_ge_cov C L hL f D hf x δ v (B * L)
    hδ hv (mul_pos hB hL) hcov hden
  have hfrac : (1/4 : ℝ) ≤ L^2/(L+a)^2 := by
    apply (le_div_iff₀ (pow_pos hLa 2)).2
    have hh : (L+a)^2 ≤ (2*L)^2 := pow_le_pow_left₀ hLa.le (by linarith) 2
    nlinarith
  have htest : reciprocalCutoff L a ≤ a := by
    unfold reciprocalCutoff
    exact (div_le_iff₀ hLa).2 (by nlinarith [sq_nonneg a])
  have hGap : ((δ^2*r/(4*B))/L) * reciprocalCutoff L a ≤
      reciprocalCutoff L a - C.expect (fun y => reciprocalCutoff L (f y)) x := by
    calc
      _ ≤ ((δ^2*r/(4*B))/L) * a := mul_le_mul_of_nonneg_left htest (by positivity)
      _ = (1/4 : ℝ) * (δ^2*(r*a)/(B * L)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (1/4 : ℝ) * (δ^2*v/(B * L)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvmean (sq_nonneg _))
          (mul_nonneg hB.le hL.le)) (by norm_num)
      _ ≤ (L^2/(L+a)^2) * (δ^2*v/(B * L)) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ ≤ _ := h
  change _ ≤ (1 - (δ^2*r/(4*B))/L) * reciprocalCutoff L a
  linarith

end FinChain

end Rhone.MarkovChain
