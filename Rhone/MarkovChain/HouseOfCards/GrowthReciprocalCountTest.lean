/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalWeightedCountTest

/-! # Reciprocal count tests with perturbed fractional-linear intensity -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

theorem reciprocalCutoff_fractional_linear_ge (L z a q : ℝ) (hL : 0 < L)
    (hz : 0 ≤ z) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (a / max 1 (a + q * L)) * reciprocalCutoff L z ≤
      reciprocalCutoff L (a * z / (1 + q * z)) := by
  let B := max 1 (a + q * L)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hqz : 0 < 1 + q * z := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq hz)
  have hnew : 0 < L + (a + q * L) * z :=
    add_pos_of_pos_of_nonneg hL (mul_nonneg (add_nonneg ha (mul_nonneg hq hL.le)) hz)
  have he : L + a * z / (1 + q * z) = (L + (a + q * L) * z) / (1 + q * z) := by
    rw [eq_div_iff hqz.ne', add_mul, div_mul_cancel₀ _ hqz.ne']
    ring
  unfold reciprocalCutoff
  rw [he, ← mul_div_assoc L (a * z), div_div_div_cancel_right₀ hqz.ne']
  change a / B * (L * z / (L + z)) ≤ L * (a * z) / (L + (a + q * L) * z)
  have hform : a / B * (L * z / (L + z)) = L * (a * z) / (B * (L + z)) := by
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [hform]
  apply div_le_div_of_nonneg_left (mul_nonneg hL.le (mul_nonneg ha hz)) hnew
  rw [mul_add]
  exact add_le_add
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (a + q * L)) hL.le)
    (mul_le_mul_of_nonneg_right (le_max_right 1 (a + q * L)) hz)

namespace FinChain

variable {S : Type*} [Fintype S]

theorem growth_weightedCount_reciprocalCutoff_ge (C : FinChain S)
    (f : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S)
    (n b D m κ L : ℝ) (hn : 1 ≤ n) (hb : 0 < b) (hD : 0 ≤ D)
    (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hL : 0 < L) (hfmax : f x ≤ n / b)
    (hmean₁ : (m * f x / (1 + κ * (f x / n))) / (1 + D / n) ≤ C.expect f x)
    (hmean₂ : C.expect f x ≤ m * f x / (1 + κ * (f x / n)))
    (hsecond : C.expect (fun y => f y ^ 2) x ≤
      (m * f x / (1 + κ * (f x / n))) ^ 2 + (m * f x / (1 + κ * (f x / n))) / b) :
    let a := m / (1 + D / n)
    let R := (1 + D) * (1 / b + 2 * D * (m / b))
    ((1 - R / L) * (a / max 1 (a + (κ / n) * L))) * reciprocalCutoff L (f x) ≤
      C.expect (fun y => reciprocalCutoff L (f y)) x := by
  let s := m * f x / (1 + κ * (f x / n))
  let μ := C.expect f x
  let a := m / (1 + D / n)
  let R := (1 + D) * (1 / b + 2 * D * (m / b))
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hB : 0 < 1 + D / n := add_pos_of_pos_of_nonneg one_pos (div_nonneg hD hn₀.le)
  have hμ : 0 ≤ μ := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hf _)
  have hs : 0 ≤ s := hμ.trans hmean₂
  have ha : 0 ≤ a := div_nonneg hm hB.le
  have hBbound : 1 + D / n ≤ 1 + D := add_le_add le_rfl (div_le_self hD hn)
  have hsμ : s ≤ μ * (1 + D) :=
    ((div_le_iff₀ hB).mp hmean₁).trans (mul_le_mul_of_nonneg_left hBbound hμ)
  have hdiff : s - μ ≤ (D / n) * s := by
    have hh := (div_le_iff₀ hB).mp hmean₁
    have he := mul_le_mul_of_nonneg_left hmean₂ (div_nonneg hD hn₀.le)
    nlinarith only [hh, he]
  have hsmax : s ≤ (m / b) * n := calc
    _ ≤ m * f x := div_le_self (mul_nonneg hm (hf _))
      (le_add_of_nonneg_right (mul_nonneg hκ (div_nonneg (hf _) hn₀.le)))
    _ ≤ m * (n / b) := mul_le_mul_of_nonneg_left hfmax hm
    _ = _ := by ring
  have hvar : C.expect (fun y => (f y - C.expect f x) ^ 2) x ≤ R * μ := by
    rw [expect_centered_sq_eq]
    change C.expect (fun y => f y ^ 2) x - μ ^ 2 ≤ _
    have hsq : (s - μ) * (s + μ) ≤ ((D / n) * ((m / b) * n)) * (2 * s) := calc
      _ ≤ ((D / n) * s) * (s + μ) :=
        mul_le_mul_of_nonneg_right hdiff (add_nonneg hs hμ)
      _ ≤ ((D / n) * ((m / b) * n)) * (2 * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsmax (div_nonneg hD hn₀.le))
          (by linarith only [hmean₂]) (add_nonneg hs hμ) (by positivity)
    have hc : ((D / n) * ((m / b) * n)) * (2 * s) = (2 * D * (m / b)) * s := by
      field_simp [hn₀.ne']
    rw [hc] at hsq
    have hdom := mul_le_mul_of_nonneg_left hsμ (show 0 ≤ 1 / b + 2 * D * (m / b) by positivity)
    change C.expect (fun y => f y ^ 2) x ≤ s ^ 2 + s / b at hsecond
    calc
      _ ≤ (s - μ) * (s + μ) + s / b := by nlinarith only [hsecond]
      _ ≤ (2 * D * (m / b)) * s + s / b := add_le_add hsq le_rfl
      _ = (1 / b + 2 * D * (m / b)) * s := by ring
      _ ≤ _ := hdom.trans_eq (by unfold R; ring)
  have hcmp : a * f x / (1 + (κ / n) * f x) = s / (1 + D / n) := by
    unfold a s
    rw [show (κ / n) * f x = κ * (f x / n) by ring]
    ring
  have hcut := reciprocalCutoff_expect_ge_of_variance C L R hL f hf x hvar
  by_cases hfac : 0 ≤ 1 - R / L
  · have htest := reciprocalCutoff_fractional_linear_ge L (f x) a (κ / n) hL
      (hf x) ha (div_nonneg hκ hn₀.le)
    rw [hcmp] at htest
    have hlow := reciprocalCutoff_monoOn hL (div_nonneg hs hB.le) hμ hmean₁
    have h := mul_le_mul_of_nonneg_left (htest.trans hlow) hfac
    rw [← mul_assoc] at h
    exact h.trans hcut
  · have hpos (y : S) : 0 ≤ reciprocalCutoff L (f y) :=
      div_nonneg (mul_nonneg hL.le (hf y)) (add_pos_of_pos_of_nonneg hL (hf y)).le
    have hratio : 0 ≤ a / max 1 (a + (κ / n) * L) :=
      div_nonneg ha (zero_le_one.trans (le_max_left _ _))
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hfac) hratio) (hpos x)).trans
      (sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hpos y))

end FinChain

end Rhone.MarkovChain
