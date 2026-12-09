/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.ReciprocalCutoffExpectation

/-! # A critical weighted-count test from one-row moment bounds -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

namespace FinChain

variable {S : Type*} [Fintype S]

theorem expect_centered_sq_eq (C : FinChain S) (f : S → ℝ) (x : S) :
    C.expect (fun y => (f y - C.expect f x) ^ 2) x =
      C.expect (fun y => f y ^ 2) x - (C.expect f x) ^ 2 := by
  let m := C.expect f x
  change (∑ y, C.P x y * (f y - m) ^ 2) = (∑ y, C.P x y * (f y) ^ 2) - m ^ 2
  have h (y : S) : C.P x y * (f y - m) ^ 2 =
      C.P x y * (f y) ^ 2 - (2 * m) * (C.P x y * f y) + C.P x y * m ^ 2 := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, C.row_sum, one_mul]
  change _ - 2 * m * m + m ^ 2 = _
  ring

private theorem cutoff_intensity_cmp (L z B q : ℝ) (hL : 0 < L)
    (hz : 0 ≤ z) (hB : 1 ≤ B) (hq : 0 ≤ q) :
    reciprocalCutoff L z / (B + B * q * L) ≤
      reciprocalCutoff L ((z / (1 + q * z)) / B) := by
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hqz : 0 < 1 + q * z := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq hz)
  have hden : 0 < B + B * q * L := add_pos_of_pos_of_nonneg hB₀
    (mul_nonneg (mul_nonneg hB₀.le hq) hL.le)
  have hLz := add_pos_of_pos_of_nonneg hL hz
  have hLz' : 0 < L + z / (1 + q * z) / B :=
    add_pos_of_pos_of_nonneg hL (div_nonneg (div_nonneg hz hqz.le) hB₀.le)
  have hright : reciprocalCutoff L ((z / (1 + q * z)) / B) =
      L * z / (L * B * (1 + q * z) + z) := by
    unfold reciprocalCutoff
    have hp : 0 < L * B * (1 + q * z) + z :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos hL hB₀) hqz) hz
    field_simp [hB₀.ne', hqz.ne', hLz'.ne', hp.ne']
  rw [hright]
  unfold reciprocalCutoff
  rw [div_div]
  apply div_le_div_of_nonneg_left (mul_nonneg hL.le hz)
    (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hL hB₀) hqz) hz)
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) hz, mul_nonneg (mul_nonneg hB₀.le hq) (sq_nonneg L)]

theorem critical_weightedCount_reciprocalCutoff_ge (C : FinChain S)
    (f : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S)
    (n b D κ L : ℝ) (hn : 1 ≤ n) (hb : 0 < b) (hD : 0 ≤ D)
    (hκ : 0 ≤ κ) (hL : 0 < L) (hmax : f x ≤ n / b)
    (hmean₁ : (f x / (1 + κ * f x / n)) / (1 + D / n) ≤ C.expect f x)
    (hmean₂ : C.expect f x ≤ f x / (1 + κ * f x / n))
    (hsecond : C.expect (fun y => f y ^ 2) x ≤
      (f x / (1 + κ * f x / n)) ^ 2 + (f x / (1 + κ * f x / n)) / b) :
    let R := (1 + D) * (1 + 2 * D) / b
    ((1 - R / L) / (1 + D / n + (1 + D / n) * (κ / n) * L)) *
        reciprocalCutoff L (f x) ≤ C.expect (fun y => reciprocalCutoff L (f y)) x := by
  let s := f x / (1 + κ * f x / n)
  let a := C.expect f x
  let B := 1 + D / n
  let R := (1 + D) * (1 + 2 * D) / b
  have hn₀ : 0 < n := one_pos.trans_le hn
  have ha : 0 ≤ a := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hf y)
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg hD hn₀.le)
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hBup : B ≤ 1 + D := add_le_add le_rfl ((div_le_iff₀ hn₀).2 (by
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hn)]))
  have hs : 0 ≤ s := ha.trans hmean₂
  have hsmax : s ≤ n / b := (div_le_self (hf x)
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg hκ (hf x)) hn₀.le))).trans hmax
  have hsa : s ≤ a * B := (div_le_iff₀ hB₀).1 hmean₁
  have hdiff : s - a ≤ (D / n) * s := by
    have hl := mul_le_mul_of_nonneg_left hmean₂ (div_nonneg hD hn₀.le)
    change s ≤ a * (1 + D / n) at hsa
    nlinarith
  have hvar : C.expect (fun y => (f y - a) ^ 2) x ≤ R * a := by
    change C.expect (fun y => (f y - C.expect f x) ^ 2) x ≤ _
    rw [expect_centered_sq_eq]
    change C.expect (fun y => f y ^ 2) x - a ^ 2 ≤ _
    have hh : (s - a) * (s + a) ≤ (D / n) * s * (2 * s) := calc
      _ ≤ (D / n) * s * (s + a) :=
        mul_le_mul_of_nonneg_right hdiff (add_nonneg hs ha)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hmean₂])
        (mul_nonneg (div_nonneg hD hn₀.le) hs)
    have hk : D / n * s * (2*s) ≤ (2*D) * (s/b) := by
      calc
        _ = (2 * D / n * s) * s := by ring
        _ ≤ (2 * D / n * s) * (n / b) :=
          mul_le_mul_of_nonneg_left hsmax
            (mul_nonneg (div_nonneg (by positivity) hn₀.le) hs)
        _ = _ := by field_simp [hn₀.ne', hb.ne']
    have hbound : s/b + (2*D) * (s/b) ≤ R*a := by
      calc
        _ = ((1 + 2 * D) / b) * s := by ring
        _ ≤ ((1 + 2 * D) / b) * (a * B) :=
          mul_le_mul_of_nonneg_left hsa (by positivity)
        _ ≤ ((1 + 2 * D) / b) * (a * (1 + D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBup ha) (by positivity)
        _ = _ := by unfold R; ring
    linarith [show s ^ 2 - a ^ 2 = (s - a) * (s + a) by ring, hh.trans hk, hbound, hsecond]
  have hcut := reciprocalCutoff_expect_ge_of_variance C L R hL f hf x hvar
  let den := B + B * (κ / n) * L
  have hden : 0 < den := add_pos_of_pos_of_nonneg hB₀
    (mul_nonneg (mul_nonneg hB₀.le (div_nonneg hκ hn₀.le)) hL.le)
  change ((1 - R / L) / den) * reciprocalCutoff L (f x) ≤ _
  by_cases hfac : 0 ≤ 1 - R / L
  · have hcmp : reciprocalCutoff L (f x) / den ≤ reciprocalCutoff L (s / B) := by
      have h := cutoff_intensity_cmp L (f x) B (κ / n) hL (hf x) hB
        (div_nonneg hκ hn₀.le)
      simpa only [den, s, div_mul_eq_mul_div] using h
    have hsB : 0 ≤ s/B := div_nonneg hs hB₀.le
    have hstep := hcmp.trans (reciprocalCutoff_monoOn hL hsB ha hmean₁)
    have he := mul_le_mul_of_nonneg_left hstep hfac
    rw [← mul_div_assoc, ← div_mul_eq_mul_div] at he
    exact he.trans hcut
  · have htest_nonneg (y : S) : 0 ≤ reciprocalCutoff L (f y) :=
      div_nonneg (mul_nonneg hL.le (hf y)) (add_pos_of_pos_of_nonneg hL (hf y)).le
    exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hfac) hden.le) (htest_nonneg x)).trans
        (sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (htest_nonneg y))

end FinChain

end Rhone.MarkovChain
