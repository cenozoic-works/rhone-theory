/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Quadratic bounds for the chord error of a decreasing exponential

Used to compare the binomial generating function with the diploid fixation scale.
-/

@[expose] public section

namespace Rhone.Analysis.ExponentialChordBounds

open Set

private noncomputable def residual (t c x : ℝ) : ℝ :=
  1 - Real.exp (-t * x) - (1 - Real.exp (-t)) * x - c * x * (1 - x)

private noncomputable def slope (t c x : ℝ) : ℝ :=
  t * Real.exp (-t * x) - (1 - Real.exp (-t)) - c * (1 - 2 * x)

private theorem expSlope (t x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-t * y)) (-t * Real.exp (-t * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -t * y) (-t) x := by
    simpa using (hasDerivAt_id x).const_mul (-t)
  simpa [mul_comm] using h1.exp

private theorem residualSlope (t c x : ℝ) :
    HasDerivAt (residual t c) (slope t c x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-t * y))
      (t * Real.exp (-t * x)) x := by
    simpa using (expSlope t x).const_sub 1
  have h2 : HasDerivAt (fun y : ℝ => (1 - Real.exp (-t)) * y)
      (1 - Real.exp (-t)) x := by
    simpa using (hasDerivAt_id x).const_mul (1 - Real.exp (-t))
  have h3 : HasDerivAt (fun y : ℝ => c * y * (1 - y)) (c * (1 - 2 * x)) x := by
    have ha : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    convert ha.mul hb using 1
    ring
  convert (h1.sub h2).sub h3 using 1
  · funext y; rfl
  · rfl

private theorem slopeDeriv (t c x : ℝ) :
    HasDerivAt (slope t c) (2 * c - t ^ 2 * Real.exp (-t * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => t * Real.exp (-t * y))
      (-(t ^ 2) * Real.exp (-t * x)) x := by
    convert (expSlope t x).const_mul t using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => c * (1 - 2 * y)) (-2 * c) x := by
    have ha : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
    convert ha.const_mul c using 1
    ring
  have h3 := (h1.sub_const (1 - Real.exp (-t))).sub h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |> fun h => by
    convert h using 1
    ring
  simp only [Pi.sub_apply, slope]

/-- Both one-sided interpolation errors retain the vanishing factor at each boundary. -/
theorem exp_chord_bounds {t q : ℝ} (ht : 0 ≤ t) (hq : q ∈ Icc (0 : ℝ) 1) :
    t ^ 2 * Real.exp (-t) / 2 * q * (1 - q) ≤
      1 - Real.exp (-t * q) - (1 - Real.exp (-t)) * q ∧
    1 - Real.exp (-t * q) - (1 - Real.exp (-t)) * q ≤ t ^ 2 / 2 * q * (1 - q) := by
  have hcont (c : ℝ) : ContinuousOn (residual t c) (Icc 0 1) :=
    (fun x _ => (residualSlope t c x).continuousAt.continuousWithinAt)
  have h0 (c : ℝ) : residual t c 0 = 0 := by simp [residual]
  have h1 (c : ℝ) : residual t c 1 = 0 := by simp [residual]
  have hsum : (1 - q) + q = 1 := by ring
  have hlo := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1)
    (hcont (t ^ 2 * Real.exp (-t) / 2))
    (fun x _ => (residualSlope _ _ x).hasDerivWithinAt)
    (fun x _ => (slopeDeriv _ _ x).hasDerivWithinAt) (fun x hx => by
      have hx1 : x ≤ 1 := (interior_subset hx).2
      have he : Real.exp (-t) ≤ Real.exp (-t * x) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hx1)])
      nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg t)])
  have hhi := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (hcont (t ^ 2 / 2))
    (fun x _ => (residualSlope _ _ x).hasDerivWithinAt)
    (fun x _ => (slopeDeriv _ _ x).hasDerivWithinAt) (fun x hx => by
      have hx0 : 0 ≤ x := (interior_subset hx).1
      have he : Real.exp (-t * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx0)
      nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg t)])
  have a := hlo.2 (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp)
    (sub_nonneg.mpr hq.2) hq.1 hsum
  have b := hhi.2 (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp)
    (sub_nonneg.mpr hq.2) hq.1 hsum
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1, add_zero] at a b
  exact ⟨sub_nonneg.mp a, sub_nonpos.mp b⟩


private theorem neg_exp_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hpos : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
  calc
    1 ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by nlinarith [sq_nonneg (t ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg ht) hpos

/-- The two drift coefficients use only rational functions of the per-copy scale. -/
theorem normalized_chord_bounds {t q : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (1 - Real.exp (-t)) * (q + (t * (1 - t) / 2) * (q * (1 - q))) ≤ 1 - Real.exp (-t * q) ∧
    1 - Real.exp (-t * q) ≤ (1 - Real.exp (-t)) * (q + (t / (2 - t)) * (q * (1 - q))) := by
  obtain ⟨lo, hi⟩ := exp_chord_bounds ht.le hq
  have hq0 : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hd := Real.one_sub_le_exp_neg t
  have hd' : 1 - Real.exp (-t) ≤ t := by linarith
  have hl : (1 - Real.exp (-t)) * (t * (1 - t) / 2) ≤ t ^ 2 * Real.exp (-t) / 2 := by
    calc
      _ ≤ t * (t * (1 - t) / 2) := mul_le_mul_of_nonneg_right hd' (by
        exact div_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht1.le)) (by norm_num))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg t)]
  have hu : t ^ 2 / 2 ≤ (1 - Real.exp (-t)) * (t / (2 - t)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 2 - t)]
    nlinarith [mul_le_mul_of_nonneg_right (neg_exp_quadratic ht.le) ht.le]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hl hq0],
         by nlinarith [mul_le_mul_of_nonneg_right hu hq0]⟩

/-- The exponential chord is below the diploid success probability at the
lower scale and above it at the upper scale. -/
theorem diploid_scale_thresholds {s q : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    let l := 2 * s / (1 + 3 * s)
    let u := 2 * s / (1 - 4 * s)
    let p := q + s * (q * (1 - q)) / (1 + 2 * s * q)
    1 - Real.exp (-l * q) ≤ (1 - Real.exp (-l)) * p ∧
      (1 - Real.exp (-u)) * p ≤ 1 - Real.exp (-u * q) := by
  intro l u p
  have hlD : 0 < 1 + 3 * s := by linarith
  have huD : 0 < 1 - 4 * s := by linarith
  have hqD : 0 < 1 + 2 * s * q := by nlinarith [mul_nonneg hs.le hq.1]
  have hl : 0 < l := div_pos (by linarith) hlD
  have hu : 0 < u := div_pos (by linarith) huD
  have hl1 : l < 1 := (div_lt_one hlD).2 (by linarith)
  have hu4 : u ≤ 4 * s :=
    (div_le_iff₀ huD).2 (by nlinarith [mul_nonneg hs.le (show 0 ≤ 1 - 8 * s by linarith)])
  have hu1 : u < 1 := by linarith
  have hq0 := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hlow : l / (2 - l) ≤ s / (1 + 2 * s * q) := calc
    l / (2 - l) = s / (1 + 2 * s) := by
      have h2l : 2 - l ≠ 0 := by linarith
      have h12 : 1 + 2 * s ≠ 0 := by linarith
      dsimp [l]
      rw [div_eq_div_iff (by linarith [hl1]) h12]
      field_simp [hlD.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_left hs.le hqD
      (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hq.2)])
  have huS : s ≤ u * (1 - u) / 2 := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hu4 1) hu.le
    have heq : u * (1 - 4 * s) = 2 * s := div_mul_cancel₀ (2 * s) huD.ne'
    linarith
  have hhigh : s / (1 + 2 * s * q) ≤ u * (1 - u) / 2 :=
    (div_le_self hs.le (by nlinarith [mul_nonneg hs.le hq.1])).trans huS
  have dl := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))
  have du := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))
  have pl : q + (l / (2 - l)) * (q * (1 - q)) ≤ p := by
    dsimp [p]
    rw [mul_div_right_comm]
    linarith [mul_le_mul_of_nonneg_right hlow hq0]
  have pu : p ≤ q + (u * (1 - u) / 2) * (q * (1 - q)) := by
    dsimp [p]
    rw [mul_div_right_comm]
    linarith [mul_le_mul_of_nonneg_right hhigh hq0]
  exact ⟨(normalized_chord_bounds hl hl1 hq).2.trans (mul_le_mul_of_nonneg_left pl dl),
    (mul_le_mul_of_nonneg_left pu du).trans (normalized_chord_bounds hu hu1 hq).1⟩

/-- The normalized diffusion fixation scale, parametrized by its exponential rate. -/
noncomputable def diffusionScale (b q : ℝ) : ℝ :=
  (1 - Real.exp (-b * q)) / (1 - Real.exp (-b))

private theorem exp_mass_slope {b x : ℝ} (hb : 0 < b) :
    (1 / b - x) * (1 - Real.exp (-b * x)) ≤ x * Real.exp (-b * x) ∧
    x * Real.exp (-b * x) ≤ (1 / b) * (1 - Real.exp (-b * x)) := by
  have lo := Real.one_sub_le_exp_neg (b * x)
  have hi := Real.one_sub_le_exp_neg (-(b * x))
  rw [neg_neg] at hi
  have hexp : Real.exp (b * x) * Real.exp (-(b * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hi' := mul_le_mul_of_nonneg_right hi (Real.exp_pos (-(b * x))).le
  rw [sub_neg_eq_add, add_mul, one_mul, hexp] at hi'
  rw [show -b * x = -(b * x) by ring]
  constructor
  · rw [show (1 / b - x) * (1 - Real.exp (-(b * x))) =
      ((1 - b * x) * (1 - Real.exp (-(b * x)))) / b by field_simp [hb.ne'], div_le_iff₀ hb]
    nlinarith only [lo]
  · rw [one_div_mul_eq_div, le_div_iff₀ hb]
    nlinarith only [hi']

private theorem diffusionScale_deriv_bound {b q : ℝ} (hb : 0 < b)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ d, HasDerivAt (fun t => diffusionScale t q) d b ∧ ‖d‖ ≤ 1 / 4 := by
  let z := Real.exp (-b * q)
  let w := Real.exp (-b * (1 - q))
  let A := 1 - z
  let B := z * (1 - w)
  let a := q * z
  let c := z * ((1 - q) * w - q * (1 - w))
  have hz : 0 < z := Real.exp_pos _
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hq.2)])
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hb.le hq.1]))
  have hB : 0 ≤ B := mul_nonneg hz.le (sub_nonneg.mpr hw)
  have hzw : z * w = Real.exp (-b) := by
    dsimp [z, w]
    rw [← Real.exp_add]
    congr 1
    ring
  have hD : 0 < 1 - Real.exp (-b) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hAB : A + B = 1 - Real.exp (-b) := by dsimp [A, B]; nlinarith only [hzw]
  have hac : a + c = Real.exp (-b) := by dsimp [a, c]; nlinarith only [hzw]
  obtain ⟨ha₀, ha₁⟩ := exp_mass_slope (x := q) hb
  obtain ⟨hc₀, hc₁⟩ := exp_mass_slope (x := 1 - q) hb
  change (1 / b - q) * A ≤ a at ha₀
  change a ≤ (1 / b) * A at ha₁
  have hc₀' : (1 / b - 1) * B ≤ c := by
    dsimp [B, c]
    nlinarith only [mul_le_mul_of_nonneg_left hc₀ hz.le]
  have hc₁' : c ≤ (1 / b - q) * B := by
    dsimp [B, c]
    nlinarith only [mul_le_mul_of_nonneg_left hc₁ hz.le]
  have hnum₀ : 0 ≤ a * B - A * c := by
    nlinarith only [mul_le_mul_of_nonneg_right ha₀ hB, mul_le_mul_of_nonneg_left hc₁' hA]
  have hnum₁ : a * B - A * c ≤ A * B := by
    nlinarith only [mul_le_mul_of_nonneg_right ha₁ hB, mul_le_mul_of_nonneg_left hc₀' hA]
  have hden : 0 < (A + B) ^ 2 := by rw [hAB]; positivity
  refine ⟨(a * B - A * c) / (A + B) ^ 2, ?_, ?_⟩
  · have e (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t * x))
        (-x * Real.exp (-b * x)) b := by
      have hlin : HasDerivAt (fun t : ℝ => -t * x) (-x) b := by
        convert (hasDerivAt_id b).const_mul (-x) using 1
        · ext t; simp [mul_comm]
        · ring
      simpa [mul_comm] using hlin.exp
    have hn : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * q)) a b := by
      convert (e q).const_sub 1 using 1
      simp [a, z]
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (a + c) b := by
      rw [hac]
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-b)) b := by
        simpa using e 1
      simpa using h1.const_sub 1
    have hdiv := hn.div hd hD.ne'
    convert hdiv using 1
    · funext t; rfl
    · change (a * B - A * c) / (A + B) ^ 2 =
        (a * (1 - Real.exp (-b)) - A * (a + c)) / (1 - Real.exp (-b)) ^ 2
      rw [← hAB]
      ring
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum₀ hden.le), div_le_iff₀ hden]
    nlinarith only [hnum₁, sq_nonneg (A - B)]

/-- Changing the exponential rate changes the scale by at most a quarter of the change,
uniformly over the full frequency interval. -/
theorem diffusionScale_lipschitz {b d q : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    |diffusionScale b q-diffusionScale d q| ≤ (1/4)*|b-d| := by
  have hder (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :=
    diffusionScale_deriv_bound ht hq
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t => diffusionScale t q) (C := 1/4)
      (fun t ht => (hder t ht).choose_spec.1.differentiableAt)
      (fun t ht => by rw [(hder t ht).choose_spec.1.deriv]; exact (hder t ht).choose_spec.2)
      (convex_Ioi 0) hd hb)

end Rhone.Analysis.ExponentialChordBounds
