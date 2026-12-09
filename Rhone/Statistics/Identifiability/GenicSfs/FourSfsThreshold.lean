/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsEpoch
public import Mathlib.Analysis.Complex.ExponentialBounds
import Rhone.Analysis.SmcPrimeTwoSampleFormulas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Rhone.Statistics.Identifiability.GenicSfs.SfsLocalOverlap

/-! # The unique positive upper-face crossing of the four-sample genic spectrum -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped Interval NNReal

private noncomputable def contrastNumerator (a : ℝ) : ℝ :=
  a ^ 3 - 12 * a ^ 2 + 42 * a - 60 + (18 * a + 60) * Real.exp (-a)

private noncomputable def contrastTilt (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (10 / 3) * x ^ 2 * (x - 9 / 10) * Real.exp (a * (x - 9 / 10))

private theorem contrastTilt_strictMono : StrictMono contrastTilt := by
  intro a b hab
  unfold contrastTilt
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
  · apply Continuous.continuousOn
    fun_prop
  · apply Continuous.continuousOn
    fun_prop
  · intro x _
    by_cases h : 0 ≤ x - 9 / 10
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hab.le h
    · have hx : x - 9 / 10 ≤ 0 := (lt_of_not_ge h).le
      exact mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hab.le hx))
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx)
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
    exact mul_lt_mul_of_pos_right hab (by norm_num)

private theorem genicPrf_four_contrast_tilt (a : ℝ) (ha : 0 < a) :
    (1 - Real.exp (-a)) * (genicPrfBin a 4 3 - genicPrfBin a 4 2) =
      (a * Real.exp (-a / 10)) * contrastTilt a := by
  have hd : 1 - Real.exp (-a) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).ne'
  let E (x : ℝ) := Real.exp (-a * (1 - x))
  let g (x : ℝ) := 1 - E x
  let P (x : ℝ) := 4 * x ^ 2 - 6 * x * (1 - x)
  let F (x : ℝ) := (10 / 3) * x ^ 2 * (x - 9 / 10)
  have hbin3 : (1 - Real.exp (-a)) * genicPrfBin a 4 3 =
      ∫ x in (0 : ℝ)..1, (4 * x ^ 2) * g x := by
    unfold genicPrfBin
    norm_num [ha.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [g, E]
    field_simp
  have hbin2 : (1 - Real.exp (-a)) * genicPrfBin a 4 2 =
      ∫ x in (0 : ℝ)..1, (6 * x * (1 - x)) * g x := by
    unfold genicPrfBin
    norm_num [ha.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [g, E]
    field_simp
  have hF (x : ℝ) : HasDerivAt F (P x) x := by
    have hx : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    convert (((hx.pow 2).mul (hx.sub_const (9 / 10))).const_mul (10 / 3)) using 1
    · funext y
      dsimp [F]
      ring
    · dsimp [P]
      ring
  have hg (x : ℝ) : HasDerivAt g (-a * E x) x := by
    have hx : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    convert (hasDerivAt_const x (1 : ℝ)).sub
      (((hasDerivAt_const x (1 : ℝ)).sub hx).const_mul (-a)).exp using 1
    dsimp [E]
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := g) (v := F) (u' := fun x => -a * E x) (v' := P) (a := (0 : ℝ)) (b := 1)
    (by apply Continuous.continuousOn; dsimp [g, E]; fun_prop)
    (by apply Continuous.continuousOn; dsimp [F]; fun_prop)
    (fun x _ => hg x) (fun x _ => hF x)
    (by apply Continuous.intervalIntegrable; dsimp [E]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [P]; fun_prop)
  have hF0 : F 0 = 0 := by norm_num [F]
  have hg1 : g 1 = 0 := by simp [g, E]
  rw [hF0, hg1, zero_mul, mul_zero, sub_zero, zero_sub] at hparts
  rw [mul_sub, hbin3, hbin2, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; dsimp [g, E]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [g, E]; fun_prop)]
  have hsum (x : ℝ) :
      4 * x ^ 2 * g x - 6 * x * (1 - x) * g x = g x * P x := by
    dsimp [P]
    ring
  simp_rw [hsum]
  rw [hparts, contrastTilt, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  have hE : E x = Real.exp (-a / 10) * Real.exp (a * (x - 9 / 10)) := by
    rw [← Real.exp_add]
    change Real.exp (-a * (1 - x)) = _
    apply congrArg Real.exp
    ring
  change -(-a * E x * F x) = _
  rw [hE]
  dsimp [F]
  ring

private theorem contrastNumerator_eq_tilt (a : ℝ) (ha : 0 < a) :
    contrastNumerator a = (3 * a ^ 3 * (a * Real.exp (-a / 10))) * contrastTilt a := by
  have h₁ := genicPrf_four_contrast_exact a ha
  have h₂ := genicPrf_four_contrast_tilt a ha
  rw [h₂] at h₁
  have h := (eq_div_iff (show 3 * a ^ 3 ≠ 0 by positivity)).mp h₁
  unfold contrastNumerator
  rw [← h]
  ring

private theorem exp_lower_crossing : (1691 : ℝ) < Real.exp (743381 / 100000) := by
  let x : ℝ := 43381 / 100000
  have hx : 0 ≤ x := by norm_num [x]
  have hTaylor := Real.sum_le_exp_of_nonneg hx 7
  have hsmall : (15430 / 10000 : ℝ) < Real.exp x := by
    apply lt_of_lt_of_le _ hTaylor
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by
    exact (by norm_num : (271828 / 100000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he (by norm_num) (show (7 : ℕ) ≠ 0 by decide)
  rw [show (743381 / 100000 : ℝ) = (7 : ℕ) * 1 + x by norm_num [x],
    Real.exp_add, Real.exp_nat_mul]
  calc
    _ < (271828 / 100000 : ℝ) ^ 7 * (15430 / 10000) := by norm_num
    _ < _ := mul_lt_mul'' hpow hsmall (by positivity) (by positivity)

private theorem exp_upper_crossing : Real.exp (371691 / 50000) < (1693 : ℝ) := by
  let x : ℝ := 21691 / 50000
  have hx : 0 ≤ x := by norm_num [x]
  have hTaylor := Real.exp_bound' hx (show x ≤ 1 by norm_num [x]) (show 0 < 7 by decide)
  have hsmall : Real.exp x < (15432 / 10000 : ℝ) := by
    apply lt_of_le_of_lt hTaylor
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have he : Real.exp 1 < (271829 / 100000 : ℝ) := by
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hpow := pow_lt_pow_left₀ he (by positivity) (show (7 : ℕ) ≠ 0 by decide)
  rw [show (371691 / 50000 : ℝ) = (7 : ℕ) * 1 + x by norm_num [x],
    Real.exp_add, Real.exp_nat_mul]
  calc
    _ < (271829 / 100000 : ℝ) ^ 7 * (15432 / 10000) :=
      mul_lt_mul'' hpow hsmall (by positivity) (by positivity)
    _ < _ := by norm_num

private theorem contrastNumerator_lower : contrastNumerator (743381 / 100000) < 0 := by
  unfold contrastNumerator
  rw [Real.exp_neg]
  have he := inv_lt_inv₀ (Real.exp_pos (743381 / 100000)) (by norm_num : (0 : ℝ) < 1691)
  have h := he.mpr exp_lower_crossing
  linarith

private theorem contrastNumerator_upper : 0 < contrastNumerator (371691 / 50000) := by
  unfold contrastNumerator
  rw [Real.exp_neg]
  have he := inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1693) (Real.exp_pos (371691 / 50000))
  have h := he.mpr exp_upper_crossing
  linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_upper_face_crossing :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      genicPrfBin c 4 2 = genicPrfBin c 4 3 ∧
      (∀ a : ℝ, 0 < a → a < c → genicPrfBin a 4 3 < genicPrfBin a 4 2) ∧
      (∀ a : ℝ, c < a → genicPrfBin a 4 2 < genicPrfBin a 4 3) := by
  have hcont : Continuous contrastNumerator := by unfold contrastNumerator; fun_prop
  obtain ⟨c, hc, hval⟩ := intermediate_value_Icc (by norm_num :
    (743381 / 100000 : ℝ) ≤ 371691 / 50000) hcont.continuousOn
      ⟨contrastNumerator_lower.le, contrastNumerator_upper.le⟩
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 743381 / 100000).trans_le hc.1
  have hc₁ : 743381 / 100000 < c := by
    refine lt_of_le_of_ne hc.1 ?_
    intro h
    exact contrastNumerator_lower.ne (h ▸ hval)
  have hc₂ : c < 371691 / 50000 := by
    refine lt_of_le_of_ne hc.2 ?_
    intro h
    exact contrastNumerator_upper.ne' (h ▸ hval)
  have hj : contrastTilt c = 0 := by
    rw [contrastNumerator_eq_tilt c hc₀] at hval
    exact (mul_eq_zero.mp hval).resolve_left (by positivity)
  have hd (a : ℝ) (ha : 0 < a) : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine ⟨c, hc₁, hc₂, ?_, ?_, ?_⟩
  · have h := genicPrf_four_contrast_tilt c hc₀
    rw [hj, mul_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hd c hc₀).ne')).symm
  · intro a ha hac
    have hneg : contrastTilt a < 0 := hj ▸ contrastTilt_strictMono hac
    have h := genicPrf_four_contrast_tilt a ha
    have hn := mul_neg_of_pos_of_neg (by positivity : 0 < a * Real.exp (-a / 10)) hneg
    rw [← h] at hn
    exact sub_neg.mp ((mul_neg_iff.mp hn).resolve_right fun h' =>
      (not_lt_of_ge (hd a ha).le) h'.1).2
  · intro a hca
    have ha : 0 < a := hc₀.trans hca
    have hpos : 0 < contrastTilt a := hj ▸ contrastTilt_strictMono hca
    have h := genicPrf_four_contrast_tilt a ha
    have hp := mul_pos (by positivity : 0 < a * Real.exp (-a / 10)) hpos
    rw [← h] at hp
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (hd a ha)).mp hp)

private theorem hasDerivAt_cubic (u v w z x : ℝ) :
    HasDerivAt (fun t => u * t ^ 3 + v * t ^ 2 + w * t + z)
      (3 * u * x ^ 2 + 2 * v * x + w) x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  convert ((((hx.pow 3).const_mul u).add ((hx.pow 2).const_mul v)).add
    (hx.const_mul w)).add_const z using 1
  ring

private theorem hasDerivAt_exp_cubic (u v w z x : ℝ) :
    HasDerivAt (fun t => Real.exp t * (u * t ^ 3 + v * t ^ 2 + w * t + z))
      (Real.exp x * (u * x ^ 3 + (v + 3 * u) * x ^ 2 + (w + 2 * v) * x + (z + w))) x := by
  convert (Real.hasDerivAt_exp x).mul (hasDerivAt_cubic u v w z x) using 1
  ring

private theorem genicFour_B_aux_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Real.exp a * (2 * a ^ 2 - 8 * a + 12) - (4 * a + 12) := by
  have h₀ (x : ℝ) : HasDerivAt (fun t => Real.exp t * (2 * t ^ 2 - 8 * t + 12) -
      (4 * t + 12)) (Real.exp x * (2 * x ^ 2 - 4 * x + 4) - 4) x := by
    have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    convert (hasDerivAt_exp_cubic 0 2 (-8) 12 x).sub ((hx.const_mul 4).add_const 12) using 1
    · funext t
      simp only [Pi.sub_apply]
      ring
    · ring
  have h₁ (x : ℝ) : HasDerivAt (fun t => Real.exp t * (2 * t ^ 2 - 4 * t + 4) - 4)
      (Real.exp x * (2 * x ^ 2)) x := by
    convert (hasDerivAt_exp_cubic 0 2 (-4) 4 x).sub_const 4 using 1
    · funext t
      ring
    · ring
  exact Rhone.Analysis.SmcPrime.nonneg_of_hasDerivAt_nonneg (by norm_num) h₀
    (Rhone.Analysis.SmcPrime.nonneg_of_hasDerivAt_nonneg (by norm_num) h₁
      (fun _ _ => by positivity)) a ha

private theorem genicFour_C_aux_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Real.exp a * (a ^ 3 - 12 * a ^ 2 + 60 * a - 120) +
      (a ^ 3 + 12 * a ^ 2 + 60 * a + 120) := by
  have h₀ (x : ℝ) : HasDerivAt
      (fun t => Real.exp t * (t ^ 3 - 12 * t ^ 2 + 60 * t - 120) +
        (t ^ 3 + 12 * t ^ 2 + 60 * t + 120))
      (Real.exp x * (x ^ 3 - 9 * x ^ 2 + 36 * x - 60) + (3 * x ^ 2 + 24 * x + 60)) x := by
    convert (hasDerivAt_exp_cubic 1 (-12) 60 (-120) x).add
      (hasDerivAt_cubic 1 12 60 120 x) using 1
    · funext t
      simp only [Pi.add_apply]
      ring
    · ring
  have h₁ (x : ℝ) : HasDerivAt
      (fun t => Real.exp t * (t ^ 3 - 9 * t ^ 2 + 36 * t - 60) + (3 * t ^ 2 + 24 * t + 60))
      (Real.exp x * (x ^ 3 - 6 * x ^ 2 + 18 * x - 24) + (6 * x + 24)) x := by
    convert (hasDerivAt_exp_cubic 1 (-9) 36 (-60) x).add (hasDerivAt_cubic 0 3 24 60 x) using 1
    · funext t
      simp only [Pi.add_apply]
      ring
    · ring
  have h₂ (x : ℝ) : HasDerivAt
      (fun t => Real.exp t * (t ^ 3 - 6 * t ^ 2 + 18 * t - 24) + (6 * t + 24))
      (Real.exp x * (x ^ 3 - 3 * x ^ 2 + 6 * x - 6) + 6) x := by
    convert (hasDerivAt_exp_cubic 1 (-6) 18 (-24) x).add (hasDerivAt_cubic 0 0 6 24 x) using 1
    · funext t
      simp only [Pi.add_apply]
      ring
    · ring
  have h₃ (x : ℝ) : HasDerivAt
      (fun t => Real.exp t * (t ^ 3 - 3 * t ^ 2 + 6 * t - 6) + 6)
      (Real.exp x * x ^ 3) x := by
    convert (hasDerivAt_exp_cubic 1 (-3) 6 (-6) x).add_const 6 using 1
    · funext t
      ring
    · ring
  exact Rhone.Analysis.SmcPrime.nonneg_of_hasDerivAt_nonneg (by norm_num) h₀
    (Rhone.Analysis.SmcPrime.nonneg_of_hasDerivAt_nonneg (by norm_num) h₁
      (Rhone.Analysis.SmcPrime.nonneg_of_hasDerivAt_nonneg (by norm_num) h₂
        (Rhone.Analysis.SmcPrime.nonneg_of_hasDerivAt_nonneg (by norm_num) h₃
          (fun x hx => mul_nonneg (Real.exp_pos x).le (pow_nonneg hx 3))))) a ha

private theorem integral_quadratic_genic_weight (a u v w : ℝ) (ha : 0 < a) :
    (∫ y in (0 : ℝ)..1, (u + v * y + w * y ^ 2) * (1 - Real.exp (-a * y))) =
      u + v / 2 + w / 3 -
        (a ^ 2 * u + a * v + 2 * w -
          ((u + v + w) * a ^ 2 + (v + 2 * w) * a + 2 * w) * Real.exp (-a)) / a ^ 3 := by
  let P (y : ℝ) := u + v * y + w * y ^ 2
  let Q (y : ℝ) := -P y / a - (v + 2 * w * y) / a ^ 2 - 2 * w / a ^ 3
  let E (y : ℝ) := Real.exp (-a * y)
  have hsplit (y : ℝ) : P y * (1 - E y) = P y - P y * E y := by ring
  change (∫ y in (0 : ℝ)..1, P y * (1 - E y)) = _
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; dsimp [P]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [P, E]; fun_prop)]
  have hpoly : (∫ y in (0 : ℝ)..1, P y) = u + v / 2 + w / 3 := by
    dsimp [P]
    rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [hpoly]
  have hDeriv (y : ℝ) : HasDerivAt (fun z => Q z * E z) (P y * E y) y := by
    have hy : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
    have hP : HasDerivAt P (v + 2 * w * y) y := by
      convert ((hasDerivAt_const y u).add (hy.const_mul v)).add
        ((hy.pow 2).const_mul w) using 1
      ring
    have hQ : HasDerivAt Q (-(v + 2 * w * y) / a - 2 * w / a ^ 2) y := by
      convert ((hP.neg.div_const a).sub
        (((hasDerivAt_const y v).add (hy.const_mul (2 * w))).div_const (a ^ 2))).sub
        (hasDerivAt_const y (2 * w / a ^ 3)) using 1
      ring
    have hE : HasDerivAt E (-a * E y) y := by
      convert (hy.const_mul (-a)).exp using 1
      dsimp [E]
      ring
    convert hQ.mul hE using 1
    dsimp [Q]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hDeriv y)
    (by apply Continuous.intervalIntegrable; dsimp [P, E]; fun_prop)]
  dsimp [Q, P, E]
  norm_num only [mul_one, mul_zero, Real.exp_zero, one_pow, zero_pow, show (2 : ℕ) ≠ 0 by decide]
  field_simp
  ring

private theorem genicFour_linear_bins (a t₁ t₂ t₃ : ℝ) (ha : a ≠ 0) :
    (1 - Real.exp (-a)) * (t₁ * genicPrfBin a 4 1 + t₂ * genicPrfBin a 4 2 +
      t₃ * genicPrfBin a 4 3) =
    ∫ y in (0 : ℝ)..1,
      (4 * t₁ * y ^ 2 + 6 * t₂ * y * (1 - y) + 4 * t₃ * (1 - y) ^ 2) *
        (1 - Real.exp (-a * y)) := by
  have hd : 1 - Real.exp (-a) ≠ 0 :=
    sub_ne_zero.mpr (fun he => ha (neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp he.symm)))
  let g (x : ℝ) := 1 - Real.exp (-a * (1 - x))
  let f₁ (x : ℝ) := (4 * (1 - x) ^ 2) * g x
  let f₂ (x : ℝ) := (6 * x * (1 - x)) * g x
  let f₃ (x : ℝ) := (4 * x ^ 2) * g x
  have h₁ : (1 - Real.exp (-a)) * genicPrfBin a 4 1 = ∫ x in (0 : ℝ)..1, f₁ x := by
    unfold genicPrfBin
    norm_num [ha, Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [f₁, g]
    field_simp
  have h₂ : (1 - Real.exp (-a)) * genicPrfBin a 4 2 = ∫ x in (0 : ℝ)..1, f₂ x := by
    unfold genicPrfBin
    norm_num [ha, Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [f₂, g]
    field_simp
  have h₃ : (1 - Real.exp (-a)) * genicPrfBin a 4 3 = ∫ x in (0 : ℝ)..1, f₃ x := by
    unfold genicPrfBin
    norm_num [ha, Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [f₃, g]
    field_simp
  have hs :
      (1 - Real.exp (-a)) * (t₁ * genicPrfBin a 4 1 + t₂ * genicPrfBin a 4 2 +
        t₃ * genicPrfBin a 4 3) =
      t₁ * ((1 - Real.exp (-a)) * genicPrfBin a 4 1) +
        t₂ * ((1 - Real.exp (-a)) * genicPrfBin a 4 2) +
        t₃ * ((1 - Real.exp (-a)) * genicPrfBin a 4 3) := by ring
  have hfi₁ : IntervalIntegrable (fun x => t₁ * f₁ x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [f₁, g]
    fun_prop
  have hfi₂ : IntervalIntegrable (fun x => t₂ * f₂ x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [f₂, g]
    fun_prop
  have hfi₃ : IntervalIntegrable (fun x => t₃ * f₃ x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [f₃, g]
    fun_prop
  rw [hs, h₁, h₂, h₃, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hfi₁ hfi₂, ← intervalIntegral.integral_add (hfi₁.add hfi₂) hfi₃]
  let f (y : ℝ) := (4 * t₁ * y ^ 2 + 6 * t₂ * y * (1 - y) + 4 * t₃ * (1 - y) ^ 2) *
    (1 - Real.exp (-a * y))
  change _ = ∫ y in (0 : ℝ)..1, f y
  have hchange := intervalIntegral.integral_comp_sub_left
    (f := f) (a := (0 : ℝ)) (b := 1) 1
  norm_num only [sub_self, sub_zero] at hchange
  rw [← hchange]
  apply intervalIntegral.integral_congr
  intro x _
  change t₁ * f₁ x + t₂ * f₂ x + t₃ * f₃ x = f (1 - x)
  dsimp [f₁, f₂, f₃, f, g]
  rw [sub_sub_cancel]
  ring

private theorem genicFour_coefficient_bounds (a : ℝ) (ha : 0 < a) :
    let p₁ := genicPrfBin a 4 1
    let p₂ := genicPrfBin a 4 2
    let p₃ := genicPrfBin a 4 3
    let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
    let B := (p₁ - p₃) / 2
    let C := (p₁ + p₃) / 2 - p₂
    A ≤ 2 ∧ 3 * B ≤ A ∧ 1 / 6 ≤ C := by
  let p₁ := genicPrfBin a 4 1
  let p₂ := genicPrfBin a 4 2
  let p₃ := genicPrfBin a 4 3
  let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
  let B := (p₁ - p₃) / 2
  let C := (p₁ + p₃) / 2 - p₂
  let D := 1 - Real.exp (-a)
  have hD : 0 < D := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hA : D * A = 2 - 2 / a + 2 * Real.exp (-a) / a := by
    have h := genicFour_linear_bins a (1 / 2) (2 / 3) (1 / 2) ha.ne'
    have hpoly (y : ℝ) :
        (4 * (1 / 2 : ℝ) * y ^ 2 + 6 * (2 / 3) * y * (1 - y) + 4 * (1 / 2) * (1 - y) ^ 2) =
          2 + 0 * y + 0 * y ^ 2 := by ring
    simp_rw [hpoly] at h
    rw [integral_quadratic_genic_weight a 2 0 0 ha] at h
    dsimp [D, A, p₁, p₂, p₃]
    rw [show (genicPrfBin a 4 1 + genicPrfBin a 4 3) / 2 + 2 / 3 * genicPrfBin a 4 2 =
      (1 / 2) * genicPrfBin a 4 1 + (2 / 3) * genicPrfBin a 4 2 +
        (1 / 2) * genicPrfBin a 4 3 by ring, h]
    field_simp
    ring
  have hB : D * B = 2 / a - 4 / a ^ 2 + (2 / a + 4 / a ^ 2) * Real.exp (-a) := by
    have h := genicFour_linear_bins a (1 / 2) 0 (-1 / 2) ha.ne'
    have hpoly (y : ℝ) :
        (4 * (1 / 2 : ℝ) * y ^ 2 + 6 * 0 * y * (1 - y) + 4 * (-1 / 2) * (1 - y) ^ 2) =
          -2 + 4 * y + 0 * y ^ 2 := by ring
    simp_rw [hpoly] at h
    rw [integral_quadratic_genic_weight a (-2) 4 0 ha] at h
    dsimp [D, B, p₁, p₃]
    rw [show (genicPrfBin a 4 1 - genicPrfBin a 4 3) / 2 =
      (1 / 2) * genicPrfBin a 4 1 + 0 * genicPrfBin a 4 2 +
        (-1 / 2) * genicPrfBin a 4 3 by ring, h]
    field_simp
    ring
  have hC : D * C = 1 / 3 - 2 / a + 10 / a ^ 2 - 20 / a ^ 3 +
      (2 / a + 10 / a ^ 2 + 20 / a ^ 3) * Real.exp (-a) := by
    have h := genicFour_linear_bins a (1 / 2) (-1) (1 / 2) ha.ne'
    have hpoly (y : ℝ) :
        (4 * (1 / 2 : ℝ) * y ^ 2 + 6 * (-1) * y * (1 - y) + 4 * (1 / 2) * (1 - y) ^ 2) =
          2 + (-10) * y + 10 * y ^ 2 := by ring
    simp_rw [hpoly] at h
    rw [integral_quadratic_genic_weight a 2 (-10) 10 ha] at h
    dsimp [D, C, p₁, p₂, p₃]
    rw [show (genicPrfBin a 4 1 + genicPrfBin a 4 3) / 2 - genicPrfBin a 4 2 =
      (1 / 2) * genicPrfBin a 4 1 + (-1) * genicPrfBin a 4 2 +
        (1 / 2) * genicPrfBin a 4 3 by ring, h]
    field_simp
    ring
  have he : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
    rw [he] at hm
    have hin : 0 ≤ a * D * (2 - A) := by
      calc
        _ = a * (2 * D - D * A) := by ring
        _ = 2 * (1 - (a + 1) * Real.exp (-a)) := by
          rw [hA]
          dsimp [D]
          field_simp
          ring
        _ ≥ 0 := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hin (mul_pos ha hD))
  constructor
  · have hin : 0 ≤ a ^ 2 * D * Real.exp a * (A - 3 * B) := by
      calc
        _ = Real.exp a * (a ^ 2 * (D * A - 3 * (D * B))) := by ring
        _ = Real.exp a * ((2 * a ^ 2 - 8 * a + 12) - (4 * a + 12) * Real.exp (-a)) := by
          rw [hA, hB]
          field_simp
          ring
        _ = Real.exp a * (2 * a ^ 2 - 8 * a + 12) - (4 * a + 12) := by
          rw [mul_sub, mul_left_comm (Real.exp a) (4 * a + 12), he, mul_one]
        _ ≥ 0 := genicFour_B_aux_nonneg ha.le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hin (by positivity))
  · have hin : 0 ≤ 6 * a ^ 3 * D * Real.exp a * (C - 1 / 6) := by
      calc
        _ = Real.exp a * (6 * a ^ 3 * (D * C - D / 6)) := by ring
        _ = Real.exp a * ((a ^ 3 - 12 * a ^ 2 + 60 * a - 120) +
              (a ^ 3 + 12 * a ^ 2 + 60 * a + 120) * Real.exp (-a)) := by
          rw [hC]
          dsimp [D]
          field_simp
          ring
        _ = Real.exp a * (a ^ 3 - 12 * a ^ 2 + 60 * a - 120) +
              (a ^ 3 + 12 * a ^ 2 + 60 * a + 120) := by
          rw [mul_add, mul_left_comm (Real.exp a) (a ^ 3 + 12 * a ^ 2 + 60 * a + 120), he, mul_one]
        _ ≥ 0 := genicFour_C_aux_nonneg ha.le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hin (by positivity))

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_positive_epoch_iff_upper_face (a : ℝ) (ha : 0 < a) :
    (∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
      (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
        genicPrfBin a 4 1 ∧
      (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
        genicPrfBin a 4 2 ∧
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
        genicPrfBin a 4 3) ↔ genicPrfBin a 4 3 < genicPrfBin a 4 2 := by
  rw [genicPrf_four_positive_epoch_overlap_iff]
  let p₁ := genicPrfBin a 4 1
  let p₂ := genicPrfBin a 4 2
  let p₃ := genicPrfBin a 4 3
  let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
  let B := (p₁ - p₃) / 2
  let C := (p₁ + p₃) / 2 - p₂
  change (0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2) ↔ p₃ < p₂
  have hCB : C < B ↔ p₃ < p₂ := by
    change (p₁ + p₃) / 2 - p₂ < (p₁ - p₃) / 2 ↔ _
    constructor <;> intro h <;> linarith
  constructor
  · exact fun h => hCB.mp h.2.1
  · intro hs
    obtain ⟨hAmax, hBA, hCmin⟩ := genicFour_coefficient_bounds a ha
    change A ≤ 2 at hAmax
    change 3 * B ≤ A at hBA
    change 1 / 6 ≤ C at hCmin
    have hC : 0 < C := (by norm_num : (0 : ℝ) < 1 / 6).trans_le hCmin
    have hcb := hCB.mpr hs
    have hb := hC.trans hcb
    have hba : B < A := by linarith
    have hA := hb.trans hba
    refine ⟨hC, hcb, hba, ?_⟩
    have hq : B ≤ A / 3 := by linarith
    have hAsq : A ^ 2 ≤ 4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hAmax) (show 0 ≤ 2 + A by positivity)]
    have hCsq : (1 : ℝ) / 36 ≤ C ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hCmin) (show 0 ≤ C + 1 / 6 by positivity)]
    calc
      B ^ 5 ≤ (A / 3) ^ 5 := pow_le_pow_left₀ hb.le hq _
      _ = A ^ 3 * (A ^ 2 / 243) := by ring
      _ < A ^ 3 * C ^ 2 := by
        apply mul_lt_mul_of_pos_left _ (pow_pos hA _)
        linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_positive_epoch_threshold :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ a : ℝ, 0 < a →
        ((∃ (K : ℕ) (b s : ℕ → ℝ), IsEpochSchedule K b s ∧
          (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
            genicPrfBin a 4 1 ∧
          (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
            genicPrfBin a 4 2 ∧
          (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
            genicPrfBin a 4 3) ↔ a < c) := by
  obtain ⟨c, hc₁, hc₂, hc, hbelow, habove⟩ := genicPrf_four_upper_face_crossing
  refine ⟨c, hc₁, hc₂, fun a ha => (genicPrf_four_positive_epoch_iff_upper_face a ha).trans ?_⟩
  constructor
  · intro hs
    rcases lt_trichotomy a c with h | rfl | h
    · exact h
    · exfalso
      exact (ne_of_lt hs) hc.symm
    · exact False.elim ((not_lt_of_gt (habove a h)) hs)
  · exact hbelow a ha

private noncomputable def monomialCoeff (b : ℝ) (n : ℕ) : ℝ :=
  b ^ (n + 1) / ((n + 1).factorial : ℝ)

private theorem monomialCoeff_hasSum (b : ℝ) : HasSum (monomialCoeff b) (Real.exp b - 1) := by
  change HasSum (fun n : ℕ => b ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp b - 1)
  apply (hasSum_nat_add_iff (f := fun n : ℕ => b ^ n / (n.factorial : ℝ))
    (g := Real.exp b - 1) 1).mpr
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    sub_add_cancel]
  simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, Function.comp_apply]
    using (Real.summable_pow_div_factorial b).hasSum

private theorem intervalIntegral_genic_monomial (b : ℝ) (hb : 0 < b) (k : ℕ) :
    HasSum (fun n : ℕ => monomialCoeff b n / (n + k + 2 : ℕ))
      (∫ y in (0 : ℝ)..1, y ^ k * (Real.exp (b * y) - 1)) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f (n : ℕ) (y : ℝ) := monomialCoeff b n * y ^ (n + k + 1)
  have hpos (n : ℕ) : 0 < monomialCoeff b n := by unfold monomialCoeff; positivity
  have hterm (n : ℕ) : ∫ y, f n y ∂μ = monomialCoeff b n / (n + k + 2 : ℕ) := by
    change (∫ y in Set.Ioc (0 : ℝ) 1, f n y) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  have hf (n : ℕ) : Integrable (f n) μ := by
    apply (Continuous.intervalIntegrable ?_ 0 1).1
    dsimp [f]
    fun_prop
  have hfnonneg (n : ℕ) : ∀ᵐ y ∂μ, 0 ≤ f n y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    dsimp [f]
    exact mul_nonneg (hpos n).le (pow_nonneg hy.1.le _)
  have hfnorm (n : ℕ) : ∫ y, ‖f n y‖ ∂μ = monomialCoeff b n / (n + k + 2 : ℕ) := by
    rw [← hterm n]
    apply integral_congr_ae
    filter_upwards [hfnonneg n] with y hy
    exact Real.norm_of_nonneg hy
  have hsum : Summable (fun n : ℕ => monomialCoeff b n / (n + k + 2 : ℕ)) := by
    apply (monomialCoeff_hasSum b).summable.of_nonneg_of_le
    · intro n
      exact div_nonneg (hpos n).le (by positivity)
    · intro n
      exact div_le_self (hpos n).le (by exact_mod_cast (show 1 ≤ n + k + 2 by omega))
  convert hsum.hasSum using 1
  symm
  have htsum := integral_tsum_of_summable_integral_norm hf (by simpa only [hfnorm] using hsum)
  simp_rw [hterm] at htsum
  rw [htsum, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hm := (monomialCoeff_hasSum (b * y)).mul_left (y ^ k)
  have he (n : ℕ) : y ^ k * monomialCoeff (b * y) n = f n y := by
    dsimp [monomialCoeff, f]
    rw [mul_pow, show n + k + 1 = n + 1 + k by omega, pow_add]
    ring
  simp_rw [he] at hm
  exact hm.tsum_eq

private noncomputable def monomialA (n : ℕ) : ℝ := 2 / ((n : ℝ) + 2)

private noncomputable def monomialB (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3))

private noncomputable def monomialC (n : ℕ) : ℝ :=
  2 * (((n : ℝ) + 1) ^ 2 + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4))

private theorem monomial_strict_cone (n : ℕ) :
    0 < monomialC n ∧ monomialC n < monomialB n ∧
      monomialB n < monomialA n ∧ monomialB n ^ 5 < monomialA n ^ 3 * monomialC n ^ 2 := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 ≤ m := by linarith
  have ha : monomialA n = 2 / (m + 1) := by
    dsimp [monomialA, m]
    ring
  have hb : monomialB n = 2 * m / ((m + 1) * (m + 2)) := by
    dsimp [monomialB, m]
    ring
  have hc : monomialC n = 2 * (m ^ 2 + 1) / ((m + 1) * (m + 2) * (m + 3)) := by
    dsimp [monomialC, m]
    ring
  rw [ha, hb, hc]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hp : (2 * (m ^ 2 + 1)) < 2 * m * (m + 3) := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_right hp (show 0 < (m + 1) * (m + 2) by positivity)]
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos (show (0 : ℝ) < 4 by norm_num) (show 0 < m + 1 by positivity)]
  · apply sub_pos.mp
    have he :
        (2 / (m + 1)) ^ 3 * (2 * (m ^ 2 + 1) / ((m + 1) * (m + 2) * (m + 3))) ^ 2 -
          (2 * m / ((m + 1) * (m + 2))) ^ 5 =
        32 * (5 * m ^ 5 + 20 * m ^ 4 + 25 * m ^ 3 + 22 * m ^ 2 + 12 * m + 8) /
          ((m + 1) ^ 5 * (m + 2) ^ 5 * (m + 3) ^ 2) := by
      field_simp
      ring
    rw [he]
    positivity

private theorem strict_moment_tangent {A B C : ℝ}
    (hC : 0 < C) (hCB : C < B) (hBA : B < A) (hpoly : B ^ 5 < A ^ 3 * C ^ 2)
    {q : ℝ} (hq : 0 ≤ q) :
    0 < 2 * C - 5 * q ^ 3 * B + 3 * q ^ 5 * A := by
  have hb := hC.trans hCB
  have ha := hb.trans hBA
  let z := Real.sqrt (B / A)
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hb ha)
  have hBz : B = A * z ^ 2 := by
    dsimp [z]
    rw [Real.sq_sqrt (div_pos hb ha).le]
    field_simp
  have hCz : A * z ^ 5 < C := by
    apply (sq_lt_sq₀ (by positivity) hC.le).mp
    apply (mul_lt_mul_iff_of_pos_left (pow_pos ha 3)).mp
    convert hpoly using 1
    rw [hBz]
    ring
  have h :
      2 * C - 5 * q ^ 3 * B + 3 * q ^ 5 * A =
        2 * (C - A * z ^ 5) +
        A * (z - q) ^ 2 * (2 * z ^ 3 + 4 * q * z ^ 2 + 6 * q ^ 2 * z + 3 * q ^ 3) := by
    rw [hBz]
    ring
  rw [h]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sub_pos.mpr hCz)) (by positivity)

private theorem strict_momentCone_of_hasSum {A B C : ℝ} {m : ℕ → ℝ}
    (hm : ∀ n, 0 < m n)
    (hA : HasSum (fun n => m n * monomialA n) A)
    (hB : HasSum (fun n => m n * monomialB n) B)
    (hC : HasSum (fun n => m n * monomialC n) C) :
    0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2 := by
  have hposSum {u : ℕ → ℝ} {U : ℝ} (hh : HasSum u U) (hu : ∀ n, 0 < u n) : 0 < U := by
    rw [← hh.tsum_eq]
    exact hh.summable.tsum_pos (fun n => (hu n).le) 0 (hu 0)
  have hc : 0 < C := hposSum hC fun n => mul_pos (hm n) (monomial_strict_cone n).1
  have hcb : C < B := sub_pos.mp (hposSum (hB.sub hC) fun n => by
    rw [← mul_sub]
    exact mul_pos (hm n) (sub_pos.mpr (monomial_strict_cone n).2.1))
  have hba : B < A := sub_pos.mp (hposSum (hA.sub hB) fun n => by
    rw [← mul_sub]
    exact mul_pos (hm n) (sub_pos.mpr (monomial_strict_cone n).2.2.1))
  have hb := hc.trans hcb
  have ha := hb.trans hba
  let q := Real.sqrt (B / A)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hbq : B = A * q ^ 2 := by
    dsimp [q]
    rw [Real.sq_sqrt (div_pos hb ha).le]
    field_simp
  have hh := (((hC.mul_left 2).sub (hB.mul_left (5 * q ^ 3))).add (hA.mul_left (3 * q ^ 5)))
  have htan : 0 < 2 * C - 5 * q ^ 3 * B + 3 * q ^ 5 * A := hposSum hh fun n => by
    obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := monomial_strict_cone n
    have hi := strict_moment_tangent hu₁ hu₂ hu₃ hu₄ hq
    have he : 2 * (m n * monomialC n) - (5 * q ^ 3) * (m n * monomialB n) +
        (3 * q ^ 5) * (m n * monomialA n) =
        m n * (2 * monomialC n - 5 * q ^ 3 * monomialB n + 3 * q ^ 5 * monomialA n) := by ring
    change 0 < 2 * (m n * monomialC n) - (5 * q ^ 3) * (m n * monomialB n) +
        (3 * q ^ 5) * (m n * monomialA n)
    rw [he]
    exact mul_pos (hm n) hi
  have hcq : A * q ^ 5 < C := by
    rw [hbq] at htan
    linarith
  refine ⟨hc, hcb, hba, ?_⟩
  rw [hbq, show (A * q ^ 2) ^ 5 = A ^ 3 * (A * q ^ 5) ^ 2 by ring]
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by positivity) hc.le).mpr hcq) (pow_pos ha _)

private theorem genicFour_negative_linear_bins (b t₁ t₂ t₃ : ℝ) (hb : 0 < b) :
    (Real.exp b - 1) * (t₁ * genicPrfBin (-b) 4 1 + t₂ * genicPrfBin (-b) 4 2 +
      t₃ * genicPrfBin (-b) 4 3) =
    ∫ y in (0 : ℝ)..1,
      (4 * t₁ * y ^ 2 + 6 * t₂ * y * (1 - y) + 4 * t₃ * (1 - y) ^ 2) *
        (Real.exp (b * y) - 1) := by
  have h := congrArg Neg.neg (genicFour_linear_bins (-b) t₁ t₂ t₃ (neg_ne_zero.mpr hb.ne'))
  simp only [neg_neg] at h
  rw [← intervalIntegral.integral_neg] at h
  calc
    _ = -((1 - Real.exp b) * (t₁ * genicPrfBin (-b) 4 1 + t₂ * genicPrfBin (-b) 4 2 +
      t₃ * genicPrfBin (-b) 4 3)) := by ring
    _ = _ := by
      rw [h]
      apply intervalIntegral.integral_congr
      intro y _
      ring

private theorem genicFour_negative_moments (b : ℝ) (hb : 0 < b) :
    let p₁ := genicPrfBin (-b) 4 1
    let p₂ := genicPrfBin (-b) 4 2
    let p₃ := genicPrfBin (-b) 4 3
    let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
    let B := (p₁ - p₃) / 2
    let C := (p₁ + p₃) / 2 - p₂
    0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2 := by
  let p₁ := genicPrfBin (-b) 4 1
  let p₂ := genicPrfBin (-b) 4 2
  let p₃ := genicPrfBin (-b) 4 3
  let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
  let B := (p₁ - p₃) / 2
  let C := (p₁ + p₃) / 2 - p₂
  let D := Real.exp b - 1
  have hD : 0 < D := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  let E (y : ℝ) := Real.exp (b * y) - 1
  let v (k : ℕ) := ∫ y in (0 : ℝ)..1, y ^ k * E y
  have hI (k : ℕ) : IntervalIntegrable (fun y : ℝ => y ^ k * E y) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [E]
    fun_prop
  have hAint : D * A = 2 * v 0 := by
    have h := genicFour_negative_linear_bins b (1 / 2) (2 / 3) (1 / 2) hb
    change D * ((1 / 2) * p₁ + (2 / 3) * p₂ + (1 / 2) * p₃) = _ at h
    rw [show A = (1 / 2) * p₁ + (2 / 3) * p₂ + (1 / 2) * p₃ by dsimp [A]; ring, h]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    change _ = 2 * (y ^ 0 * E y)
    dsimp [E]
    ring
  have hBint : D * B = 4 * v 1 - 2 * v 0 := by
    have h := genicFour_negative_linear_bins b (1 / 2) 0 (-1 / 2) hb
    change D * ((1 / 2) * p₁ + 0 * p₂ + (-1 / 2) * p₃) = _ at h
    rw [show B = (1 / 2) * p₁ + 0 * p₂ + (-1 / 2) * p₃ by dsimp [B]; ring, h]
    dsimp only [v]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hI 1).const_mul 4) ((hI 0).const_mul 2)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [E]
    ring
  have hCint : D * C = 2 * v 0 - 10 * v 1 + 10 * v 2 := by
    have h := genicFour_negative_linear_bins b (1 / 2) (-1) (1 / 2) hb
    change D * ((1 / 2) * p₁ + (-1) * p₂ + (1 / 2) * p₃) = _ at h
    rw [show C = (1 / 2) * p₁ + (-1) * p₂ + (1 / 2) * p₃ by dsimp [C]; ring, h]
    dsimp only [v]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hI 0).const_mul 2) ((hI 1).const_mul 10),
      ← intervalIntegral.integral_add (((hI 0).const_mul 2).sub ((hI 1).const_mul 10))
        ((hI 2).const_mul 10)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [E]
    ring
  have hs (k : ℕ) :
      HasSum (fun n : ℕ => monomialCoeff b n / (n + k + 2 : ℕ)) (v k) :=
    intervalIntegral_genic_monomial b hb k
  have hA : HasSum (fun n => monomialCoeff b n * monomialA n) (D * A) := by
    rw [hAint]
    convert (hs 0).mul_left 2 using 1
    funext n
    norm_num [monomialA, Nat.cast_add]
    ring
  have hB : HasSum (fun n => monomialCoeff b n * monomialB n) (D * B) := by
    rw [hBint]
    convert ((hs 1).mul_left 4).sub ((hs 0).mul_left 2) using 1
    funext n
    norm_num [monomialB, Nat.cast_add]
    field_simp
    ring
  have hC : HasSum (fun n => monomialCoeff b n * monomialC n) (D * C) := by
    rw [hCint]
    convert (((hs 0).mul_left 2).sub ((hs 1).mul_left 10)).add ((hs 2).mul_left 10) using 1
    funext n
    norm_num [monomialC, Nat.cast_add]
    field_simp
    ring
  obtain ⟨hC0, hCB, hBA, hpoly⟩ := strict_momentCone_of_hasSum
    (fun n => by unfold monomialCoeff; positivity) hA hB hC
  change 0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2
  refine ⟨(mul_pos_iff_of_pos_left hD).mp hC0, (mul_lt_mul_iff_of_pos_left hD).mp hCB,
    (mul_lt_mul_iff_of_pos_left hD).mp hBA, ?_⟩
  have he : (D * A) ^ 3 * (D * C) ^ 2 = D ^ 5 * (A ^ 3 * C ^ 2) := by ring
  rw [he, mul_pow] at hpoly
  exact (mul_lt_mul_iff_of_pos_left (pow_pos hD 5)).mp hpoly

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_negative_epoch_overlap (a : ℝ) (ha : a < 0) :
    ∃ (K : ℕ) (c s : ℕ → ℝ), IsEpochSchedule K c s ∧
      (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
        genicPrfBin a 4 1 ∧
      (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
        genicPrfBin a 4 2 ∧
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c s) 1) =
        genicPrfBin a 4 3 := by
  apply (genicPrf_four_positive_epoch_overlap_iff a).mpr
  simpa only [neg_neg] using genicFour_negative_moments (-a) (neg_pos.mpr ha)

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_epoch_threshold :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ a : ℝ,
        ((∃ (K : ℕ) (b s : ℕ → ℝ), IsEpochSchedule K b s ∧
          (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
            genicPrfBin a 4 1 ∧
          (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
            genicPrfBin a 4 2 ∧
          (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
            genicPrfBin a 4 3) ↔ a < c) := by
  obtain ⟨c, hc₁, hc₂, hpositive⟩ := genicPrf_four_positive_epoch_threshold
  have hc : 0 < c := (by norm_num : (0 : ℝ) < 743381 / 100000).trans hc₁
  refine ⟨c, hc₁, hc₂, fun a => ?_⟩
  rcases lt_trichotomy a 0 with h | rfl | h
  · exact iff_of_true (genicPrf_four_negative_epoch_overlap a h) (h.trans hc)
  · apply iff_of_true _ hc
    apply (genicPrf_four_positive_epoch_overlap_iff 0).mpr
    rw [genicPrfBin_zero (n := 4) (i := 1) (by decide) (by decide),
      genicPrfBin_zero (n := 4) (i := 2) (by decide) (by decide),
      genicPrfBin_zero (n := 4) (i := 3) (by decide) (by decide)]
    norm_num
  · exact hpositive a h

end Rhone.Statistics.Identifiability
