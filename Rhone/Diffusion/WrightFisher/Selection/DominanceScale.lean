/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Analysis.SmcPrimeTwoSampleFormulas
public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wright–Fisher scale for diploid viability selection with dominance

Source: durrett2008, 7.13–7.14, pp. 265–266. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set

noncomputable def wfDominanceDrift (gamma h x : ℝ) : ℝ :=
  gamma * x * (1 - x) * (h + (1 - 2 * h) * x)

noncomputable def wfDominanceGenerator (gamma h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wfDriftGenerator (wfDominanceDrift gamma h) f x

noncomputable def wfDominanceScaleDensity (gamma h y : ℝ) : ℝ :=
  Real.exp (-gamma * (2 * h * y + (1 - 2 * h) * y ^ 2))

noncomputable def wfDominanceScale (gamma h x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, wfDominanceScaleDensity gamma h y) /
    ∫ y in (0 : ℝ)..1, wfDominanceScaleDensity gamma h y

private theorem continuous_wfDominanceScaleDensity (gamma h : ℝ) :
    Continuous (wfDominanceScaleDensity gamma h) := by
  unfold wfDominanceScaleDensity
  fun_prop

private theorem wfDominanceScaleDensity_integral_pos (gamma h : ℝ) :
    0 < ∫ y in (0 : ℝ)..1, wfDominanceScaleDensity gamma h y := by
  apply intervalIntegral.integral_pos zero_lt_one
    (continuous_wfDominanceScaleDensity _ _).continuousOn
  · exact fun y _ => (Real.exp_pos _).le
  · exact ⟨1 / 2, by constructor <;> norm_num, Real.exp_pos _⟩

private theorem hasDerivAt_wfDominanceScale (gamma h x : ℝ) :
    HasDerivAt (wfDominanceScale gamma h)
      (wfDominanceScaleDensity gamma h x /
        ∫ y in (0 : ℝ)..1, wfDominanceScaleDensity gamma h y) x := by
  have hc := continuous_wfDominanceScaleDensity gamma h
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _

private theorem hasDerivAt_wfDominanceScaleDensity (gamma h x : ℝ) :
    HasDerivAt (wfDominanceScaleDensity gamma h)
      (-2 * gamma * (h + (1 - 2 * h) * x) * wfDominanceScaleDensity gamma h x) x := by
  have hd := ((((hasDerivAt_id x).const_mul (2 * h)).add
    ((hasDerivAt_pow 2 x).const_mul (1 - 2 * h))).const_mul (-gamma)).exp
  refine hd.congr_deriv ?_
  unfold wfDominanceScaleDensity
  simp only [Pi.add_apply, id_eq, Nat.reduceSub, pow_one]
  ring

@[simp] theorem wfDominanceScale_zero (gamma h : ℝ) : wfDominanceScale gamma h 0 = 0 := by
  simp [wfDominanceScale]

@[simp] theorem wfDominanceScale_one (gamma h : ℝ) : wfDominanceScale gamma h 1 = 1 := by
  unfold wfDominanceScale
  exact div_self (wfDominanceScaleDensity_integral_pos gamma h).ne'

theorem wfDominanceScale_smooth (gamma h : ℝ) :
    ContDiff ℝ 2 (wfDominanceScale gamma h) ∧
      ∀ x : ℝ, 0 < deriv (wfDominanceScale gamma h) x := by
  have hd : deriv (wfDominanceScale gamma h) = fun y => wfDominanceScaleDensity gamma h y /
      ∫ z in (0 : ℝ)..1, wfDominanceScaleDensity gamma h z :=
    funext fun y => (hasDerivAt_wfDominanceScale gamma h y).deriv
  refine ⟨?_, fun x => ?_⟩
  · apply (contDiff_succ_iff_deriv (n := 1)).2
    refine ⟨fun x => (hasDerivAt_wfDominanceScale gamma h x).differentiableAt, by norm_num, ?_⟩
    rw [hd]
    unfold wfDominanceScaleDensity
    fun_prop
  · rw [hd]
    exact div_pos (Real.exp_pos _) (wfDominanceScaleDensity_integral_pos _ _)

theorem wfDominanceGenerator_scale (gamma h x : ℝ) :
    wfDominanceGenerator gamma h (wfDominanceScale gamma h) x = 0 := by
  have hd : deriv (wfDominanceScale gamma h) = fun y => wfDominanceScaleDensity gamma h y /
      ∫ z in (0 : ℝ)..1, wfDominanceScaleDensity gamma h z :=
    funext fun y => (hasDerivAt_wfDominanceScale gamma h y).deriv
  rw [wfDominanceGenerator, wfDriftGenerator, wfDominanceDrift, wfGenerator, hd,
    ((hasDerivAt_wfDominanceScaleDensity gamma h x).div_const _).deriv]
  ring

private theorem dominant_total_le :
    (∫ y in (0 : ℝ)..1, wfDominanceScaleDensity 1 1 y) ≤ 3 / 5 := by
  let p : ℝ → ℝ := fun y => 1 - (2 * y - y ^ 2) + (2 * y - y ^ 2) ^ 2 / 2
  let P : ℝ → ℝ := fun y => y - y ^ 2 + y ^ 3 - y ^ 4 / 2 + y ^ 5 / 10
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hP (y : ℝ) : HasDerivAt P (p y) y := by
    have hd := ((((hasDerivAt_id y).sub (hasDerivAt_pow 2 y)).add
      (hasDerivAt_pow 3 y)).sub ((hasDerivAt_pow 4 y).div_const 2)).add
        ((hasDerivAt_pow 5 y).div_const 10)
    refine hd.congr_deriv ?_
    dsimp [p]
    ring
  have hint : (∫ y in (0 : ℝ)..1, p y) = 3 / 5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hP y)
      (hp.intervalIntegrable _ _)]
    norm_num [P]
  rw [← hint]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_wfDominanceScaleDensity _ _).intervalIntegrable _ _) (hp.intervalIntegrable _ _)
  intro y hy
  have hnonneg := mul_nonneg hy.1 (show 0 ≤ 2 - y by linarith [hy.2])
  have he := Rhone.Analysis.SmcPrime.exp_neg_le_order_two
    (show 0 ≤ 2 * y - y ^ 2 by nlinarith only [hnonneg])
  have hd : wfDominanceScaleDensity 1 1 y = Real.exp (-(2 * y - y ^ 2)) := by
    unfold wfDominanceScaleDensity
    congr 1
    ring
  simpa only [p, hd] using he

private theorem recessive_total_ge :
    26 / 35 ≤ (∫ y in (0 : ℝ)..1, wfDominanceScaleDensity 1 0 y) := by
  let p : ℝ → ℝ := fun y => 1 - y ^ 2 + y ^ 4 / 2 - y ^ 6 / 6
  let P : ℝ → ℝ := fun y => y - y ^ 3 / 3 + y ^ 5 / 10 - y ^ 7 / 42
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hP (y : ℝ) : HasDerivAt P (p y) y := by
    have hd := (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
        ((hasDerivAt_pow 5 y).div_const 10)).sub ((hasDerivAt_pow 7 y).div_const 42)
    refine hd.congr_deriv ?_
    dsimp [p]
    ring
  have hint : (∫ y in (0 : ℝ)..1, p y) = 26 / 35 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hP y)
      (hp.intervalIntegrable _ _)]
    norm_num [P]
  rw [← hint]
  apply intervalIntegral.integral_mono_on (by norm_num) (hp.intervalIntegrable _ _)
    ((continuous_wfDominanceScaleDensity _ _).intervalIntegrable _ _)
  intro y _
  have he := Rhone.Analysis.SmcPrime.order_three_le_exp_neg (sq_nonneg y)
  have hd : wfDominanceScaleDensity 1 0 y = Real.exp (-(y ^ 2)) := by
    unfold wfDominanceScaleDensity
    congr 1
    ring
  rw [hd]
  unfold p
  convert he using 1
  ring

private theorem complement_wfDominanceScale (gamma h x : ℝ) :
    1 - wfDominanceScale gamma h x =
      (∫ y in x..1, wfDominanceScaleDensity gamma h y) /
        ∫ y in (0 : ℝ)..1, wfDominanceScaleDensity gamma h y := by
  have hc := continuous_wfDominanceScaleDensity gamma h
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 x) (hc.intervalIntegrable x 1)
  unfold wfDominanceScale
  field_simp [ne_of_gt (wfDominanceScaleDensity_integral_pos gamma h)]
  linarith only [hadd]

theorem wfDominanceScale_haldane_counterexample :
    wfDominanceScale 1 1 (9 / 10) < wfDominanceScale 1 0 (9 / 10) := by
  have hD : Real.exp (-1) / 10 ≤
      ∫ y in (9 / 10 : ℝ)..1, wfDominanceScaleDensity 1 1 y := by
    calc
      _ = ∫ _y in (9 / 10 : ℝ)..1, Real.exp (-1) := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (continuous_const.intervalIntegrable _ _)
          ((continuous_wfDominanceScaleDensity _ _).intervalIntegrable _ _)
        intro y _
        unfold wfDominanceScaleDensity
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (1 - y)])
  have hR : (∫ y in (9 / 10 : ℝ)..1, wfDominanceScaleDensity 1 0 y) ≤
      Real.exp (-(81 / 100)) / 10 := by
    calc
      _ ≤ ∫ _y in (9 / 10 : ℝ)..1, Real.exp (-(81 / 100)) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_wfDominanceScaleDensity _ _).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro y hy
        unfold wfDominanceScaleDensity
        have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (9 / 10 : ℝ)) hy.1 2
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = _ := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
  have hlo : Real.exp (-1) / 6 ≤ 1 - wfDominanceScale 1 1 (9 / 10) := by
    rw [complement_wfDominanceScale, le_div_iff₀ (wfDominanceScaleDensity_integral_pos _ _)]
    refine (mul_le_mul_of_nonneg_left dominant_total_le (by positivity)).trans ?_
    linarith only [hD]
  have hhi : 1 - wfDominanceScale 1 0 (9 / 10) ≤ 7 / 52 * Real.exp (-(81 / 100)) := by
    rw [complement_wfDominanceScale, div_le_iff₀ (wfDominanceScaleDensity_integral_pos _ _)]
    refine hR.trans ?_
    have hh := mul_le_mul_of_nonneg_left recessive_total_ge
      (show 0 ≤ 7 / 52 * Real.exp (-(81 / 100)) by positivity)
    linarith only [hh]
  have he : (81 / 100) * Real.exp (-(81 / 100)) ≤ Real.exp (-1) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(19 / 100)))
      (Real.exp_pos (-(81 / 100))).le
    rw [← Real.exp_add] at h
    convert h using 1 <;> norm_num
  have hgap : 7 / 52 * Real.exp (-(81 / 100)) < Real.exp (-1) / 6 := by
    linarith only [he, Real.exp_pos (-(81 / 100))]
  linarith only [hlo, hhi, hgap]

end Rhone.Diffusion
