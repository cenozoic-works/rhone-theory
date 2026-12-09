/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.ScaleBound
public import Rhone.Statistics.Identifiability.PositiveGammaTransforms

/-!
# A positive Gamma mixture for Tajima's denominator

For positive coefficients `e1` and `e2`, factor the variance estimate on the
nonzero count sector as `(1+m) * (e1+e2*m)`, where `m = S-1`.
The two factors give independent shape-one-half Gamma Laplace transforms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rhone.Statistics

open Finset Coalescent
open Rhone.Statistics.Identifiability.ErlangApproximation

noncomputable section

abbrev TajimaGammaTime := Rhone.Algebra.Identifiability.ErlangApproximation.PositiveTime

/-- The shape is one half for both factors and the rates are `1` and `e1/e2`. -/
def tajimaGammaMeasure (e1 e2 : ℝ) : Measure (TajimaGammaTime × TajimaGammaTime) :=
  (positiveGamma (1/2) 1).prod (positiveGamma (1/2) (e1/e2))

theorem tajimaGammaMeasure_probability {e1 e2 : ℝ} (he1 : 0 < e1) (he2 : 0 < e2) :
    IsProbabilityMeasure (tajimaGammaMeasure e1 e2) := by
  unfold tajimaGammaMeasure
  let _ : IsProbabilityMeasure (positiveGamma (1/2) 1) :=
    positiveGamma_probability (by norm_num) zero_lt_one
  let _ : IsProbabilityMeasure (positiveGamma (1/2) (e1/e2)) :=
    positiveGamma_probability (by norm_num) (div_pos he1 he2)
  infer_instance

def tajimaGammaDecay (u : TajimaGammaTime × TajimaGammaTime) : ℝ :=
  Real.exp (-((u.1 : ℝ) + (u.2 : ℝ)))

theorem tajimaGammaDecay_mem (u : TajimaGammaTime × TajimaGammaTime) :
    tajimaGammaDecay u ∈ Set.Ioo 0 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    (add_pos u.1.property u.2.property))⟩

theorem measurable_tajimaGammaDecay : Measurable tajimaGammaDecay := by
  unfold tajimaGammaDecay
  fun_prop

theorem tajimaGamma_moment {e1 e2 : ℝ} (he1 : 0 < e1) (he2 : 0 < e2) (m : ℕ) :
    (∫ u, tajimaGammaDecay u ^ m ∂tajimaGammaMeasure e1 e2) =
      Real.sqrt (1 / (1 + (m : ℝ))) * Real.sqrt ((e1/e2) / (e1/e2 + (m : ℝ))) := by
  let _ : IsProbabilityMeasure (positiveGamma (1/2) 1) :=
    positiveGamma_probability (by norm_num) zero_lt_one
  let _ : IsProbabilityMeasure (positiveGamma (1/2) (e1/e2)) :=
    positiveGamma_probability (by norm_num) (div_pos he1 he2)
  unfold tajimaGammaMeasure
  have hf (u : TajimaGammaTime × TajimaGammaTime) :
      tajimaGammaDecay u ^ m =
        Real.exp (-(m : ℝ) * (u.1 : ℝ)) * Real.exp (-(m : ℝ) * (u.2 : ℝ)) := by
    unfold tajimaGammaDecay
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hf]
  rw [integral_prod_mul (fun t : TajimaGammaTime => Real.exp (-(m : ℝ) * t))
      (fun t : TajimaGammaTime => Real.exp (-(m : ℝ) * t)),
    positiveGamma_laplace (by norm_num) zero_lt_one (Nat.cast_nonneg m),
    positiveGamma_laplace (by norm_num) (div_pos he1 he2) (Nat.cast_nonneg m)]
  simp only [Real.sqrt_eq_rpow]

private theorem gamma_scalar {e1 e2 m : ℝ} (he1 : 0 < e1) (he2 : 0 < e2)
    (hm : 0 ≤ m) :
    (Real.sqrt (1/(1+m)) * Real.sqrt ((e1/e2)/(e1/e2+m))) / Real.sqrt e1 =
      1 / Real.sqrt (e1*(m+1) + e2*(m+1)*((m+1)-1)) := by
  have hx : 0 < (1 : ℝ) + m := by positivity
  have hy : 0 < e1/e2 + m := add_pos_of_pos_of_nonneg (div_pos he1 he2) hm
  have hv : 0 < e1*(m+1) + e2*(m+1)*((m+1)-1) := by
    rw [add_sub_cancel_right]
    positivity
  have he : (1 / (1+m) * ((e1/e2)/(e1/e2+m))) / e1 =
      1 / (e1*(m+1) + e2*(m+1)*((m+1)-1)) := by
    apply (eq_div_iff hv.ne').2
    field_simp [hx.ne', hy.ne', he1.ne', he2.ne']
    ring
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity), he,
    Real.sqrt_div (by positivity), Real.sqrt_one]

abbrev TajimaGammaMarkedSample (n : ℕ) := KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)

private def siteCount {n : ℕ} (x : TajimaGammaMarkedSample n) : ℕ := ∑ b, x.2 b

private theorem measurable_siteCount (n : ℕ) : Measurable (@siteCount n) := by
  unfold siteCount
  fun_prop

private theorem siteCount_cast {n : ℕ} (x : TajimaGammaMarkedSample n) :
    (siteCount x : ℝ) = markedKingmanSegregating n x := by
  unfold siteCount markedKingmanSegregating
  push_cast
  rfl

private theorem numerator_zero_of_siteCount_zero {n : ℕ} (x : TajimaGammaMarkedSample n) (hx : siteCount x = 0) :
    markedKingmanTajimaNumerator n x = 0 := by
  have hcount := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (show ∑ b, x.2 b = 0 from hx)
  have hm (b : KingmanMutationBranch n) : x.2 b = 0 := hcount b (mem_univ b)
  unfold markedKingmanTajimaNumerator markedKingmanWatterson markedKingmanPi
  rw [← siteCount_cast, hx]
  simp [hm]

/-- Exact samplewise mixture, including the library's zero value at no segregating sites. -/
theorem markedKingmanTajimaD_gamma_mixture {n : ℕ} (hn : 4 ≤ n) (x : TajimaGammaMarkedSample n) :
    markedKingmanTajimaD n x =
      (1 / Real.sqrt (tajimaE1 n : ℝ)) *
        (∫ u, markedKingmanTajimaNumerator n x * tajimaGammaDecay u ^ ((∑ b, x.2 b) - 1)
          ∂tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n)) := by
  change markedKingmanTajimaD n x =
    _ * (∫ u, markedKingmanTajimaNumerator n x * tajimaGammaDecay u ^ (siteCount x - 1)
      ∂tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n))
  rcases h : siteCount x with _ | j
  · have hs := siteCount_cast x
    rw [h] at hs
    rw [markedKingmanTajimaD, ← hs, Nat.cast_zero, tajimaD_zero_segregating,
      numerator_zero_of_siteCount_zero x h]
    simp
  · have hcast : markedKingmanSegregating n x = (j : ℝ) + 1 := by
      rw [← siteCount_cast, h, Nat.cast_succ]
    rw [Nat.succ_sub_one, integral_const_mul,
      tajimaGamma_moment (tajimaE1_pos hn) (tajimaE2_pos hn), markedKingmanTajimaD_eq,
      markedKingmanTajimaVarianceEstimate_eq, tajimaVarianceEstimate, hcast]
    let a := (tajimaE1 n : ℝ)
    let b := (tajimaE2 n : ℝ)
    let m : ℝ := j
    let v := a*(m+1) + b*(m+1)*((m+1)-1)
    let k := Real.sqrt (1/(1+m)) * Real.sqrt ((a/b)/(a/b+m))
    have hk : k / Real.sqrt a = 1 / Real.sqrt v :=
      gamma_scalar (tajimaE1_pos hn) (tajimaE2_pos hn) (Nat.cast_nonneg j)
    change markedKingmanTajimaNumerator n x / Real.sqrt v =
      (1 / Real.sqrt a) * (markedKingmanTajimaNumerator n x * k)
    calc
      _ = markedKingmanTajimaNumerator n x * (1 / Real.sqrt v) := by ring
      _ = _ := by rw [← hk]; ring

private theorem integrable_gamma_joint {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    Integrable (fun p : TajimaGammaMarkedSample n × (TajimaGammaTime × TajimaGammaTime) =>
      markedKingmanTajimaNumerator n p.1 * tajimaGammaDecay p.2 ^ (siteCount p.1 - 1))
      ((markedKingmanLaw n θ).prod (tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n))) := by
  let _ : IsProbabilityMeasure (tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n)) :=
    tajimaGammaMeasure_probability (tajimaE1_pos hn) (tajimaE2_pos hn)
  let F (p : TajimaGammaMarkedSample n × (TajimaGammaTime × TajimaGammaTime)) :=
    markedKingmanTajimaNumerator n p.1 * tajimaGammaDecay p.2 ^ (siteCount p.1 - 1)
  have hF : Measurable F := by
    unfold F
    have hM := measurable_markedKingmanTajimaNumerator n
    have hC := measurable_siteCount n
    have hD := measurable_tajimaGammaDecay
    fun_prop
  refine ((integrable_markedKingmanTajimaNumerator (by omega : 2 ≤ n) θ).norm.mul_prod
    (integrable_const (1 : ℝ))).mono' hF.aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  have hd := tajimaGammaDecay_mem p.2
  have hp := pow_le_one₀ (n := siteCount p.1 - 1) hd.1.le hd.2.le
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hd.1.le _), mul_one]
  exact mul_le_of_le_one_right (norm_nonneg (markedKingmanTajimaNumerator n p.1)) hp

/-- Absolute integrability permits putting the marked-law expectation inside the mixture. -/
theorem markedKingman_tajimaD_gamma_expectation {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) =
      (1 / Real.sqrt (tajimaE1 n : ℝ)) *
        (∫ u, ∫ x, markedKingmanTajimaNumerator n x *
          tajimaGammaDecay u ^ ((∑ b, x.2 b) - 1) ∂markedKingmanLaw n θ
          ∂tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n)) := by
  let _ : IsProbabilityMeasure (tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n)) :=
    tajimaGammaMeasure_probability (tajimaE1_pos hn) (tajimaE2_pos hn)
  simp_rw [markedKingmanTajimaD_gamma_mixture hn]
  rw [integral_const_mul]
  congr 1
  exact integral_integral_swap (integrable_gamma_joint hn θ)

/-- A strictly signed centered tilt on `0 < z < 1` transfers to the mean of actual Tajima's D.
Take `sign = -1` for a negative tilt, or `sign = 1` for a positive tilt. -/
theorem markedKingman_tajimaD_integral_sign_of_centered_pgf {n : ℕ}
    (hn : 4 ≤ n) (θ : ℝ≥0) (sign : ℝ)
    (h : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < sign *
      (∫ x : TajimaGammaMarkedSample n, markedKingmanTajimaNumerator n x * z ^ (∑ b, x.2 b)
        ∂markedKingmanLaw n θ)) :
    0 < sign * (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) := by
  let μ := markedKingmanLaw n θ
  let ν := tajimaGammaMeasure (tajimaE1 n) (tajimaE2 n)
  let _ : IsProbabilityMeasure ν := tajimaGammaMeasure_probability (tajimaE1_pos hn) (tajimaE2_pos hn)
  let F (p : TajimaGammaMarkedSample n × (TajimaGammaTime × TajimaGammaTime)) :=
    markedKingmanTajimaNumerator n p.1 * tajimaGammaDecay p.2 ^ (siteCount p.1 - 1)
  have hI : Integrable F (μ.prod ν) := integrable_gamma_joint hn θ
  let H (u : TajimaGammaTime × TajimaGammaTime) := sign * (∫ x, F (x,u) ∂μ)
  have hH : Integrable H ν := hI.integral_prod_right.const_mul sign
  have hpos (u : TajimaGammaTime × TajimaGammaTime) : 0 < H u := by
    have hz := tajimaGammaDecay_mem u
    have ht := h (tajimaGammaDecay u) hz
    have hc (x : TajimaGammaMarkedSample n) : markedKingmanTajimaNumerator n x *
        tajimaGammaDecay u ^ (∑ b, x.2 b) = tajimaGammaDecay u * F (x,u) := by
      change markedKingmanTajimaNumerator n x * tajimaGammaDecay u ^ siteCount x = _
      rcases hs : siteCount x with _ | k
      · simp [F, hs, numerator_zero_of_siteCount_zero x hs]
      · simp [F, hs, pow_succ]
        ring
    have he : (∫ x : TajimaGammaMarkedSample n, markedKingmanTajimaNumerator n x *
          tajimaGammaDecay u ^ (∑ b, x.2 b) ∂μ) =
        ∫ x, tajimaGammaDecay u * F (x,u) ∂μ := integral_congr_ae (ae_of_all _ hc)
    change 0 < sign * (∫ x : TajimaGammaMarkedSample n, markedKingmanTajimaNumerator n x *
      tajimaGammaDecay u ^ (∑ b, x.2 b) ∂μ) at ht
    rw [he, integral_const_mul, ← mul_left_comm] at ht
    exact pos_of_mul_pos_right ht hz.1.le
  have hsupport : Function.support H = Set.univ := by
    ext u
    simp [(hpos u).ne']
  have hp := (integral_pos_iff_support_of_nonneg (fun u => (hpos u).le) hH).mpr
    (by rw [hsupport, measure_univ]; exact zero_lt_one)
  have hsign : 0 < sign * (∫ u, ∫ x, F (x,u) ∂μ ∂ν) := by
    simpa only [H, integral_const_mul] using hp
  rw [markedKingman_tajimaD_gamma_expectation hn θ, mul_left_comm]
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.2 (tajimaE1_pos hn))) hsign

theorem markedKingman_tajimaD_integral_neg_of_centered_pgf {n : ℕ}
    (hn : 4 ≤ n) (θ : ℝ≥0)
    (h : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (∫ x : TajimaGammaMarkedSample n, markedKingmanTajimaNumerator n x * z ^ (∑ b, x.2 b)
        ∂markedKingmanLaw n θ) < 0) :
    (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) < 0 := by
  have hp := markedKingman_tajimaD_integral_sign_of_centered_pgf hn θ (-1) fun z hz => by
    simpa only [neg_one_mul, neg_pos] using h z hz
  simpa only [neg_one_mul, neg_pos] using hp

end

end Rhone.Statistics
