/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure

/-! # Multi-clade evolutionary forecasting, fitness-error sensitivity, and adaptive calibration -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.EvolutionaryForecasting

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section ReplicatorPropagator

noncomputable def forecastWeight {K : ℕ} (x f : Fin K → ℝ) (dt : ℝ) (k : Fin K) : ℝ :=
  x k * Real.exp (f k * dt)

noncomputable def forecastZ {K : ℕ} (x f : Fin K → ℝ) (dt : ℝ) : ℝ :=
  ∑ j : Fin K, forecastWeight x f dt j

noncomputable def forecastFreq {K : ℕ} (x f : Fin K → ℝ) (dt : ℝ) (k : Fin K) : ℝ :=
  forecastWeight x f dt k / forecastZ x f dt

noncomputable def forecastMeanFitness {K : ℕ} (x f : Fin K → ℝ) (dt : ℝ) : ℝ :=
  ∑ j : Fin K, forecastFreq x f dt j * f j

noncomputable def forecastVarFitness {K : ℕ} (x f : Fin K → ℝ) (dt : ℝ) : ℝ :=
  ∑ j : Fin K, forecastFreq x f dt j * (f j - forecastMeanFitness x f dt) ^ 2

theorem forecastZ_pos {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1)
    (f : Fin K → ℝ) (dt : ℝ) :
    0 < forecastZ x f dt := by
  have hne : ∃ k : Fin K, x k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ k : Fin K, x k = 0 := Finset.sum_eq_zero fun k _ => hall k
    linarith
  rcases hne with ⟨k0, hk0⟩
  have hk0_pos : 0 < x k0 := lt_of_le_of_ne (hx0 k0) (Ne.symm hk0)
  have hw0 : 0 < forecastWeight x f dt k0 := mul_pos hk0_pos (Real.exp_pos _)
  have hle : forecastWeight x f dt k0 ≤ forecastZ x f dt := by
    unfold forecastZ
    exact Finset.single_le_sum (f := forecastWeight x f dt)
      (fun j _ => mul_nonneg (hx0 j) (Real.exp_pos _).le) (Finset.mem_univ k0)
  exact lt_of_lt_of_le hw0 hle

theorem forecastFreq_nonneg {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (f : Fin K → ℝ) (dt : ℝ) (k : Fin K) :
    0 ≤ forecastFreq x f dt k := by
  unfold forecastFreq forecastZ forecastWeight
  exact div_nonneg (mul_nonneg (hx0 k) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hx0 j) (Real.exp_pos _).le)

theorem forecastFreq_pos {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1)
    (f : Fin K → ℝ) (dt : ℝ) {k : Fin K} (hk : 0 < x k) :
    0 < forecastFreq x f dt k :=
  div_pos (mul_pos hk (Real.exp_pos _)) (forecastZ_pos hx0 hx1 f dt)

theorem sum_forecastFreq_eq_one {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx1 : ∑ k, x k = 1) (f : Fin K → ℝ) (dt : ℝ) :
    ∑ k : Fin K, forecastFreq x f dt k = 1 := by
  unfold forecastFreq
  rw [← Finset.sum_div]
  exact div_self (forecastZ_pos hx0 hx1 f dt).ne'

noncomputable def forecastLaw {K : ℕ} (x : Fin K → ℝ) (hx0 : ∀ k, 0 ≤ x k)
    (hx1 : ∑ k, x k = 1) (f : Fin K → ℝ) (dt : ℝ) : Law (Fin K) where
  mass := forecastFreq x f dt
  nonneg := forecastFreq_nonneg hx0 f dt
  total := sum_forecastFreq_eq_one hx0 hx1 f dt

theorem forecastFreq_zero {K : ℕ} {x : Fin K → ℝ} (hx1 : ∑ k, x k = 1)
    (f : Fin K → ℝ) (k : Fin K) :
    forecastFreq x f 0 k = x k := by
  simp [forecastFreq, forecastZ, forecastWeight, hx1]

theorem forecastFreq_shift_invariant {K : ℕ} (x f : Fin K → ℝ) (c dt : ℝ) (k : Fin K) :
    forecastFreq x (fun j => f j + c) dt k = forecastFreq x f dt k := by
  have hw : ∀ j, forecastWeight x (fun i => f i + c) dt j =
      Real.exp (c * dt) * forecastWeight x f dt j := by
    intro j
    unfold forecastWeight
    rw [add_mul, Real.exp_add]
    ring
  unfold forecastFreq forecastZ
  simp_rw [hw, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos (c * dt)).ne'

theorem forecastFreq_add {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1)
    (f : Fin K → ℝ) (dt1 dt2 : ℝ) (k : Fin K) :
    forecastFreq (forecastFreq x f dt1) f dt2 k = forecastFreq x f (dt1 + dt2) k := by
  have hZ1 : forecastZ x f dt1 ≠ 0 := (forecastZ_pos hx0 hx1 f dt1).ne'
  have hw : ∀ j, forecastWeight (forecastFreq x f dt1) f dt2 j =
      forecastWeight x f (dt1 + dt2) j / forecastZ x f dt1 := by
    intro j
    simp only [forecastWeight, forecastFreq, mul_add, Real.exp_add]
    ring
  change forecastWeight (forecastFreq x f dt1) f dt2 k /
      (∑ j : Fin K, forecastWeight (forecastFreq x f dt1) f dt2 j) =
    forecastWeight x f (dt1 + dt2) k / forecastZ x f (dt1 + dt2)
  simp_rw [hw]
  rw [← Finset.sum_div]
  exact div_div_div_cancel_right₀ hZ1 (forecastWeight x f (dt1 + dt2) k) (forecastZ x f (dt1 + dt2))

theorem hasDerivAt_forecastFreq {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx1 : ∑ k, x k = 1) (f : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    HasDerivAt (fun s => forecastFreq x f s k)
      (forecastFreq x f t k * (f k - forecastMeanFitness x f t)) t := by
  have hw_deriv : ∀ j : Fin K,
      HasDerivAt (fun s => forecastWeight x f s j) (forecastWeight x f t j * f j) t := by
    intro j
    have hmul : HasDerivAt (fun s => f j * s) (f j) t := by
      simpa using (hasDerivAt_id t).const_mul (f j)
    have hexp : HasDerivAt (fun s => Real.exp (f j * s)) (Real.exp (f j * t) * f j) t :=
      hmul.exp
    have h1 := hexp.const_mul (x j)
    have h2 : x j * (Real.exp (f j * t) * f j) = forecastWeight x f t j * f j := by
      unfold forecastWeight
      ring
    rwa [h2] at h1
  have hZ_deriv :
      HasDerivAt (fun s => forecastZ x f s) (∑ j : Fin K, forecastWeight x f t j * f j) t :=
    HasDerivAt.fun_sum fun j _ => hw_deriv j
  have hZ_ne : forecastZ x f t ≠ 0 := (forecastZ_pos hx0 hx1 f t).ne'
  have hdiv := (hw_deriv k).fun_div hZ_deriv hZ_ne
  have hmean : forecastMeanFitness x f t =
      (∑ j : Fin K, forecastWeight x f t j * f j) / forecastZ x f t := by
    unfold forecastMeanFitness forecastFreq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hderiv_eq :
      (forecastWeight x f t k * f k * forecastZ x f t -
        forecastWeight x f t k * ∑ j : Fin K, forecastWeight x f t j * f j) /
        forecastZ x f t ^ 2 =
      forecastFreq x f t k * (f k - forecastMeanFitness x f t) := by
    unfold forecastFreq
    rw [hmean]
    field_simp [hZ_ne]
  rwa [hderiv_eq] at hdiv

theorem forecastVarFitness_nonneg {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (f : Fin K → ℝ) (t : ℝ) :
    0 ≤ forecastVarFitness x f t :=
  Finset.sum_nonneg fun j _ => mul_nonneg (forecastFreq_nonneg hx0 f t j) (sq_nonneg _)

theorem hasDerivAt_forecastMeanFitness {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx1 : ∑ k, x k = 1) (f : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (fun s => forecastMeanFitness x f s) (forecastVarFitness x f t) t := by
  have hterm : ∀ j : Fin K,
      HasDerivAt (fun s => forecastFreq x f s j * f j)
        (forecastFreq x f t j * (f j - forecastMeanFitness x f t) * f j) t :=
    fun j => (hasDerivAt_forecastFreq hx0 hx1 f t j).mul_const (f j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j s => forecastFreq x f s j * f j)
    (A' := fun j => forecastFreq x f t j * (f j - forecastMeanFitness x f t) * f j)
    fun j _ => hterm j
  set μ := forecastMeanFitness x f t
  have hsum1 : ∑ j : Fin K, forecastFreq x f t j = 1 := sum_forecastFreq_eq_one hx0 hx1 f t
  have hdiff :
      ∑ j : Fin K, forecastFreq x f t j * (f j - μ) * f j -
        ∑ j : Fin K, forecastFreq x f t j * (f j - μ) ^ 2 = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hrew :
        ∑ j : Fin K,
          (forecastFreq x f t j * (f j - μ) * f j -
            forecastFreq x f t j * (f j - μ) ^ 2) =
        μ * (∑ j : Fin K, forecastFreq x f t j * f j -
          μ * ∑ j : Fin K, forecastFreq x f t j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hrew, hsum1]
    change μ * (μ - μ * 1) = 0
    ring
  have hvar_eq :
      ∑ j : Fin K, forecastFreq x f t j * (f j - μ) * f j = forecastVarFitness x f t := by
    unfold forecastVarFitness
    linarith
  rwa [hvar_eq] at hsum

theorem forecastMeanFitness_mono {K : ℕ} {x : Fin K → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx1 : ∑ k, x k = 1) (f : Fin K → ℝ) :
    Monotone (fun t => forecastMeanFitness x f t) := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · exact fun t => (hasDerivAt_forecastMeanFitness hx0 hx1 f t).differentiableAt
  · intro t
    rw [(hasDerivAt_forecastMeanFitness hx0 hx1 f t).deriv]
    exact forecastVarFitness_nonneg hx0 f t

end ReplicatorPropagator

section SensitivityBounds

noncomputable def forecastKL {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k * Real.log (p k / q k)

private lemma sum_weighted_sq_le {K : ℕ} {p a : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) :
    (∑ k : Fin K, p k * a k) ^ 2 ≤
      (∑ k : Fin K, p k) * (∑ k : Fin K, p k * a k ^ 2) := by
  have hnn : 0 ≤ ∑ j : Fin K, ∑ k : Fin K, p j * p k * (a j - a k) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hp0 j) (hp0 k)) (sq_nonneg _)
  have hid :
      ∑ j : Fin K, ∑ k : Fin K, p j * p k * (a j - a k) ^ 2 =
        2 * ((∑ j : Fin K, p j) * (∑ k : Fin K, p k * a k ^ 2) -
          (∑ k : Fin K, p k * a k) ^ 2) := by
    have hexp : ∀ j k : Fin K,
        p j * p k * (a j - a k) ^ 2 =
          (p j * a j ^ 2) * p k + p j * (p k * a k ^ 2) -
            2 * ((p j * a j) * (p k * a k)) := by
      intro j k
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma forecastFreq_reparam_one {K : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (f fHat : Fin K → ℝ) (dt : ℝ) (k : Fin K) :
    forecastFreq (forecastFreq x fHat dt) (fun j => (f j - fHat j) * dt) 1 k =
      forecastFreq x f dt k := by
  have hZ : forecastZ x fHat dt ≠ 0 := (forecastZ_pos hx0 hx1 fHat dt).ne'
  have hw : ∀ j,
      forecastWeight (forecastFreq x fHat dt) (fun i => (f i - fHat i) * dt) 1 j =
        forecastWeight x f dt j / forecastZ x fHat dt := by
    intro j
    simp only [forecastWeight, forecastFreq, mul_one, sub_mul, Real.exp_sub]
    have hexp : Real.exp (fHat j * dt) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hZ, hexp]
  change forecastWeight (forecastFreq x fHat dt) (fun i => (f i - fHat i) * dt) 1 k /
      (∑ j : Fin K,
        forecastWeight (forecastFreq x fHat dt) (fun i => (f i - fHat i) * dt) 1 j) =
    forecastWeight x f dt k / forecastZ x f dt
  simp_rw [hw]
  rw [← Finset.sum_div]
  exact div_div_div_cancel_right₀ hZ (forecastWeight x f dt k) (forecastZ x f dt)

theorem tv_forecastFreq_le_half_of_fitness_err {K : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (f fHat : Fin K → ℝ)
    {dt epsF : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ epsF)
    (herr : ∀ k, |f k - fHat k| ≤ epsF) :
    totalVariation (forecastLaw x hx0 hx1 f dt) (forecastLaw x hx0 hx1 fHat dt) ≤
      epsF * dt / 2 := by
  let x0 : Fin K → ℝ := forecastFreq x fHat dt
  have hx0' : ∀ k, 0 ≤ x0 k := forecastFreq_nonneg hx0 fHat dt
  have hx1' : ∑ k, x0 k = 1 := sum_forecastFreq_eq_one hx0 hx1 fHat dt
  let δ : Fin K → ℝ := fun k => (f k - fHat k) * dt
  have hδ : ∀ k, |δ k| ≤ epsF * dt := by
    intro k
    dsimp only [δ]
    rw [abs_mul, abs_of_nonneg hdt]
    exact mul_le_mul_of_nonneg_right (herr k) hdt
  let σ : Fin K → ℝ := fun k =>
    if forecastFreq x fHat dt k ≤ forecastFreq x f dt k then 1 else -1
  let g : ℝ → ℝ := fun s => ∑ k : Fin K, σ k * forecastFreq x0 δ s k
  let g' : ℝ → ℝ := fun s =>
    ∑ k : Fin K, σ k * (forecastFreq x0 δ s k * (δ k - forecastMeanFitness x0 δ s))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    exact HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_forecastFreq hx0' hx1' δ s k).const_mul (σ k)
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun s _ => (hg_deriv s).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ => hg_deriv s
  obtain ⟨s, _, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont hdiff
  have hdiff_eq : g 1 - g 0 =
      ∑ k : Fin K, |forecastFreq x f dt k - forecastFreq x fHat dt k| := by
    dsimp only [g]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [forecastFreq_reparam_one hx0 hx1 f fHat dt k, forecastFreq_zero hx1' δ k]
    dsimp only [x0, σ]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]
      ring
  have hbound : |g' s| ≤ epsF * dt := by
    set p := forecastFreq x0 δ s
    set μ := forecastMeanFitness x0 δ s
    have hp0 : ∀ k, 0 ≤ p k := forecastFreq_nonneg hx0' δ s
    have hp1 : ∑ k : Fin K, p k = 1 := sum_forecastFreq_eq_one hx0' hx1' δ s
    have hstep1 : |g' s| ≤ ∑ k : Fin K, p k * |δ k - μ| := by
      calc
        |g' s| ≤ ∑ k : Fin K, |σ k * (p k * (δ k - μ))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin K, p k * |δ k - μ| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hp0 k)]
          have hσ : |σ k| = 1 := by
            dsimp only [σ]
            split_ifs <;> norm_num
          rw [hσ, one_mul]
    have hvar_eq : ∑ k : Fin K, p k * (δ k - μ) ^ 2 =
        (∑ k : Fin K, p k * δ k ^ 2) - μ ^ 2 := by
      have hexp : ∀ k : Fin K,
          p k * (δ k - μ) ^ 2 = p k * δ k ^ 2 - 2 * μ * (p k * δ k) + μ ^ 2 * p k := by
        intro k
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hp1]
      change (∑ k : Fin K, p k * δ k ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
      ring
    have hvar_le : ∑ k : Fin K, p k * (δ k - μ) ^ 2 ≤ (epsF * dt) ^ 2 := by
      rw [hvar_eq]
      have hsq : ∑ k : Fin K, p k * δ k ^ 2 ≤ (epsF * dt) ^ 2 := by
        calc
          ∑ k : Fin K, p k * δ k ^ 2 ≤ ∑ k : Fin K, p k * (epsF * dt) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp0 k)
            have h1 := (sq_le_sq₀ (abs_nonneg (δ k)) (mul_nonneg heps hdt)).mpr (hδ k)
            simpa [sq_abs] using h1
          _ = (∑ k : Fin K, p k) * (epsF * dt) ^ 2 := (Finset.sum_mul ..).symm
          _ = (epsF * dt) ^ 2 := by rw [hp1, one_mul]
      nlinarith [sq_nonneg μ]
    have hcs : (∑ k : Fin K, p k * |δ k - μ|) ^ 2 ≤ (epsF * dt) ^ 2 := by
      have h1 := sum_weighted_sq_le (p := p) (a := fun k => |δ k - μ|) hp0
      simp_rw [sq_abs] at h1
      rw [hp1, one_mul] at h1
      exact h1.trans hvar_le
    have hsum_nn : 0 ≤ ∑ k : Fin K, p k * |δ k - μ| :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (abs_nonneg _)
    have hsum_le : ∑ k : Fin K, p k * |δ k - μ| ≤ epsF * dt := by
      nlinarith [mul_nonneg heps hdt]
    exact hstep1.trans hsum_le
  have hgs : g 1 - g 0 = g' s := by
    have h1 : (g 1 - g 0) / (1 - 0) = g' s := hslope.symm
    linarith
  have htv : totalVariation (forecastLaw x hx0 hx1 f dt) (forecastLaw x hx0 hx1 fHat dt) =
      (g 1 - g 0) / 2 := by
    unfold totalVariation forecastLaw
    rw [hdiff_eq]
  rw [htv, hgs]
  linarith [(abs_le.mp hbound).2]

theorem tv_forecastFreq_le_of_fitness_err {K : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (f fHat : Fin K → ℝ)
    {dt epsF : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ epsF)
    (herr : ∀ k, |f k - fHat k| ≤ epsF) :
    totalVariation (forecastLaw x hx0 hx1 f dt) (forecastLaw x hx0 hx1 fHat dt) ≤ epsF * dt := by
  have h := tv_forecastFreq_le_half_of_fitness_err hx0 hx1 f fHat hdt heps herr
  have hnn : 0 ≤ epsF * dt := mul_nonneg heps hdt
  linarith

theorem tv_forecastFreq_le_one_sub_exp_neg_two {K : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (f fHat : Fin K → ℝ)
    {dt epsF : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ epsF)
    (herr : ∀ k, |f k - fHat k| ≤ epsF) :
    totalVariation (forecastLaw x hx0 hx1 f dt) (forecastLaw x hx0 hx1 fHat dt) ≤
      1 - Real.exp (-2 * epsF * dt) := by
  set p := forecastFreq x f dt
  set q := forecastFreq x fHat dt
  have hp1 : ∑ k : Fin K, p k = 1 := sum_forecastFreq_eq_one hx0 hx1 f dt
  have hq0 : ∀ k, 0 ≤ q k := forecastFreq_nonneg hx0 fHat dt
  have hq1 : ∑ k : Fin K, q k = 1 := sum_forecastFreq_eq_one hx0 hx1 fHat dt
  have hZ_pos : 0 < forecastZ x f dt := forecastZ_pos hx0 hx1 f dt
  have hZHat_pos : 0 < forecastZ x fHat dt := forecastZ_pos hx0 hx1 fHat dt
  have hw_lo : ∀ j,
      Real.exp (-(epsF * dt)) * forecastWeight x fHat dt j ≤ forecastWeight x f dt j := by
    intro j
    unfold forecastWeight
    have hle : fHat j * dt - epsF * dt ≤ f j * dt := by
      have h1 := (abs_le.mp (herr j)).1
      nlinarith
    have hexp : Real.exp (-(epsF * dt)) * Real.exp (fHat j * dt) ≤ Real.exp (f j * dt) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (-(epsF * dt)) * (x j * Real.exp (fHat j * dt))
        = x j * (Real.exp (-(epsF * dt)) * Real.exp (fHat j * dt)) := by ring
      _ ≤ x j * Real.exp (f j * dt) := mul_le_mul_of_nonneg_left hexp (hx0 j)
  have hw_hi : ∀ j,
      forecastWeight x f dt j ≤ Real.exp (epsF * dt) * forecastWeight x fHat dt j := by
    intro j
    unfold forecastWeight
    have hle : f j * dt ≤ fHat j * dt + epsF * dt := by
      have h2 := (abs_le.mp (herr j)).2
      nlinarith
    have hexp : Real.exp (f j * dt) ≤ Real.exp (epsF * dt) * Real.exp (fHat j * dt) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      x j * Real.exp (f j * dt)
        ≤ x j * (Real.exp (epsF * dt) * Real.exp (fHat j * dt)) :=
          mul_le_mul_of_nonneg_left hexp (hx0 j)
      _ = Real.exp (epsF * dt) * (x j * Real.exp (fHat j * dt)) := by ring
  have hZ_hi : forecastZ x f dt ≤ Real.exp (epsF * dt) * forecastZ x fHat dt := by
    unfold forecastZ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hw_hi j
  have hratio : ∀ k, Real.exp (-2 * epsF * dt) * q k ≤ p k := by
    intro k
    have hnum_nn : 0 ≤ Real.exp (-(epsF * dt)) * forecastWeight x fHat dt k :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hx0 k) (Real.exp_pos _).le)
    have h1 :
        (Real.exp (-(epsF * dt)) * forecastWeight x fHat dt k) /
          (Real.exp (epsF * dt) * forecastZ x fHat dt) ≤ p k := by
      calc
        (Real.exp (-(epsF * dt)) * forecastWeight x fHat dt k) /
            (Real.exp (epsF * dt) * forecastZ x fHat dt)
          ≤ (Real.exp (-(epsF * dt)) * forecastWeight x fHat dt k) / forecastZ x f dt :=
            div_le_div_of_nonneg_left hnum_nn hZ_pos hZ_hi
        _ ≤ forecastWeight x f dt k / forecastZ x f dt :=
            div_le_div_of_nonneg_right (hw_lo k) hZ_pos.le
    have hrew :
        (Real.exp (-(epsF * dt)) * forecastWeight x fHat dt k) /
          (Real.exp (epsF * dt) * forecastZ x fHat dt) =
        Real.exp (-2 * epsF * dt) * q k := by
      dsimp only [q, forecastFreq]
      have hexp : Real.exp (-(epsF * dt)) / Real.exp (epsF * dt) = Real.exp (-2 * epsF * dt) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [← hexp]
      have hene : Real.exp (epsF * dt) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hene, hZHat_pos.ne']
    rwa [hrew] at h1
  have htv_max :
      totalVariation (forecastLaw x hx0 hx1 f dt) (forecastLaw x hx0 hx1 fHat dt) =
        ∑ k : Fin K, max 0 (q k - p k) := by
    have hpt : ∀ k : Fin K, |p k - q k| + (q k - p k) = 2 * max 0 (q k - p k) := by
      intro k
      rcases le_total (p k) (q k) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]
        ring
    have hsum : (∑ k : Fin K, |p k - q k|) + ∑ k : Fin K, (q k - p k) =
        2 * ∑ k : Fin K, max 0 (q k - p k) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hpt k
    have hzero : ∑ k : Fin K, (q k - p k) = 0 := by
      rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
    rw [hzero, add_zero] at hsum
    unfold totalVariation forecastLaw
    change (∑ k : Fin K, |p k - q k|) / 2 = ∑ k : Fin K, max 0 (q k - p k)
    linarith
  have hexp_le_one : Real.exp (-2 * epsF * dt) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg heps hdt]
  rw [htv_max]
  calc
    ∑ k : Fin K, max 0 (q k - p k)
      ≤ ∑ k : Fin K, (1 - Real.exp (-2 * epsF * dt)) * q k := by
        refine Finset.sum_le_sum fun k _ => max_le ?_ ?_
        · exact mul_nonneg (by linarith) (hq0 k)
        · linarith [hratio k]
    _ = (1 - Real.exp (-2 * epsF * dt)) * ∑ k : Fin K, q k := (Finset.mul_sum ..).symm
    _ = 1 - Real.exp (-2 * epsF * dt) := by rw [hq1, mul_one]

theorem kl_forecastFreq_le_of_fitness_err {K : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) (f fHat : Fin K → ℝ)
    {dt epsF : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ epsF)
    (herr : ∀ k, |f k - fHat k| ≤ epsF) :
    forecastKL (forecastFreq x f dt) (forecastFreq x fHat dt) ≤ (epsF * dt) ^ 2 := by
  have hx0_nn : ∀ k, 0 ≤ x k := fun k => (hx0 k).le
  set p := forecastFreq x f dt
  set q := forecastFreq x fHat dt
  let δ : Fin K → ℝ := fun k => (f k - fHat k) * dt
  have hq0 : ∀ k, 0 ≤ q k := forecastFreq_nonneg hx0_nn fHat dt
  have hq_pos : ∀ k, 0 < q k := fun k => forecastFreq_pos hx0_nn hx1 fHat dt (hx0 k)
  have hp1 : ∑ k : Fin K, p k = 1 := sum_forecastFreq_eq_one hx0_nn hx1 f dt
  have hq1 : ∑ k : Fin K, q k = 1 := sum_forecastFreq_eq_one hx0_nn hx1 fHat dt
  let S : ℝ := forecastZ q δ 1
  have hS_pos : 0 < S := forecastZ_pos hq0 hq1 δ 1
  have hratio : ∀ k, p k / q k = Real.exp (δ k) / S := by
    intro k
    have hreparam : p k = forecastFreq q δ 1 k :=
      (forecastFreq_reparam_one hx0_nn hx1 f fHat dt k).symm
    rw [hreparam]
    unfold forecastFreq forecastWeight
    have hqne : q k ≠ 0 := (hq_pos k).ne'
    simp only [mul_one, S]
    field_simp [hqne, hS_pos.ne']
  have hkl_eq : forecastKL p q = (∑ k : Fin K, p k * δ k) - Real.log S := by
    unfold forecastKL
    have hlog : ∀ k, p k * Real.log (p k / q k) = p k * δ k - p k * Real.log S := by
      intro k
      rw [hratio k, Real.log_div (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
      ring
    simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  let μq : ℝ := ∑ j : Fin K, q j * δ j
  have hlogS_ge : μq ≤ Real.log S := by
    have hge1 : 1 ≤ S * Real.exp (-μq) := by
      have hrew : S * Real.exp (-μq) = ∑ j : Fin K, q j * Real.exp (δ j - μq) := by
        dsimp only [S]
        unfold forecastZ forecastWeight
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_one, mul_assoc, ← Real.exp_add]
        congr 2
      rw [hrew]
      calc
        (1 : ℝ) = ∑ j : Fin K, q j * (δ j - μq + 1) := by
          have hexp : ∀ j : Fin K, q j * (δ j - μq + 1) = q j * δ j - μq * q j + q j := by
            intro j
            ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1]
          dsimp only [μq]
          ring
        _ ≤ ∑ j : Fin K, q j * Real.exp (δ j - μq) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ j - μq)) (hq0 j)
    have hexp_le : Real.exp μq ≤ S := by
      have hmul := mul_le_mul_of_nonneg_right hge1 (Real.exp_pos μq).le
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    calc
      μq = Real.log (Real.exp μq) := (Real.log_exp μq).symm
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos μq) hexp_le
  have hδ : ∀ k, |δ k| ≤ epsF * dt := by
    intro k
    dsimp only [δ]
    rw [abs_mul, abs_of_nonneg hdt]
    exact mul_le_mul_of_nonneg_right (herr k) hdt
  have htv := tv_forecastFreq_le_half_of_fitness_err hx0_nn hx1 f fHat hdt heps herr
  have hl1 : ∑ k : Fin K, |p k - q k| ≤ epsF * dt := by
    unfold totalVariation forecastLaw at htv
    change (∑ k : Fin K, |p k - q k|) / 2 ≤ epsF * dt / 2 at htv
    linarith
  have hdiff_le : (∑ k : Fin K, p k * δ k) - μq ≤ (epsF * dt) ^ 2 := by
    have hrew : (∑ k : Fin K, p k * δ k) - μq = ∑ k : Fin K, (p k - q k) * δ k := by
      dsimp only [μq]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hrew]
    calc
      ∑ k : Fin K, (p k - q k) * δ k
        ≤ ∑ k : Fin K, |(p k - q k) * δ k| :=
          Finset.sum_le_sum fun k _ => le_abs_self _
      _ = ∑ k : Fin K, |p k - q k| * |δ k| := by
          refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : Fin K, |p k - q k| * (epsF * dt) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hδ k) (abs_nonneg _)
      _ = (∑ k : Fin K, |p k - q k|) * (epsF * dt) := (Finset.sum_mul ..).symm
      _ ≤ (epsF * dt) * (epsF * dt) :=
          mul_le_mul_of_nonneg_right hl1 (mul_nonneg heps hdt)
      _ = (epsF * dt) ^ 2 := (sq _).symm
  linarith

end SensitivityBounds

section ForecastCalibrationBetting

noncomputable def forecastResidualScore {K : ℕ} (pHat w : Fin K → ℝ) (epsCal : ℝ)
    (k : Fin K) : ℝ :=
  (w k - (∑ j : Fin K, pHat j * w j) - epsCal) / 2

theorem abs_forecastResidualScore_le_one {K : ℕ} {pHat w : Fin K → ℝ}
    (hp0 : ∀ j, 0 ≤ pHat j) (hp1 : ∑ j, pHat j = 1)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    {epsCal : ℝ} (heps0 : 0 ≤ epsCal) (heps1 : epsCal ≤ 1) (k : Fin K) :
    |forecastResidualScore pHat w epsCal k| ≤ 1 := by
  have hμ0 : 0 ≤ ∑ j : Fin K, pHat j * w j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (hw j).1
  have hμ1 : ∑ j : Fin K, pHat j * w j ≤ 1 := by
    calc
      ∑ j : Fin K, pHat j * w j ≤ ∑ j : Fin K, pHat j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j).2 (hp0 j)
      _ = 1 := by simp [hp1]
  unfold forecastResidualScore
  rw [abs_le]
  constructor <;> linarith [(hw k).1, (hw k).2]

theorem rejection_forecastResidualScore {K : ℕ} (P : Law (Fin K)) (pHat w : Fin K → ℝ)
    (epsCal : ℝ) :
    rejection P (forecastResidualScore pHat w epsCal) =
      (rejection P w - (∑ j : Fin K, pHat j * w j) - epsCal) / 2 := by
  unfold rejection forecastResidualScore
  have hrew : ∀ k : Fin K,
      P.mass k * ((w k - (∑ j : Fin K, pHat j * w j) - epsCal) / 2) =
        (P.mass k * w k - P.mass k * ((∑ j : Fin K, pHat j * w j) + epsCal)) / 2 := by
    intro k
    ring
  simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
  ring

theorem rejection_forecastResidualScore_nonpos_of_tv {K : ℕ} (P PHat : Law (Fin K))
    (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) {epsCal : ℝ}
    (hTV : totalVariation P PHat ≤ epsCal) :
    rejection P (forecastResidualScore PHat.mass w epsCal) ≤ 0 := by
  rw [rejection_forecastResidualScore]
  have hdiff := rejection_difference_le P PHat w hw
  have hle : rejection P w - rejection PHat w ≤ epsCal :=
    (abs_le.mp (hdiff.trans hTV)).2
  change (rejection P w - rejection PHat w - epsCal) / 2 ≤ 0
  linarith

noncomputable def forecastCalibrationBettingProcess {K : ℕ} (pHat w : Fin K → ℝ)
    (epsCal lam : ℝ) : ℕ → (ℕ → Fin K) → ℝ :=
  bettingProcess (forecastResidualScore pHat w epsCal) lam

noncomputable def forecastCalibrationTestSupermartingale {K : ℕ} (P PHat : Law (Fin K))
    (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    {epsCal : ℝ} (heps0 : 0 ≤ epsCal) (heps1 : epsCal ≤ 1)
    (hTV : totalVariation P PHat ≤ epsCal)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    TestSupermartingale (coordFiltration (Fin K)) (iidStreamMeasure P) :=
  bettingProcess_testSupermartingale P (forecastResidualScore PHat.mass w epsCal) lam
    (fun k => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_forecastResidualScore_le_one PHat.nonneg PHat.total hw heps0 heps1 k))
    (mul_nonpos_of_nonneg_of_nonpos hlam0
      (rejection_forecastResidualScore_nonpos_of_tv P PHat w hw hTV))

noncomputable def forecastCalibrationFiniteEValue {K : ℕ} (P PHat : Law (Fin K))
    (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    {epsCal : ℝ} (heps0 : 0 ≤ epsCal) (heps1 : epsCal ≤ 1)
    (hTV : totalVariation P PHat ≤ epsCal)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (L : ℕ) :
    FiniteEValue (iid P L) :=
  bettingProcess_finiteEValue P (forecastResidualScore PHat.mass w epsCal) lam L
    (fun k => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_forecastResidualScore_le_one PHat.nonneg PHat.total hw heps0 heps1 k))
    (mul_nonpos_of_nonneg_of_nonpos hlam0
      (rejection_forecastResidualScore_nonpos_of_tv P PHat w hw hTV))

theorem forecast_calibration_evalue_anytime_valid {K : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (f fHat w : Fin K → ℝ)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) {dt epsF : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ epsF) (heps1 : epsF * dt / 2 ≤ 1)
    (herr : ∀ k, |f k - fHat k| ≤ epsF)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let P := forecastLaw x hx0 hx1 f dt
    let pHat := forecastFreq x fHat dt
    let epsCal := epsF * dt / 2
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure P).real
        {ω | ∃ t : ℕ,
          1 / α ≤ forecastCalibrationBettingProcess pHat w epsCal lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Fin K) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure P).real
        {ω | 1 / α ≤ forecastCalibrationBettingProcess pHat w epsCal lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid P L)
        (bettingFiniteVal (forecastResidualScore pHat w epsCal) lam L) ≤ 1) := by
  intro P pHat epsCal
  let PHat := forecastLaw x hx0 hx1 fHat dt
  have hepsCal0 : 0 ≤ epsCal := div_nonneg (mul_nonneg heps hdt) (by norm_num)
  have hTV : totalVariation P PHat ≤ epsCal :=
    tv_forecastFreq_le_half_of_fitness_err hx0 hx1 f fHat hdt heps herr
  let M := forecastCalibrationTestSupermartingale P PHat w hw hepsCal0 heps1 hTV hlam0 hlam1
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact (forecastCalibrationFiniteEValue P PHat w hw hepsCal0 heps1 hTV hlam0 hlam1 L).expect_le_one

theorem forecast_calibration_pos_log_growth_regime_shift {K : ℕ}
    (Q PHat : Law (Fin K)) (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    {epsCal : ℝ} (heps0 : 0 ≤ epsCal) (heps1 : epsCal ≤ 1)
    (hshift : rejection PHat w + epsCal < rejection Q w) :
    let Z := forecastResidualScore PHat.mass w epsCal
    let μ := rejection Q Z
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ k, 0 < 1 + lam * Z k) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun k => Real.log (1 + lam * Z k)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal Z lam L ω)) := by
  intro Z μ lam
  have hμ_pos : 0 < μ := by
    dsimp only [μ, Z]
    rw [rejection_forecastResidualScore]
    change 0 < (rejection Q w - rejection PHat w - epsCal) / 2
    linarith
  have hZ : ∀ k, |Z k| ≤ 1 :=
    abs_forecastResidualScore_le_one PHat.nonneg PHat.total hw heps0 heps1
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_pos.ne'
  have hμ_le : μ ≤ 1 := (abs_le.mp (abs_rejection_le_one Q hZ)).2
  exact ⟨hμ_pos, by dsimp only [lam]; linarith, by dsimp only [lam]; linarith,
    fun k => (hkelly.1 k).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def adaptiveBettingProcess {X : Type*}
    (stepFactor : ∀ t : ℕ, (Fin t → X) → X → ℝ) : ℕ → (ℕ → X) → ℝ :=
  fun n ω => ∏ t : Fin n, stepFactor t.val (fun j : Fin t.val => ω j.val) (ω t.val)

private lemma measurableSet_singleton_finite_discrete {ι X : Type*} [Finite ι]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (v : ι → X) :
    MeasurableSet ({v} : Set (ι → X)) := by
  have heq : ({v} : Set (ι → X)) = ⋂ i : ι, (fun w : ι → X => w i) ⁻¹' {v i} := by
    ext w
    simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (MeasurableSet.of_discrete (s := {v i})).preimage (measurable_pi_apply i)

private lemma measurable_of_finite_discrete {ι X Y : Type*} [Finite ι] [Finite X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    (f : (ι → X) → Y) : Measurable f := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype X := Fintype.ofFinite X
  intro s _
  have hunion :
      f ⁻¹' s = ⋃ v ∈ (Finset.univ.filter fun w => w ∈ f ⁻¹' s), ({v} : Set (ι → X)) := by
    ext w
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun v _ => measurableSet_singleton_finite_discrete v

theorem adaptiveBettingProcess_stronglyAdapted {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (stepFactor : ∀ t : ℕ, (Fin t → X) → X → ℝ) :
    StronglyAdapted (coordFiltration X) (adaptiveBettingProcess stepFactor) := by
  intro n
  let g : (Fin n → X) → ℝ := fun v =>
    ∏ t : Fin n,
      stepFactor t.val (fun j : Fin t.val => v ⟨j.val, lt_trans j.isLt t.isLt⟩) (v t)
  have hg : Measurable g := measurable_of_finite_discrete g
  have hcoord : Measurable[coordFiltration X n] (fun (ω : ℕ → X) (k : Fin n) => ω k.val) :=
    fun _ hs => ⟨_, hs, rfl⟩
  have hcomp :
      adaptiveBettingProcess stepFactor n = g ∘ (fun (ω : ℕ → X) (k : Fin n) => ω k.val) := rfl
  rw [hcomp]
  exact (hg.comp hcoord).stronglyMeasurable

theorem adaptiveBettingProcess_integrable {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X)
    (stepFactor : ∀ t : ℕ, (Fin t → X) → X → ℝ) (n : ℕ) :
    Integrable (adaptiveBettingProcess stepFactor n) (iidStreamMeasure Q) := by
  have hm : AEStronglyMeasurable (adaptiveBettingProcess stepFactor n) (iidStreamMeasure Q) :=
    ((adaptiveBettingProcess_stronglyAdapted stepFactor n).mono
      ((coordFiltration X).le n)).aestronglyMeasurable
  let C : Fin n → ℝ := fun t =>
    ∑ hist : Fin t.val → X, ∑ x : X, |stepFactor t.val hist x|
  refine Integrable.of_bound hm (∏ t : Fin n, C t) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  unfold adaptiveBettingProcess
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) fun t _ => ?_
  have h1 : |stepFactor t.val (fun j : Fin t.val => ω j.val) (ω t.val)| ≤
      ∑ x : X, |stepFactor t.val (fun j : Fin t.val => ω j.val) x| :=
    Finset.single_le_sum
      (f := fun x => |stepFactor t.val (fun j : Fin t.val => ω j.val) x|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ (ω t.val))
  have h2 : (∑ x : X, |stepFactor t.val (fun j : Fin t.val => ω j.val) x|) ≤ C t :=
    Finset.single_le_sum
      (f := fun hist => ∑ x : X, |stepFactor t.val hist x|)
      (fun hist _ => Finset.sum_nonneg fun x _ => abs_nonneg _)
      (Finset.mem_univ (fun j : Fin t.val => ω j.val))
  exact h1.trans h2

theorem adaptiveBettingProcess_supermartingale {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X)
    (stepFactor : ∀ t : ℕ, (Fin t → X) → X → ℝ)
    (hnonneg : ∀ t hist x, 0 ≤ stepFactor t hist x)
    (hmean : ∀ t hist, rejection Q (stepFactor t hist) ≤ 1) :
    Supermartingale (adaptiveBettingProcess stepFactor) (coordFiltration X)
      (iidStreamMeasure Q) := by
  classical
  let μ : Measure (ℕ → X) := iidStreamMeasure Q
  refine supermartingale_of_setIntegral_succ_le
    (adaptiveBettingProcess_stronglyAdapted stepFactor)
    (adaptiveBettingProcess_integrable Q stepFactor) ?_
  intro t s hs
  rcases hs with ⟨s₀, hs₀, rfl⟩
  let proj : (ℕ → X) → (Fin t → X) := fun ω k => ω k.val
  let s' : Set (ℕ → X) := proj ⁻¹' s₀
  have hs_top : MeasurableSet s' := (coordFiltration X).le t s' ⟨s₀, hs₀, rfl⟩
  let F : Finset (Fin t → X) := Finset.univ.filter (fun hist => hist ∈ s₀)
  let C : (Fin t → X) → Set (ℕ → X) := fun hist => proj ⁻¹' {hist}
  have hC_meas : ∀ hist : Fin t → X, MeasurableSet (C hist) := fun hist =>
    (coordFiltration X).le t (C hist) ⟨{hist}, measurableSet_singleton_finite_discrete hist, rfl⟩
  let Y₁ : (Fin t → X) → (ℕ → X) → ℝ := fun hist =>
    (C hist).indicator (adaptiveBettingProcess stepFactor t)
  let Y₂ : (Fin t → X) → (ℕ → X) → ℝ := fun hist ω => stepFactor t hist (ω t)
  have hdecomp_t :
      s'.indicator (adaptiveBettingProcess stepFactor t) =
        fun ω => ∑ hist ∈ F, Y₁ hist ω := by
    funext ω
    by_cases hmem : ω ∈ s'
    · have hmem₀ : proj ω ∈ s₀ := hmem
      have hF : proj ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem₀⟩
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single (proj ω)]
      · simp [Y₁, C]
      · intro hist _ hne
        have hnot : ω ∉ C hist := fun h => hne (by simpa [C] using h.symm)
        simp [Y₁, Set.indicator_of_notMem hnot]
      · intro hnot
        exact absurd hF hnot
    · have hmem₀ : proj ω ∉ s₀ := hmem
      rw [Set.indicator_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun hist hhist => ?_
      have hne : proj ω ≠ hist := fun heq => hmem₀ (heq ▸ (Finset.mem_filter.mp hhist).2)
      have hnot : ω ∉ C hist := fun h => hne (by simpa [C] using h)
      simp [Y₁, Set.indicator_of_notMem hnot]
  have hstep_hist : ∀ hist : Fin t → X,
      (C hist).indicator (adaptiveBettingProcess stepFactor (t + 1)) =
        fun ω => Y₁ hist ω * Y₂ hist ω := by
    intro hist
    funext ω
    by_cases hω : ω ∈ C hist
    · have hproj : (fun j : Fin t => ω j.val) = hist := by simpa [C, proj] using hω
      simp only [Y₁, Y₂, Set.indicator_of_mem hω, adaptiveBettingProcess, Fin.prod_univ_castSucc]
      change (∏ k : Fin t, stepFactor k.val (fun j : Fin k.val => ω j.val) (ω k.val)) *
          stepFactor t (fun j : Fin t => ω j.val) (ω t) =
        (∏ k : Fin t, stepFactor k.val (fun j : Fin k.val => ω j.val) (ω k.val)) *
          stepFactor t hist (ω t)
      rw [hproj]
    · simp only [Y₁, Set.indicator_of_notMem hω, zero_mul]
  have hdecomp_succ :
      s'.indicator (adaptiveBettingProcess stepFactor (t + 1)) =
        fun ω => ∑ hist ∈ F, Y₁ hist ω * Y₂ hist ω := by
    funext ω
    by_cases hmem : ω ∈ s'
    · have hmem₀ : proj ω ∈ s₀ := hmem
      have hF : proj ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem₀⟩
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single (proj ω)]
      · have h1 := congrFun (hstep_hist (proj ω)) ω
        simpa [C] using h1
      · intro hist _ hne
        have hnot : ω ∉ C hist := fun h => hne (by simpa [C] using h.symm)
        simp [Y₁, Set.indicator_of_notMem hnot]
      · intro hnot
        exact absurd hF hnot
    · have hmem₀ : proj ω ∉ s₀ := hmem
      rw [Set.indicator_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun hist hhist => ?_
      have hne : proj ω ≠ hist := fun heq => hmem₀ (heq ▸ (Finset.mem_filter.mp hhist).2)
      have hnot : ω ∉ C hist := fun h => hne (by simpa [C] using h)
      simp [Y₁, Set.indicator_of_notMem hnot]
  have hindep_all : iIndepFun (fun (k : ℕ) (ω : ℕ → X) => ω k) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => lawToMeasure Q) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hindep_fin :
      IndepFun (fun (ω : ℕ → X) (k : Finset.range t) => ω k.val)
        (fun (ω : ℕ → X) (k : ({t} : Finset ℕ)) => ω k.val) μ :=
    hindep_all.indepFun_finset (Finset.range t) {t} (by simp) (fun k => measurable_pi_apply k)
  have hhist_le : ∀ hist : Fin t → X,
      ∫ ω, Y₁ hist ω * Y₂ hist ω ∂μ ≤ ∫ ω, Y₁ hist ω ∂μ := by
    intro hist
    let φ₁ : (Finset.range t → X) → ℝ := fun v =>
      if (fun k : Fin t => v ⟨k.val, Finset.mem_range.mpr k.isLt⟩) = hist then
        ∏ k : Fin t,
          stepFactor k.val
            (fun j : Fin k.val => v ⟨j.val, Finset.mem_range.mpr (lt_trans j.isLt k.isLt)⟩)
            (v ⟨k.val, Finset.mem_range.mpr k.isLt⟩)
      else 0
    let φ₂ : (({t} : Finset ℕ) → X) → ℝ := fun w =>
      stepFactor t hist (w ⟨t, Finset.mem_singleton_self t⟩)
    have hφ₁ : Measurable φ₁ := measurable_of_finite_discrete φ₁
    have hφ₂ : Measurable φ₂ := measurable_of_finite_discrete φ₂
    have hY₁_eq : Y₁ hist = φ₁ ∘ (fun (ω : ℕ → X) (k : Finset.range t) => ω k.val) := by
      funext ω
      dsimp only [Y₁, φ₁, Function.comp_apply]
      by_cases hω : ω ∈ C hist
      · have hproj : (fun k : Fin t => ω k.val) = hist := by simpa [C, proj] using hω
        rw [Set.indicator_of_mem hω, ite_eq_left hproj]
        rfl
      · have hproj : (fun k : Fin t => ω k.val) ≠ hist := by simpa [C, proj] using hω
        rw [Set.indicator_of_notMem hω, ite_eq_right hproj]
    have hY₂_eq : Y₂ hist = φ₂ ∘ (fun (ω : ℕ → X) (k : ({t} : Finset ℕ)) => ω k.val) := rfl
    have hY_indep : IndepFun (Y₁ hist) (Y₂ hist) μ := by
      rw [hY₁_eq, hY₂_eq]
      exact hindep_fin.comp hφ₁ hφ₂
    have hY₁_meas : AEStronglyMeasurable (Y₁ hist) μ :=
      (((adaptiveBettingProcess_stronglyAdapted stepFactor t).mono
        ((coordFiltration X).le t)).indicator (hC_meas hist)).aestronglyMeasurable
    have hY₂_meas : AEStronglyMeasurable (Y₂ hist) μ :=
      ((Measurable.of_discrete (f := stepFactor t hist)).comp
        (measurable_pi_apply t)).aestronglyMeasurable
    have hY₂_int : ∫ ω, Y₂ hist ω ∂μ = rejection Q (stepFactor t hist) := by
      have hmap : μ.map (fun ω : ℕ → X => ω t) = lawToMeasure Q :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ => lawToMeasure Q) t
      have heval_meas : Measurable (fun ω : ℕ → X => ω t) := measurable_pi_apply t
      have hf_meas : AEStronglyMeasurable (stepFactor t hist)
          (μ.map (fun ω : ℕ → X => ω t)) :=
        (Measurable.of_discrete (f := stepFactor t hist)).aestronglyMeasurable
      have hstep_map : ∫ ω, stepFactor t hist (ω t) ∂μ =
          ∫ x, stepFactor t hist x ∂(μ.map (fun ω : ℕ → X => ω t)) :=
        (integral_map heval_meas.aemeasurable hf_meas).symm
      change ∫ ω, stepFactor t hist (ω t) ∂μ = rejection Q (stepFactor t hist)
      rw [hstep_map, hmap, integral_lawToMeasure]
    have hY₁_nonneg : 0 ≤ ∫ ω, Y₁ hist ω ∂μ := by
      refine integral_nonneg fun ω => ?_
      change (0 : ℝ) ≤ Y₁ hist ω
      by_cases hω : ω ∈ C hist
      · simp only [Y₁, Set.indicator_of_mem hω, adaptiveBettingProcess]
        exact Finset.prod_nonneg fun k _ => hnonneg k.val _ _
      · simp only [Y₁, Set.indicator_of_notMem hω, le_refl]
    rw [hY_indep.integral_fun_mul_eq_mul_integral hY₁_meas hY₂_meas, hY₂_int]
    calc
      (∫ ω, Y₁ hist ω ∂μ) * rejection Q (stepFactor t hist)
        ≤ (∫ ω, Y₁ hist ω ∂μ) * 1 := mul_le_mul_of_nonneg_left (hmean t hist) hY₁_nonneg
      _ = ∫ ω, Y₁ hist ω ∂μ := mul_one _
  have hint_t : ∀ hist ∈ F, Integrable (Y₁ hist) μ := fun hist _ =>
    (adaptiveBettingProcess_integrable Q stepFactor t).indicator (hC_meas hist)
  have hint_succ : ∀ hist ∈ F, Integrable (fun ω => Y₁ hist ω * Y₂ hist ω) μ := by
    intro hist _
    rw [← hstep_hist hist]
    exact (adaptiveBettingProcess_integrable Q stepFactor (t + 1)).indicator (hC_meas hist)
  change ∫ ω in s', adaptiveBettingProcess stepFactor (t + 1) ω ∂μ ≤
    ∫ ω in s', adaptiveBettingProcess stepFactor t ω ∂μ
  rw [← integral_indicator hs_top, ← integral_indicator hs_top, hdecomp_succ, hdecomp_t,
    integral_finsetSum F hint_succ, integral_finsetSum F hint_t]
  exact Finset.sum_le_sum fun hist _ => hhist_le hist

noncomputable def adaptiveBettingProcess_testSupermartingale {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X)
    (stepFactor : ∀ t : ℕ, (Fin t → X) → X → ℝ)
    (hnonneg : ∀ t hist x, 0 ≤ stepFactor t hist x)
    (hmean : ∀ t hist, rejection Q (stepFactor t hist) ≤ 1) :
    TestSupermartingale (coordFiltration X) (iidStreamMeasure Q) where
  process := adaptiveBettingProcess stepFactor
  supermartingale := adaptiveBettingProcess_supermartingale Q stepFactor hnonneg hmean
  nonneg := fun _ ω => Finset.prod_nonneg fun k _ => hnonneg k.val _ _
  init_le_one := by
    simp [adaptiveBettingProcess]

noncomputable def adaptiveForecastStepFactor {K : ℕ}
    (pHat w : ∀ t : ℕ, (Fin t → Fin K) → Fin K → ℝ)
    (epsCal lam : ∀ t : ℕ, (Fin t → Fin K) → ℝ) :
    ∀ t : ℕ, (Fin t → Fin K) → Fin K → ℝ :=
  fun t hist k =>
    1 + lam t hist * forecastResidualScore (pHat t hist) (w t hist) (epsCal t hist) k

noncomputable def adaptiveForecastCalibrationProcess {K : ℕ}
    (pHat w : ∀ t : ℕ, (Fin t → Fin K) → Fin K → ℝ)
    (epsCal lam : ∀ t : ℕ, (Fin t → Fin K) → ℝ) :
    ℕ → (ℕ → Fin K) → ℝ :=
  adaptiveBettingProcess (adaptiveForecastStepFactor pHat w epsCal lam)

noncomputable def adaptiveForecastCalibrationTestSupermartingale {K : ℕ} (P : Law (Fin K))
    (PHat : ∀ t : ℕ, (Fin t → Fin K) → Law (Fin K))
    (w : ∀ t : ℕ, (Fin t → Fin K) → Fin K → ℝ)
    (epsCal lam : ∀ t : ℕ, (Fin t → Fin K) → ℝ)
    (hw : ∀ t hist j, 0 ≤ w t hist j ∧ w t hist j ≤ 1)
    (heps0 : ∀ t hist, 0 ≤ epsCal t hist)
    (heps1 : ∀ t hist, epsCal t hist ≤ 1)
    (hTV : ∀ t hist, totalVariation P (PHat t hist) ≤ epsCal t hist)
    (hlam0 : ∀ t hist, 0 ≤ lam t hist)
    (hlam1 : ∀ t hist, lam t hist ≤ 1) :
    TestSupermartingale (coordFiltration (Fin K)) (iidStreamMeasure P) :=
  adaptiveBettingProcess_testSupermartingale P
    (adaptiveForecastStepFactor (fun t hist => (PHat t hist).mass) w epsCal lam)
    (fun t hist k => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith [hlam0 t hist], hlam1 t hist⟩)
      (abs_forecastResidualScore_le_one (PHat t hist).nonneg (PHat t hist).total
        (hw t hist) (heps0 t hist) (heps1 t hist) k))
    (fun t hist => by
      unfold adaptiveForecastStepFactor
      rw [rejection_const_add_mul]
      have hdrift :
          lam t hist * rejection P (forecastResidualScore (PHat t hist).mass (w t hist)
            (epsCal t hist)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hlam0 t hist)
          (rejection_forecastResidualScore_nonpos_of_tv P (PHat t hist) (w t hist)
            (hw t hist) (hTV t hist))
      linarith)

theorem adaptiveForecastCalibration_anytime_valid {K : ℕ} (P : Law (Fin K))
    (PHat : ∀ t : ℕ, (Fin t → Fin K) → Law (Fin K))
    (w : ∀ t : ℕ, (Fin t → Fin K) → Fin K → ℝ)
    (epsCal lam : ∀ t : ℕ, (Fin t → Fin K) → ℝ)
    (hw : ∀ t hist j, 0 ≤ w t hist j ∧ w t hist j ≤ 1)
    (heps0 : ∀ t hist, 0 ≤ epsCal t hist)
    (heps1 : ∀ t hist, epsCal t hist ≤ 1)
    (hTV : ∀ t hist, totalVariation P (PHat t hist) ≤ epsCal t hist)
    (hlam0 : ∀ t hist, 0 ≤ lam t hist)
    (hlam1 : ∀ t hist, lam t hist ≤ 1) :
    let proc := adaptiveForecastCalibrationProcess
      (fun t hist => (PHat t hist).mass) w epsCal lam
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure P).real {ω | ∃ t : ℕ, 1 / α ≤ proc t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Fin K) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure P).real {ω | 1 / α ≤ proc (τ ω) ω} ≤ α) := by
  intro proc
  let M := adaptiveForecastCalibrationTestSupermartingale P PHat w epsCal lam
    hw heps0 heps1 hTV hlam0 hlam1
  exact ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα⟩

end ForecastCalibrationBetting

section ComputableForecastCert

def forecastResidualScoreRat {K : ℕ} (pHat w : Fin K → ℚ) (epsCal : ℚ) (k : Fin K) : ℚ :=
  (w k - ∑ j : Fin K, pHat j * w j - epsCal) / 2

def evalForecastCalibrationBettingRat {K : ℕ} (pHat w : Fin K → ℚ) (epsCal lam : ℚ)
    (obs : List (Fin K)) : RatInterval :=
  evalBettingWealthRatTR
    (obs.map fun k => (lam, RatInterval.point (forecastResidualScoreRat pHat w epsCal k)))

def forecastTvBudgetRat (epsF dt : ℚ) : ℚ :=
  epsF * dt / 2

def evalExpShiftNegRat (n : ℕ) (mRat fkDtRat : ℚ) : RatInterval :=
  evalExpNegRat n (RatInterval.point (mRat - fkDtRat))

theorem evalExpShiftNegRat_mem (n : ℕ) {mRat fkDtRat : ℚ} (hle : fkDtRat ≤ mRat) :
    (evalExpShiftNegRat n mRat fkDtRat).containsReal
      (Real.exp ((fkDtRat : ℝ) - (mRat : ℝ))) := by
  have hx0 : (0 : ℝ) ≤ ((mRat - fkDtRat : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (sub_nonneg.mpr hle)
  have hmem := evalExpNegRat_mem n hx0 (RatInterval.point_mem (mRat - fkDtRat))
  have hrew : -((mRat - fkDtRat : ℚ) : ℝ) = (fkDtRat : ℝ) - (mRat : ℝ) := by
    push_cast
    ring
  rwa [hrew] at hmem

theorem forecastResidualScoreRat_cast {K : ℕ} (pHat w : Fin K → ℚ) (epsCal : ℚ) (k : Fin K) :
    (forecastResidualScoreRat pHat w epsCal k : ℝ) =
      forecastResidualScore (fun j => (pHat j : ℝ)) (fun j => (w j : ℝ)) (epsCal : ℝ) k := by
  unfold forecastResidualScoreRat forecastResidualScore
  push_cast
  rfl

theorem evalForecastCalibrationBettingRat_ofFn_mem {K L : ℕ}
    (pHat w : Fin K → ℚ) (epsCal lam : ℚ) (obs : Fin L → Fin K) :
    (evalForecastCalibrationBettingRat pHat w epsCal lam (List.ofFn obs)).containsReal
      (bettingFiniteVal
        (forecastResidualScore (fun j => (pHat j : ℝ)) (fun j => (w j : ℝ)) (epsCal : ℝ))
        (lam : ℝ) L obs) := by
  unfold evalForecastCalibrationBettingRat bettingFiniteVal
  rw [evalBettingWealthRatTR_eq, List.map_ofFn]
  have h := evalBettingWealthRat_ofFn_mem
    ((fun k => (lam, RatInterval.point (forecastResidualScoreRat pHat w epsCal k))) ∘ obs)
    (fun t => (forecastResidualScoreRat pHat w epsCal (obs t) : ℝ))
    (fun t => RatInterval.point_mem (forecastResidualScoreRat pHat w epsCal (obs t)))
  simpa only [Function.comp_apply, forecastResidualScoreRat_cast] using h

noncomputable def ratSimplexLaw {K : ℕ} (p : Fin K → ℚ) (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j : Fin K, p j = 1) : Law (Fin K) where
  mass j := (p j : ℝ)
  nonneg j := Rat.cast_nonneg.mpr (hp0 j)
  total := by
    have hcast : ((∑ j : Fin K, p j : ℚ) : ℝ) = (1 : ℝ) := by
      rw [hp1]
      norm_num
    simpa [Rat.cast_sum] using hcast

private lemma totalVariation_triangle {X : Type*} [Fintype X] (P Q R : Law X) :
    totalVariation P R ≤ totalVariation P Q + totalVariation Q R := by
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact Finset.sum_le_sum fun x _ => abs_sub_le (P.mass x) (Q.mass x) (R.mass x)

theorem forecastCalibration_computable_ball_confidence_set_sound {K L : ℕ} {x : Fin K → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (f fHat : Fin K → ℝ)
    {dt epsF : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ epsF)
    (herr : ∀ k, |f k - fHat k| ≤ epsF)
    (pHat w : Fin K → ℚ) (hpHat0 : ∀ j, 0 ≤ pHat j) (hpHat1 : ∑ j : Fin K, pHat j = 1)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    {epsCal lam : ℚ} (hepsCal0 : 0 ≤ epsCal) (hepsCal1 : epsCal ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hbudget :
      epsF * dt / 2 +
        totalVariation (forecastLaw x hx0 hx1 fHat dt) (ratSimplexLaw pHat hpHat0 hpHat1) ≤
      (epsCal : ℝ))
    (P : Law (Fin L → Fin K)) {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid (forecastLaw x hx0 hx1 f dt) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun obs =>
        decideConfidenceSetMembershipRat α δ
          (evalForecastCalibrationBettingRat pHat w epsCal lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalForecastCalibrationBettingRat pHat w epsCal lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  let Qstep := forecastLaw x hx0 hx1 f dt
  let Qhat := forecastLaw x hx0 hx1 fHat dt
  let Prat := ratSimplexLaw pHat hpHat0 hpHat1
  have hTV_fit : totalVariation Qstep Qhat ≤ epsF * dt / 2 :=
    tv_forecastFreq_le_half_of_fitness_err hx0 hx1 f fHat hdt heps herr
  have hTV_cal : totalVariation Qstep Prat ≤ (epsCal : ℝ) :=
    (totalVariation_triangle Qstep Qhat Prat).trans (by linarith)
  have hwR : ∀ j, 0 ≤ (w j : ℝ) ∧ (w j : ℝ) ≤ 1 := fun j =>
    ⟨Rat.cast_nonneg.mpr (hw j).1, by exact_mod_cast (hw j).2⟩
  let e := forecastCalibrationFiniteEValue Qstep Prat (fun j => (w j : ℝ)) hwR
    (Rat.cast_nonneg.mpr hepsCal0) (by exact_mod_cast hepsCal1) hTV_cal
    (Rat.cast_nonneg.mpr hlam0) (by exact_mod_cast hlam1) L
  exact computable_ball_confidence_set_sound
    (Θ := Unit) (E := fun _ => e.val)
    (B := fun _ obs => evalForecastCalibrationBettingRat pHat w epsCal lam (List.ofFn obs))
    P (iid Qstep L) (θ := ())
    (fun obs => evalForecastCalibrationBettingRat_ofFn_mem pHat w epsCal lam obs)
    e.nonneg e.expect_le_one hα hTV

theorem witness_forecast_regime_shift_detected :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalForecastCalibrationBettingRat
        (K := 3)
        (fun k => if k.val = 0 then 1 / 5 else 2 / 5)
        (fun k => if k.val = 0 then 1 else 0)
        (forecastTvBudgetRat (1 / 10) 1)
        1
        [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
         ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
         ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]) = true := by
  decide +kernel

theorem witness_forecast_exp_ball_certified :
    (evalExpShiftNegRat 4 1 1).lo = 1 ∧ (evalExpShiftNegRat 4 1 1).hi = 1 ∧
    (60 / 100 : ℚ) ≤ (evalExpShiftNegRat 4 1 (1 / 2)).lo ∧
      (evalExpShiftNegRat 4 1 (1 / 2)).hi ≤ (61 / 100 : ℚ) ∧
    (36 / 100 : ℚ) ≤ (evalExpShiftNegRat 4 1 0).lo ∧
      (evalExpShiftNegRat 4 1 0).hi ≤ (37 / 100 : ℚ) := by
  decide +kernel

end ComputableForecastCert

end Rhone.Statistics.EvolutionaryForecasting
