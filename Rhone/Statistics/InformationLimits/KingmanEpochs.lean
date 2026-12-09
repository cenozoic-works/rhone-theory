/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.InformationLimits.Horizons
public import Rhone.Coalescent.LineageCountLaw
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.IntermediateValue

/-! # Exact Kingman epoch Fisher information, Gamma-scale horizons, and logarithmic bounds -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace Rhone.Statistics.InformationLimits

open DependenceBudget DependentPairedTest

section ExponentialIntegrals

def expPolyTail (k : ℕ) (lam t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1), (lam * t) ^ i / (i.factorial : ℝ)) * Real.exp (-lam * t)

private lemma hasDerivAt_expPolyTail (k : ℕ) (lam t : ℝ) :
    HasDerivAt (expPolyTail k lam)
      (-lam * ((lam * t) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * t)) t := by
  induction k with
  | zero =>
    unfold expPolyTail
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    have h := ((hasDerivAt_id' t).const_mul (-lam)).exp
    convert h using 1
    ring
  | succ k ih =>
    have hsplit : expPolyTail (k + 1) lam =
        fun x => expPolyTail k lam x +
          ((lam * x) ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp (-lam * x) := by
      funext x
      unfold expPolyTail
      rw [Finset.sum_range_succ, add_mul]
    rw [hsplit]
    have hpow : HasDerivAt (fun x => (lam * x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (lam * ((lam * t) ^ k / (k.factorial : ℝ))) t := by
      have h1 : HasDerivAt (fun x => lam * x) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      have h2 := (h1.pow (k + 1)).div_const (((k + 1).factorial : ℝ))
      convert h2 using 1
      rw [Nat.factorial_succ]
      push_cast
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hkf, hk1]
    have hexp : HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
      have h := ((hasDerivAt_id' t).const_mul (-lam)).exp
      convert h using 1
      ring
    have hprod := hpow.mul hexp
    have hsum := ih.add hprod
    convert hsum using 1
    ring

private lemma tendsto_expPolyTail_zero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (expPolyTail k lam) atTop (𝓝 0) := by
  have heq : expPolyTail k lam = fun t =>
      ∑ i ∈ Finset.range (k + 1),
        (((i.factorial : ℝ)⁻¹) * ((lam * t) ^ i * Real.exp (-(lam * t)))) := by
    funext t
    unfold expPolyTail
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_mul]
    ring
  rw [heq]
  have hsum : Tendsto (fun t => ∑ i ∈ Finset.range (k + 1),
      (((i.factorial : ℝ)⁻¹) * ((lam * t) ^ i * Real.exp (-(lam * t)))))
      atTop (𝓝 (∑ _i ∈ Finset.range (k + 1), (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      Tendsto.const_mul_atTop hlam tendsto_id
    have hbase : Tendsto (fun t : ℝ => (lam * t) ^ i * Real.exp (-(lam * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp hmul
    simpa using hbase.const_mul ((i.factorial : ℝ)⁻¹)
  simpa using hsum

private lemma expPolyTail_zero (k : ℕ) (lam : ℝ) : expPolyTail k lam 0 = 1 := by
  unfold expPolyTail
  rw [mul_zero, mul_zero, Real.exp_zero, mul_one, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_pow_mul_exp_antideriv (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt
      (fun x => -((k.factorial : ℝ) / lam ^ (k + 1)) * expPolyTail k lam x)
      (t ^ k * Real.exp (-lam * t)) t := by
  have hd := (hasDerivAt_expPolyTail k lam t).const_mul (-((k.factorial : ℝ) / lam ^ (k + 1)))
  convert hd using 1
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hlam' : lam ≠ 0 := hlam.ne'
  rw [mul_pow]
  field_simp [hkf, hlam']
  ring

theorem integrableOn_pow_mul_exp_neg (k : ℕ) {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-lam * t)) (Set.Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (l := 0)
    (fun t _ => hasDerivAt_pow_mul_exp_antideriv k hlam t)
    (fun t ht => mul_nonneg (pow_nonneg (ha.trans ht.out.le) k) (Real.exp_pos _).le) ?_
  have h := (tendsto_expPolyTail_zero k hlam).const_mul (-((k.factorial : ℝ) / lam ^ (k + 1)))
  simpa using h

theorem integral_Ioi_pow_mul_exp_neg (k : ℕ) {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, t ^ k * Real.exp (-lam * t) =
      ((k.factorial : ℝ) / lam ^ (k + 1)) * expPolyTail k lam a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (l := 0)
    (fun t _ => hasDerivAt_pow_mul_exp_antideriv k hlam t)
    (fun t ht => mul_nonneg (pow_nonneg (ha.trans ht.out.le) k) (Real.exp_pos _).le)
    (by
      have ht := (tendsto_expPolyTail_zero k hlam).const_mul (-((k.factorial : ℝ) / lam ^ (k + 1)))
      simpa using ht)
  rw [h]
  ring

theorem integral_Ioi_zero_pow_mul_exp_neg (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-lam * t) =
      (k.factorial : ℝ) / lam ^ (k + 1) := by
  rw [integral_Ioi_pow_mul_exp_neg k hlam le_rfl, expPolyTail_zero, mul_one]

end ExponentialIntegrals

section EpochFisherInformation

def expDensity (lam t : ℝ) : ℝ :=
  lam * Real.exp (-lam * t)

def censoredCoalInd (h t : ℝ) : ℝ :=
  if t < h then 1 else 0

def censoredPairTime (c h t : ℝ) : ℝ :=
  c * min t h

def censoredExpScore (c θ h t : ℝ) : ℝ :=
  -(censoredCoalInd h t - Real.exp (-θ) * censoredPairTime c h t)

theorem integrableOn_expDensity {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    IntegrableOn (expDensity lam) (Set.Ioi a) := by
  have h := (integrableOn_pow_mul_exp_neg 0 hlam ha).const_mul lam
  have heq : (fun t : ℝ => lam * (t ^ 0 * Real.exp (-lam * t))) = expDensity lam := by
    funext t
    unfold expDensity
    simp
  rwa [heq] at h

theorem integral_Ioi_expDensity {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, expDensity lam t = Real.exp (-lam * a) := by
  have h := integral_Ioi_pow_mul_exp_neg 0 hlam ha
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    expPolyTail, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, div_one] at h
  change ∫ t in Set.Ioi a, lam * Real.exp (-lam * t) = Real.exp (-lam * a)
  rw [integral_const_mul, h]
  field_simp [hlam.ne']

theorem integral_Ioi_zero_expDensity {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), expDensity lam t = 1 := by
  rw [integral_Ioi_expDensity hlam le_rfl, mul_zero, Real.exp_zero]

private lemma split_Ioi_at {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hf1 : IntegrableOn f (Set.Ioo 0 h)) (hf2 : IntegrableOn f (Set.Ici h)) :
    ∫ t in Set.Ioi (0 : ℝ), f t = (∫ t in Set.Ioo 0 h, f t) + ∫ t in Set.Ici h, f t := by
  have hunion : Set.Ioo (0 : ℝ) h ∪ Set.Ici h = Set.Ioi 0 := Set.Ioo_union_Ici_eq_Ioi hh
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) h) (Set.Ici h) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_le_of_gt ht1.2 ht2
  rw [← hunion, setIntegral_union hdisj measurableSet_Ici hf1 hf2]

theorem censored_exp_prob_coal {c θ h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    let lam := c * Real.exp (-θ)
    ∫ t in Set.Ioi (0 : ℝ), censoredCoalInd h t * expDensity lam t = 1 - Real.exp (-lam * h) := by
  intro lam
  have hlam : 0 < lam := mul_pos hc (Real.exp_pos _)
  have hf1 : IntegrableOn (fun t => censoredCoalInd h t * expDensity lam t) (Set.Ioo 0 h) := by
    have hcont : ContinuousOn (expDensity lam) (Set.Icc 0 h) := by
      unfold expDensity
      fun_prop
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp [censoredCoalInd, ht.2]
  have hf2 : IntegrableOn (fun t => censoredCoalInd h t * expDensity lam t) (Set.Ici h) := by
    refine (integrableOn_zero (s := Set.Ici h)).congr_fun ?_ measurableSet_Ici
    intro t ht
    simp [censoredCoalInd, not_lt.mpr ht]
  rw [split_Ioi_at hh _ hf1 hf2]
  have hi2 : ∫ t in Set.Ici h, censoredCoalInd h t * expDensity lam t = 0 := by
    have hcongr : ∀ t ∈ Set.Ici h, censoredCoalInd h t * expDensity lam t = 0 := fun t ht => by
      simp [censoredCoalInd, not_lt.mpr ht]
    rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_zero]
  have hi1 : ∫ t in Set.Ioo 0 h, censoredCoalInd h t * expDensity lam t =
      1 - Real.exp (-lam * h) := by
    have hcongr : ∀ t ∈ Set.Ioo 0 h, censoredCoalInd h t * expDensity lam t = expDensity lam t :=
      fun t ht => by simp [censoredCoalInd, ht.2]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
    have hd : ∀ t ∈ Set.uIcc 0 h,
        HasDerivAt (fun x => -Real.exp (-lam * x)) (expDensity lam t) t := by
      intro t _
      have h0 : HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
        have h := ((hasDerivAt_id' t).const_mul (-lam)).exp
        convert h using 1
        ring
      convert h0.neg using 1
      unfold expDensity
      ring
    have hint : IntervalIntegrable (expDensity lam) volume 0 h := by
      apply Continuous.intervalIntegrable
      unfold expDensity
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
    ring
  linarith

private lemma censoredExpScore_eq_lt {c θ h t : ℝ} (ht : t < h) :
    censoredExpScore c θ h t = c * Real.exp (-θ) * t - 1 := by
  unfold censoredExpScore censoredCoalInd censoredPairTime
  rw [ite_eq_left ht, min_eq_left ht.le]
  ring

private lemma censoredExpScore_eq_ge {c θ h t : ℝ} (ht : h ≤ t) :
    censoredExpScore c θ h t = c * Real.exp (-θ) * h := by
  unfold censoredExpScore censoredCoalInd censoredPairTime
  rw [ite_eq_right (not_lt.mpr ht), min_eq_right ht]
  ring

theorem integrableOn_censoredExpScore_mul_expDensity {c θ h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    let lam := c * Real.exp (-θ)
    IntegrableOn (fun t => censoredExpScore c θ h t * expDensity lam t) (Set.Ioi 0) := by
  intro lam
  have hlam : 0 < lam := mul_pos hc (Real.exp_pos _)
  have hunion : Set.Ioo (0 : ℝ) h ∪ Set.Ici h = Set.Ioi 0 := Set.Ioo_union_Ici_eq_Ioi hh
  rw [← hunion, integrableOn_union]
  constructor
  · have hcont : ContinuousOn (fun t => (lam * t - 1) * expDensity lam t) (Set.Icc 0 h) := by
      unfold expDensity
      fun_prop
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [censoredExpScore_eq_lt ht.2]
  · have hi : IntegrableOn (fun t => (lam * h) * expDensity lam t) (Set.Ici h) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_expDensity hlam hh.le).const_mul (lam * h)
    refine hi.congr_fun ?_ measurableSet_Ici
    intro t ht
    dsimp only
    rw [censoredExpScore_eq_ge ht]

theorem integrableOn_censoredExpScore_sq_mul_expDensity {c θ h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    let lam := c * Real.exp (-θ)
    IntegrableOn (fun t => censoredExpScore c θ h t ^ 2 * expDensity lam t) (Set.Ioi 0) := by
  intro lam
  have hlam : 0 < lam := mul_pos hc (Real.exp_pos _)
  have hunion : Set.Ioo (0 : ℝ) h ∪ Set.Ici h = Set.Ioi 0 := Set.Ioo_union_Ici_eq_Ioi hh
  rw [← hunion, integrableOn_union]
  constructor
  · have hcont : ContinuousOn (fun t => (lam * t - 1) ^ 2 * expDensity lam t) (Set.Icc 0 h) := by
      unfold expDensity
      fun_prop
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [censoredExpScore_eq_lt ht.2]
  · have hi : IntegrableOn (fun t => (lam * h) ^ 2 * expDensity lam t) (Set.Ici h) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_expDensity hlam hh.le).const_mul ((lam * h) ^ 2)
    refine hi.congr_fun ?_ measurableSet_Ici
    intro t ht
    dsimp only
    rw [censoredExpScore_eq_ge ht]

theorem censored_exp_score_mean_zero {c θ h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    let lam := c * Real.exp (-θ)
    ∫ t in Set.Ioi (0 : ℝ), censoredExpScore c θ h t * expDensity lam t = 0 := by
  intro lam
  have hlam : 0 < lam := mul_pos hc (Real.exp_pos _)
  have htot := integrableOn_censoredExpScore_mul_expDensity (θ := θ) hc hh
  have hf1 : IntegrableOn (fun t => censoredExpScore c θ h t * expDensity lam t) (Set.Ioo 0 h) :=
    htot.mono_set (fun t ht => ht.1)
  have hf2 : IntegrableOn (fun t => censoredExpScore c θ h t * expDensity lam t) (Set.Ici h) :=
    htot.mono_set (fun t ht => hh.trans_le ht)
  rw [split_Ioi_at hh _ hf1 hf2]
  have hi1 : ∫ t in Set.Ioo 0 h, censoredExpScore c θ h t * expDensity lam t =
      -h * lam * Real.exp (-lam * h) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => by
      rw [censoredExpScore_eq_lt ht.2]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
    have hd : ∀ t ∈ Set.uIcc 0 h,
        HasDerivAt (fun x => -x * lam * Real.exp (-lam * x))
          ((lam * t - 1) * expDensity lam t) t := by
      intro t _
      have h1 : HasDerivAt (fun x => -x * lam) (-lam) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const lam
      have h2 : HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
        have h := ((hasDerivAt_id' t).const_mul (-lam)).exp
        convert h using 1
        ring
      convert h1.mul h2 using 1
      unfold expDensity
      ring
    have hint : IntervalIntegrable (fun t => (lam * t - 1) * expDensity lam t) volume 0 h := by
      apply Continuous.intervalIntegrable
      unfold expDensity
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
  have hi2 : ∫ t in Set.Ici h, censoredExpScore c θ h t * expDensity lam t =
      lam * h * Real.exp (-lam * h) := by
    rw [setIntegral_congr_fun measurableSet_Ici (fun t ht => by
      rw [censoredExpScore_eq_ge ht]),
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_expDensity hlam hh.le]
  rw [hi1, hi2]
  ring

theorem censored_exp_score_sq_eq_prob_coal {c θ h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    let lam := c * Real.exp (-θ)
    ∫ t in Set.Ioi (0 : ℝ), censoredExpScore c θ h t ^ 2 * expDensity lam t =
      1 - Real.exp (-lam * h) := by
  intro lam
  have hlam : 0 < lam := mul_pos hc (Real.exp_pos _)
  have htot := integrableOn_censoredExpScore_sq_mul_expDensity (θ := θ) hc hh
  have hf1 : IntegrableOn (fun t => censoredExpScore c θ h t ^ 2 * expDensity lam t)
      (Set.Ioo 0 h) :=
    htot.mono_set (fun t ht => ht.1)
  have hf2 : IntegrableOn (fun t => censoredExpScore c θ h t ^ 2 * expDensity lam t)
      (Set.Ici h) :=
    htot.mono_set (fun t ht => hh.trans_le ht)
  rw [split_Ioi_at hh _ hf1 hf2]
  have hi1 : ∫ t in Set.Ioo 0 h, censoredExpScore c θ h t ^ 2 * expDensity lam t =
      1 - ((lam * h) ^ 2 + 1) * Real.exp (-lam * h) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => by
      rw [censoredExpScore_eq_lt ht.2]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
    have hd : ∀ t ∈ Set.uIcc 0 h,
        HasDerivAt (fun x => -((lam * x) ^ 2 + 1) * Real.exp (-lam * x))
          ((lam * t - 1) ^ 2 * expDensity lam t) t := by
      intro t _
      have h1 : HasDerivAt (fun x => -((lam * x) ^ 2 + 1)) (-2 * lam ^ 2 * t) t := by
        have ha : HasDerivAt (fun x => lam * x) lam t := by
          simpa using (hasDerivAt_id t).const_mul lam
        have hb := ((ha.pow 2).add_const (1 : ℝ)).neg
        convert hb using 1
        ring
      have h2 : HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
        have h := ((hasDerivAt_id' t).const_mul (-lam)).exp
        convert h using 1
        ring
      convert h1.mul h2 using 1
      unfold expDensity
      ring
    have hint : IntervalIntegrable (fun t => (lam * t - 1) ^ 2 * expDensity lam t) volume 0 h := by
      apply Continuous.intervalIntegrable
      unfold expDensity
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
    ring
  have hi2 : ∫ t in Set.Ici h, censoredExpScore c θ h t ^ 2 * expDensity lam t =
      (lam * h) ^ 2 * Real.exp (-lam * h) := by
    rw [setIntegral_congr_fun measurableSet_Ici (fun t ht => by
      rw [censoredExpScore_eq_ge ht]),
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_expDensity hlam hh.le]
  rw [hi1, hi2]
  ring

theorem uncensored_exp_score_mean_zero {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - lam * t) * (lam * Real.exp (-lam * t)) = 0 := by
  have h0 := integrableOn_pow_mul_exp_neg 0 hlam le_rfl
  have h1 := integrableOn_pow_mul_exp_neg 1 hlam le_rfl
  have heq : (fun t : ℝ => (1 - lam * t) * (lam * Real.exp (-lam * t))) =
      fun t => lam * (t ^ 0 * Real.exp (-lam * t)) - lam ^ 2 * (t ^ 1 * Real.exp (-lam * t)) := by
    funext t
    ring
  rw [heq, integral_sub (h0.const_mul lam) (h1.const_mul (lam ^ 2)),
    integral_const_mul, integral_const_mul,
    integral_Ioi_zero_pow_mul_exp_neg 0 hlam,
    integral_Ioi_zero_pow_mul_exp_neg 1 hlam]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  field_simp [hlam.ne']
  ring

theorem uncensored_exp_score_sq_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - lam * t) ^ 2 * (lam * Real.exp (-lam * t)) = 1 := by
  have h0 := integrableOn_pow_mul_exp_neg 0 hlam le_rfl
  have h1 := integrableOn_pow_mul_exp_neg 1 hlam le_rfl
  have h2 := integrableOn_pow_mul_exp_neg 2 hlam le_rfl
  have h01 : IntegrableOn
      (fun t => lam * (t ^ 0 * Real.exp (-lam * t)) - 2 * lam ^ 2 * (t ^ 1 * Real.exp (-lam * t)))
      (Set.Ioi 0) :=
    (h0.const_mul lam).sub (h1.const_mul (2 * lam ^ 2))
  have heq : (fun t : ℝ => (1 - lam * t) ^ 2 * (lam * Real.exp (-lam * t))) =
      fun t =>
        (lam * (t ^ 0 * Real.exp (-lam * t)) - 2 * lam ^ 2 * (t ^ 1 * Real.exp (-lam * t))) +
          lam ^ 3 * (t ^ 2 * Real.exp (-lam * t)) := by
    funext t
    ring
  rw [heq,
    integral_add h01 (h2.const_mul (lam ^ 3)),
    integral_sub (h0.const_mul lam) (h1.const_mul (2 * lam ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_zero_pow_mul_exp_neg 0 hlam,
    integral_Ioi_zero_pow_mul_exp_neg 1 hlam,
    integral_Ioi_zero_pow_mul_exp_neg 2 hlam]
  norm_num [Nat.factorial]
  field_simp [hlam.ne']
  ring

private lemma integrableOn_uncensored_score {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => -(1 - lam * t) * expDensity lam t) (Set.Ioi 0) := by
  have h0 := integrableOn_pow_mul_exp_neg 0 hlam le_rfl
  have h1 := integrableOn_pow_mul_exp_neg 1 hlam le_rfl
  have heq : (fun t : ℝ => -(1 - lam * t) * expDensity lam t) =
      fun t => lam ^ 2 * (t ^ 1 * Real.exp (-lam * t)) - lam * (t ^ 0 * Real.exp (-lam * t)) := by
    funext t
    unfold expDensity
    ring
  rw [heq]
  exact (h1.const_mul (lam ^ 2)).sub (h0.const_mul lam)

private lemma integrableOn_uncensored_score_sq {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => (-(1 - lam * t)) ^ 2 * expDensity lam t) (Set.Ioi 0) := by
  have h0 := integrableOn_pow_mul_exp_neg 0 hlam le_rfl
  have h1 := integrableOn_pow_mul_exp_neg 1 hlam le_rfl
  have h2 := integrableOn_pow_mul_exp_neg 2 hlam le_rfl
  have heq : (fun t : ℝ => (-(1 - lam * t)) ^ 2 * expDensity lam t) =
      fun t =>
        (lam * (t ^ 0 * Real.exp (-lam * t)) - 2 * lam ^ 2 * (t ^ 1 * Real.exp (-lam * t))) +
          lam ^ 3 * (t ^ 2 * Real.exp (-lam * t)) := by
    funext t
    unfold expDensity
    ring
  rw [heq]
  exact ((h0.const_mul lam).sub (h1.const_mul (2 * lam ^ 2))).add (h2.const_mul (lam ^ 3))

structure EpochClockKernel (m : ℕ) (S : Type*) [MeasurableSpace S] where
  active : S → Bool
  ep : S → Fin m
  rateCoeff : S → ℝ
  rateCoeff_pos : ∀ x, 0 < rateCoeff x
  censored : S → Bool
  horizon : S → ℝ
  horizon_pos : ∀ x, 0 < horizon x
  next : S → ℝ → S
  measurable_active : Measurable active
  measurable_ep : Measurable ep
  measurable_rateCoeff : Measurable rateCoeff
  measurable_censored : Measurable censored
  measurable_horizon : Measurable horizon
  measurable_next : Measurable (fun p : S × ℝ => next p.1 p.2)

variable {m : ℕ} {S : Type*} [MeasurableSpace S]

def EpochClockKernel.stageCoal (P : EpochClockKernel m S) (x : S) (t : ℝ) (w : Fin m) : ℝ :=
  if P.active x = true ∧ P.ep x = w then
    if P.censored x = true then censoredCoalInd (P.horizon x) t else 1
  else 0

def EpochClockKernel.stageScore (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (x : S) (t : ℝ) (w : Fin m) : ℝ :=
  if P.active x = true ∧ P.ep x = w then
    if P.censored x = true then censoredExpScore (P.rateCoeff x) (θ (P.ep x)) (P.horizon x) t
    else -(1 - P.rateCoeff x * Real.exp (-θ (P.ep x)) * t)
  else 0

def EpochClockKernel.totalCoal (P : EpochClockKernel m S) :
    ∀ K : ℕ, S → (Fin K → ℝ) → Fin m → ℝ
  | 0, _, _, _ => 0
  | K + 1, x, ts, w =>
      P.stageCoal x (ts 0) w + P.totalCoal K (P.next x (ts 0)) (Fin.tail ts) w

def EpochClockKernel.totalScore (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K : ℕ, S → (Fin K → ℝ) → Fin m → ℝ
  | 0, _, _, _ => 0
  | K + 1, x, ts, w =>
      P.stageScore θ x (ts 0) w + P.totalScore θ K (P.next x (ts 0)) (Fin.tail ts) w

def EpochClockKernel.stepExpect (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (x : S) (g : ℝ → ℝ) : ℝ :=
  if P.active x = true then
    ∫ t in Set.Ioi (0 : ℝ), g t * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
  else g 0

def EpochClockKernel.seqExpect (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K : ℕ, S → ((Fin K → ℝ) → ℝ) → ℝ
  | 0, _, F => F Fin.elim0
  | K + 1, x, F =>
      P.stepExpect θ x fun t => P.seqExpect θ K (P.next x t) fun ts => F (Fin.cons t ts)

private def SeqIntegrable (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K : ℕ, S → ((Fin K → ℝ) → ℝ) → Prop
  | 0, _, _ => True
  | K + 1, x, F =>
      (∀ t : ℝ, SeqIntegrable P θ K (P.next x t) (fun ts => F (Fin.cons t ts))) ∧
      (P.active x = true →
        IntegrableOn
          (fun t =>
            P.seqExpect θ K (P.next x t) (fun ts => F (Fin.cons t ts)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0))

private lemma stepExpect_const (P : EpochClockKernel m S) (θ : Fin m → ℝ) (x : S) (c : ℝ) :
    P.stepExpect θ x (fun _ => c) = c := by
  unfold EpochClockKernel.stepExpect
  split_ifs with hact
  · have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
      mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
    rw [integral_const_mul, integral_Ioi_zero_expDensity hlam, mul_one]
  · rfl

private lemma stepExpect_add (P : EpochClockKernel m S) (θ : Fin m → ℝ) (x : S)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : P.active x = true →
      IntegrableOn (fun t => g₁ t * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
        (Set.Ioi 0))
    (hg₂ : P.active x = true →
      IntegrableOn (fun t => g₂ t * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
        (Set.Ioi 0)) :
    P.stepExpect θ x (fun t => g₁ t + g₂ t) =
      P.stepExpect θ x g₁ + P.stepExpect θ x g₂ := by
  unfold EpochClockKernel.stepExpect
  split_ifs with hact
  · simp only [add_mul]
    exact integral_add (hg₁ hact) (hg₂ hact)
  · rfl

private lemma seqIntegrable_const (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K x (c : ℝ),
      SeqIntegrable P θ K x (fun _ => c) ∧ P.seqExpect θ K x (fun _ => c) = c
  | 0, _, _ => ⟨trivial, rfl⟩
  | K + 1, x, c => by
    have ih := fun t => seqIntegrable_const P θ K (P.next x t) c
    refine ⟨⟨fun t => (ih t).1, fun _ => ?_⟩, ?_⟩
    · simp only [fun t => (ih t).2]
      have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
        mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
      exact (integrableOn_expDensity hlam le_rfl).const_mul c
    · dsimp only [EpochClockKernel.seqExpect]
      simp only [fun t => (ih t).2]
      exact stepExpect_const P θ x c

private lemma seqIntegrable_const_mul (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K x (c : ℝ) {F : (Fin K → ℝ) → ℝ},
      SeqIntegrable P θ K x F →
      SeqIntegrable P θ K x (fun ts => c * F ts) ∧
        P.seqExpect θ K x (fun ts => c * F ts) = c * P.seqExpect θ K x F
  | 0, _, _, _, _ => ⟨trivial, rfl⟩
  | K + 1, x, c, F, ⟨h1, h2⟩ => by
    have ih := fun t => seqIntegrable_const_mul P θ K (P.next x t) c (h1 t)
    refine ⟨⟨fun t => (ih t).1, fun hact => ?_⟩, ?_⟩
    · have hmul : IntegrableOn
          (fun t => c * (P.seqExpect θ K (P.next x t) (fun ts => F (Fin.cons t ts)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t))
          (Set.Ioi 0) := (h2 hact).const_mul c
      refine hmul.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [(ih t).2, mul_assoc]
    · dsimp only [EpochClockKernel.seqExpect]
      unfold EpochClockKernel.stepExpect
      split_ifs with hact
      · rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          dsimp only
          rw [(ih t).2, mul_assoc]
      · exact (ih 0).2

private lemma seqIntegrable_add (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K x {F₁ F₂ : (Fin K → ℝ) → ℝ},
      SeqIntegrable P θ K x F₁ → SeqIntegrable P θ K x F₂ →
      SeqIntegrable P θ K x (fun ts => F₁ ts + F₂ ts) ∧
        P.seqExpect θ K x (fun ts => F₁ ts + F₂ ts) =
          P.seqExpect θ K x F₁ + P.seqExpect θ K x F₂
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | K + 1, x, F₁, F₂, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ => by
    have ih := fun t => seqIntegrable_add P θ K (P.next x t) (h1a t) (h2a t)
    refine ⟨⟨fun t => (ih t).1, fun hact => ?_⟩, ?_⟩
    · have hsum : IntegrableOn
          (fun t =>
            P.seqExpect θ K (P.next x t) (fun ts => F₁ (Fin.cons t ts)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t +
            P.seqExpect θ K (P.next x t) (fun ts => F₂ (Fin.cons t ts)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := (h1b hact).add (h2b hact)
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [(ih t).2, add_mul]
    · dsimp only [EpochClockKernel.seqExpect]
      unfold EpochClockKernel.stepExpect
      split_ifs with hact
      · rw [← integral_add (h1b hact) (h2b hact)]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          dsimp only
          rw [(ih t).2, add_mul]
      · exact (ih 0).2

private lemma stageCoal_bounds (P : EpochClockKernel m S) (x : S) (t : ℝ) (w : Fin m) :
    0 ≤ P.stageCoal x t w ∧ P.stageCoal x t w ≤ 1 := by
  unfold EpochClockKernel.stageCoal censoredCoalInd
  split_ifs <;> norm_num

private lemma measurable_stageCoal (P : EpochClockKernel m S) (w : Fin m) :
    Measurable (fun p : S × ℝ => P.stageCoal p.1 p.2 w) := by
  unfold EpochClockKernel.stageCoal censoredCoalInd
  have h1 : MeasurableSet {p : S × ℝ | P.active p.1 = true ∧ P.ep p.1 = w} :=
    (P.measurable_active.comp measurable_fst (measurableSet_singleton true)).inter
      (P.measurable_ep.comp measurable_fst (measurableSet_singleton w))
  have h2 : MeasurableSet {p : S × ℝ | P.censored p.1 = true} :=
    P.measurable_censored.comp measurable_fst (measurableSet_singleton true)
  have h3 : MeasurableSet {p : S × ℝ | p.2 < P.horizon p.1} :=
    measurableSet_lt measurable_snd (P.measurable_horizon.comp measurable_fst)
  exact Measurable.ite h1
    (Measurable.ite h2 (Measurable.ite h3 measurable_const measurable_const) measurable_const)
    measurable_const

private lemma stageScore_step_zero (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (x : S) (w : Fin m) :
    (P.active x = true →
      IntegrableOn
        (fun t => P.stageScore θ x t w * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
        (Set.Ioi 0)) ∧
    P.stepExpect θ x (fun t => P.stageScore θ x t w) = 0 := by
  have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
    mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
  unfold EpochClockKernel.stageScore EpochClockKernel.stepExpect
  by_cases hact : P.active x = true
  · by_cases hew : P.ep x = w
    · by_cases hcen : P.censored x = true
      · simp only [hact, hew, hcen, and_self, ↓reduceIte]
        exact ⟨fun _ => integrableOn_censoredExpScore_mul_expDensity (P.rateCoeff_pos x)
          (P.horizon_pos x), censored_exp_score_mean_zero (P.rateCoeff_pos x) (P.horizon_pos x)⟩
      · have hlam' : 0 < P.rateCoeff x * Real.exp (-θ w) := by rwa [← hew]
        simp only [hact, hew, hcen, and_self, ↓reduceIte, Bool.false_eq_true]
        refine ⟨fun _ => integrableOn_uncensored_score hlam', ?_⟩
        have hneg : (fun t : ℝ => -(1 - P.rateCoeff x * Real.exp (-θ w) * t) *
            expDensity (P.rateCoeff x * Real.exp (-θ w)) t) =
            fun t => -((1 - (P.rateCoeff x * Real.exp (-θ w)) * t) *
              ((P.rateCoeff x * Real.exp (-θ w)) *
                Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t))) := by
          funext t
          unfold expDensity
          ring
        rw [hneg, integral_neg, uncensored_exp_score_mean_zero hlam', neg_zero]
    · simp [hact, hew]
  · simp [hact]

private lemma stageScore_mul_step_eq_coal (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (x : S) (w w' : Fin m) :
    (P.active x = true →
      IntegrableOn
        (fun t => (P.stageScore θ x t w * P.stageScore θ x t w') *
          expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
        (Set.Ioi 0)) ∧
    P.stepExpect θ x (fun t => P.stageScore θ x t w * P.stageScore θ x t w') =
      if w = w' then P.stepExpect θ x (fun t => P.stageCoal x t w) else 0 := by
  have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
    mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
  unfold EpochClockKernel.stageScore EpochClockKernel.stageCoal EpochClockKernel.stepExpect
  by_cases hact : P.active x = true
  · by_cases hww' : w = w'
    · subst hww'
      by_cases hew : P.ep x = w
      · by_cases hcen : P.censored x = true
        · simp only [hact, hew, hcen, and_self, ↓reduceIte, ← sq]
          refine ⟨fun _ => integrableOn_censoredExpScore_sq_mul_expDensity (P.rateCoeff_pos x)
            (P.horizon_pos x), ?_⟩
          rw [censored_exp_score_sq_eq_prob_coal (P.rateCoeff_pos x) (P.horizon_pos x),
            censored_exp_prob_coal (P.rateCoeff_pos x) (P.horizon_pos x)]
        · have hlam' : 0 < P.rateCoeff x * Real.exp (-θ w) := by rwa [← hew]
          simp only [hact, hew, hcen, and_self, ↓reduceIte, Bool.false_eq_true, ← sq, one_mul]
          refine ⟨fun _ => integrableOn_uncensored_score_sq hlam', ?_⟩
          have heq : (fun t : ℝ => (-(1 - P.rateCoeff x * Real.exp (-θ w) * t)) ^ 2 *
              expDensity (P.rateCoeff x * Real.exp (-θ w)) t) =
              fun t => (1 - (P.rateCoeff x * Real.exp (-θ w)) * t) ^ 2 *
                ((P.rateCoeff x * Real.exp (-θ w)) *
                  Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t)) := by
            funext t
            unfold expDensity
            ring
          rw [heq, uncensored_exp_score_sq_eq_one hlam', integral_Ioi_zero_expDensity hlam']
      · simp [hact, hew]
    · simp only [hact, hww', true_and, ↓reduceIte]
      have hzero : ∀ t : ℝ,
          (if P.ep x = w then
            if P.censored x = true then
              censoredExpScore (P.rateCoeff x) (θ (P.ep x)) (P.horizon x) t
            else -(1 - P.rateCoeff x * Real.exp (-θ (P.ep x)) * t)
          else 0) *
          (if P.ep x = w' then
            if P.censored x = true then
              censoredExpScore (P.rateCoeff x) (θ (P.ep x)) (P.horizon x) t
            else -(1 - P.rateCoeff x * Real.exp (-θ (P.ep x)) * t)
          else 0) = 0 := by
        intro t
        by_cases hew : P.ep x = w
        · have hew' : ¬ P.ep x = w' := fun h => hww' (hew.symm.trans h)
          rw [ite_eq_right hew', mul_zero]
        · rw [ite_eq_right hew, zero_mul]
      simp only [hzero, zero_mul, integrableOn_zero, integral_zero, implies_true, and_self]
  · simp [hact]

private lemma totalCoal_measurable_bdd_integrable (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (w : Fin m) :
    ∀ K : ℕ,
      Measurable (fun x : S => P.seqExpect θ K x (fun ts => P.totalCoal K x ts w)) ∧
      (∀ x : S, 0 ≤ P.seqExpect θ K x (fun ts => P.totalCoal K x ts w) ∧
        P.seqExpect θ K x (fun ts => P.totalCoal K x ts w) ≤ (K : ℝ)) ∧
      (∀ x : S, SeqIntegrable P θ K x (fun ts => P.totalCoal K x ts w)) := by
  intro K
  induction K with
  | zero =>
    refine ⟨measurable_const, fun _ => ?_, fun _ => trivial⟩
    simp [EpochClockKernel.seqExpect, EpochClockKernel.totalCoal]
  | succ K ih =>
    rcases ih with ⟨hmeasK, hbddK, hintK⟩
    set fK : S → ℝ := fun x => P.seqExpect θ K x (fun ts => P.totalCoal K x ts w)
    have hstep_int : ∀ x : S, ∀ t : ℝ,
        SeqIntegrable P θ K (P.next x t)
          (fun ts => P.totalCoal (K + 1) x (Fin.cons t ts) w) ∧
        P.seqExpect θ K (P.next x t)
          (fun ts => P.totalCoal (K + 1) x (Fin.cons t ts) w) =
          P.stageCoal x t w + fK (P.next x t) := by
      intro x t
      have heq : (fun ts : Fin K → ℝ => P.totalCoal (K + 1) x (Fin.cons t ts) w) =
          fun ts => P.stageCoal x t w + P.totalCoal K (P.next x t) ts w := by
        funext ts
        simp [EpochClockKernel.totalCoal]
      rw [heq]
      have hconst := seqIntegrable_const P θ K (P.next x t) (P.stageCoal x t w)
      have hadd := seqIntegrable_add P θ K (P.next x t) hconst.1 (hintK (P.next x t))
      exact ⟨hadd.1, by rw [hadd.2, hconst.2]⟩
    have hprod_meas : Measurable (fun p : S × ℝ =>
        (P.stageCoal p.1 p.2 w + fK (P.next p.1 p.2)) *
          expDensity (P.rateCoeff p.1 * Real.exp (-θ (P.ep p.1))) p.2) := by
      have hm1 : Measurable (fun p : S × ℝ => P.stageCoal p.1 p.2 w) := measurable_stageCoal P w
      have hm2 : Measurable (fun p : S × ℝ => fK (P.next p.1 p.2)) :=
        hmeasK.comp P.measurable_next
      have hm_lam : Measurable (fun p : S × ℝ => P.rateCoeff p.1 * Real.exp (-θ (P.ep p.1))) := by
        have hθ : Measurable (fun e : Fin m => Real.exp (-θ e)) := measurable_of_finite _
        exact (P.measurable_rateCoeff.comp measurable_fst).mul
          (hθ.comp (P.measurable_ep.comp measurable_fst))
      have hm_exp : Measurable (fun p : S × ℝ =>
          expDensity (P.rateCoeff p.1 * Real.exp (-θ (P.ep p.1))) p.2) := by
        unfold expDensity
        exact hm_lam.mul (Real.measurable_exp.comp (hm_lam.neg.mul measurable_snd))
      exact (hm1.add hm2).mul hm_exp
    have hint_outer : ∀ x : S,
        IntegrableOn
          (fun t => (P.stageCoal x t w + fK (P.next x t)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := by
      intro x
      have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
        mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
      have hdom : IntegrableOn
          (fun t => ((K : ℝ) + 1) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) :=
        (integrableOn_expDensity hlam le_rfl).const_mul ((K : ℝ) + 1)
      have hmeas_x : Measurable (fun t : ℝ =>
          (P.stageCoal x t w + fK (P.next x t)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) :=
        hprod_meas.comp (measurable_const.prodMk measurable_id)
      refine hdom.mono' hmeas_x.aestronglyMeasurable ?_
      filter_upwards with t
      have hsc := stageCoal_bounds P x t w
      have hfk := hbddK (P.next x t)
      have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
        unfold expDensity
        exact mul_nonneg hlam.le (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hexp_nn)]
      exact mul_le_mul_of_nonneg_right (by linarith) hexp_nn
    have hseq_eq : ∀ x : S,
        P.seqExpect θ (K + 1) x (fun ts => P.totalCoal (K + 1) x ts w) =
          if P.active x = true then
            ∫ t in Set.Ioi (0 : ℝ), (P.stageCoal x t w + fK (P.next x t)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
          else P.stageCoal x 0 w + fK (P.next x 0) := by
      intro x
      dsimp only [EpochClockKernel.seqExpect, EpochClockKernel.stepExpect]
      simp only [fun t => (hstep_int x t).2]
    refine ⟨?_, ?_, ?_⟩
    · have hf_eq : (fun x : S => P.seqExpect θ (K + 1) x (fun ts => P.totalCoal (K + 1) x ts w)) =
          fun x => if P.active x = true then
            ∫ t in Set.Ioi (0 : ℝ), (P.stageCoal x t w + fK (P.next x t)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
          else P.stageCoal x 0 w + fK (P.next x 0) := funext hseq_eq
      rw [hf_eq]
      have hmeas_int : Measurable (fun x : S =>
          ∫ t in Set.Ioi (0 : ℝ), (P.stageCoal x t w + fK (P.next x t)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) :=
        hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
      have hmeas_else : Measurable (fun x : S => P.stageCoal x 0 w + fK (P.next x 0)) :=
        ((measurable_stageCoal P w).comp (measurable_id.prodMk measurable_const)).add
          (hmeasK.comp (P.measurable_next.comp (measurable_id.prodMk measurable_const)))
      exact Measurable.ite (P.measurable_active (measurableSet_singleton true))
        hmeas_int hmeas_else
    · intro x
      rw [hseq_eq x]
      split_ifs with hact
      · have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
          mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
        constructor
        · refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
          have hsc := stageCoal_bounds P x t w
          have hfk := hbddK (P.next x t)
          unfold expDensity
          exact mul_nonneg (by linarith) (mul_nonneg hlam.le (Real.exp_pos _).le)
        · have hdom : IntegrableOn
              (fun t => ((K : ℝ) + 1) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
              (Set.Ioi 0) :=
            (integrableOn_expDensity hlam le_rfl).const_mul ((K : ℝ) + 1)
          have hle := setIntegral_mono_on (hint_outer x) hdom measurableSet_Ioi fun t _ => by
            have hsc := stageCoal_bounds P x t w
            have hfk := hbddK (P.next x t)
            have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
              unfold expDensity
              exact mul_nonneg hlam.le (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right (by linarith) hexp_nn
          rw [integral_const_mul, integral_Ioi_zero_expDensity hlam, mul_one] at hle
          push_cast
          exact hle
      · have hsc := stageCoal_bounds P x 0 w
        have hfk := hbddK (P.next x 0)
        push_cast
        exact ⟨by linarith, by linarith⟩
    · intro x
      refine ⟨fun t => (hstep_int x t).1, fun _ => ?_⟩
      simp only [fun t => (hstep_int x t).2]
      exact hint_outer x

private lemma kingman_epoch_fisher_info_aux (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K : ℕ, ∀ x : S, ∀ w w' : Fin m,
      SeqIntegrable P θ K x (fun ts => P.totalScore θ K x ts w) ∧
      P.seqExpect θ K x (fun ts => P.totalScore θ K x ts w) = 0 ∧
      SeqIntegrable P θ K x (fun ts => P.totalScore θ K x ts w * P.totalScore θ K x ts w') ∧
      P.seqExpect θ K x (fun ts => P.totalScore θ K x ts w * P.totalScore θ K x ts w') =
        if w = w' then P.seqExpect θ K x (fun ts => P.totalCoal K x ts w) else 0 := by
  intro K
  induction K with
  | zero =>
    intro x w w'
    refine ⟨trivial, rfl, trivial, ?_⟩
    simp [EpochClockKernel.seqExpect, EpochClockKernel.totalScore, EpochClockKernel.totalCoal]
  | succ K ih =>
    intro x w w'
    have hmean_step : ∀ u : Fin m,
        SeqIntegrable P θ (K + 1) x (fun ts => P.totalScore θ (K + 1) x ts u) ∧
        P.seqExpect θ (K + 1) x (fun ts => P.totalScore θ (K + 1) x ts u) = 0 := by
      intro u
      have hinner : ∀ t : ℝ,
          SeqIntegrable P θ K (P.next x t)
            (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) u) ∧
          P.seqExpect θ K (P.next x t)
            (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) u) = P.stageScore θ x t u := by
        intro t
        have heq : (fun ts : Fin K → ℝ => P.totalScore θ (K + 1) x (Fin.cons t ts) u) =
            fun ts => P.stageScore θ x t u + P.totalScore θ K (P.next x t) ts u := by
          funext ts
          simp [EpochClockKernel.totalScore]
        rw [heq]
        have hc := seqIntegrable_const P θ K (P.next x t) (P.stageScore θ x t u)
        have hih := ih (P.next x t) u u
        have hadd := seqIntegrable_add P θ K (P.next x t) hc.1 hih.1
        exact ⟨hadd.1, by rw [hadd.2, hc.2, hih.2.1, add_zero]⟩
      have hst := stageScore_step_zero P θ x u
      refine ⟨⟨fun t => (hinner t).1, fun hact => ?_⟩, ?_⟩
      · simp only [fun t => (hinner t).2]
        exact hst.1 hact
      · dsimp only [EpochClockKernel.seqExpect]
        simp only [fun t => (hinner t).2]
        exact hst.2
    have hprod_inner : ∀ t : ℝ,
        SeqIntegrable P θ K (P.next x t)
          (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) w *
            P.totalScore θ (K + 1) x (Fin.cons t ts) w') ∧
        P.seqExpect θ K (P.next x t)
          (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) w *
            P.totalScore θ (K + 1) x (Fin.cons t ts) w') =
          P.stageScore θ x t w * P.stageScore θ x t w' +
            if w = w' then P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w)
            else 0 := by
      intro t
      have heq : (fun ts : Fin K → ℝ =>
            P.totalScore θ (K + 1) x (Fin.cons t ts) w *
              P.totalScore θ (K + 1) x (Fin.cons t ts) w') =
          fun ts =>
            ((P.stageScore θ x t w * P.stageScore θ x t w' +
              P.stageScore θ x t w * P.totalScore θ K (P.next x t) ts w') +
              P.stageScore θ x t w' * P.totalScore θ K (P.next x t) ts w) +
              P.totalScore θ K (P.next x t) ts w * P.totalScore θ K (P.next x t) ts w' := by
        funext ts
        simp only [EpochClockKernel.totalScore, Fin.cons_zero, Fin.tail_cons]
        ring
      rw [heq]
      have h1 := seqIntegrable_const P θ K (P.next x t)
        (P.stageScore θ x t w * P.stageScore θ x t w')
      have hih_w' := ih (P.next x t) w' w'
      have hih_w := ih (P.next x t) w w'
      have h2 := seqIntegrable_const_mul P θ K (P.next x t) (P.stageScore θ x t w) hih_w'.1
      have h3 := seqIntegrable_const_mul P θ K (P.next x t) (P.stageScore θ x t w') hih_w.1
      have h12 := seqIntegrable_add P θ K (P.next x t) h1.1 h2.1
      have h123 := seqIntegrable_add P θ K (P.next x t) h12.1 h3.1
      have h1234 := seqIntegrable_add P θ K (P.next x t) h123.1 hih_w.2.2.1
      refine ⟨h1234.1, ?_⟩
      rw [h1234.2, h123.2, h12.2, h1.2, h2.2, h3.2, hih_w'.2.1, hih_w.2.1, hih_w.2.2.2]
      ring
    have hcoal_prop := totalCoal_measurable_bdd_integrable P θ w K
    have hcoal_step_int : P.active x = true →
        IntegrableOn
          (fun t =>
            (if w = w' then
              P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w)
            else 0) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := by
      intro _
      split_ifs
      · have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
          mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
        have hdom : IntegrableOn
            (fun t => (K : ℝ) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
            (Set.Ioi 0) :=
          (integrableOn_expDensity hlam le_rfl).const_mul (K : ℝ)
        have hmeas_t : Measurable (fun t : ℝ =>
            P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) := by
          have hm1 : Measurable (fun t : ℝ =>
              P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w)) :=
            hcoal_prop.1.comp (P.measurable_next.comp (measurable_const.prodMk measurable_id))
          have hm2 : Measurable (expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x)))) := by
            unfold expDensity
            fun_prop
          exact hm1.mul hm2
        refine hdom.mono' hmeas_t.aestronglyMeasurable ?_
        filter_upwards with t
        have hb := hcoal_prop.2.1 (P.next x t)
        have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
          unfold expDensity
          exact mul_nonneg hlam.le (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hexp_nn)]
        exact mul_le_mul_of_nonneg_right hb.2 hexp_nn
      · simp
    have hstage_sq := stageScore_mul_step_eq_coal P θ x w w'
    have hstage_coal_int : P.active x = true →
        IntegrableOn
          (fun t => P.stageCoal x t w * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := by
      intro _
      have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
        mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
      have hmeas_t : Measurable (fun t : ℝ =>
          P.stageCoal x t w * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) := by
        have hm1 : Measurable (fun t : ℝ => P.stageCoal x t w) :=
          (measurable_stageCoal P w).comp (measurable_const.prodMk measurable_id)
        have hm2 : Measurable (expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x)))) := by
          unfold expDensity
          fun_prop
        exact hm1.mul hm2
      refine (integrableOn_expDensity hlam le_rfl).mono' hmeas_t.aestronglyMeasurable ?_
      filter_upwards with t
      have hsc := stageCoal_bounds P x t w
      have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
        unfold expDensity
        exact mul_nonneg hlam.le (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsc.1 hexp_nn)]
      calc P.stageCoal x t w * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
          ≤ 1 * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t :=
            mul_le_mul_of_nonneg_right hsc.2 hexp_nn
        _ = expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := one_mul _
    refine ⟨(hmean_step w).1, (hmean_step w).2, ?_, ?_⟩
    · refine ⟨fun t => (hprod_inner t).1, fun hact => ?_⟩
      simp only [fun t => (hprod_inner t).2, add_mul]
      exact (hstage_sq.1 hact).add (hcoal_step_int hact)
    · dsimp only [EpochClockKernel.seqExpect]
      simp only [fun t => (hprod_inner t).2]
      rw [stepExpect_add P θ x hstage_sq.1 hcoal_step_int, hstage_sq.2]
      by_cases hww' : w = w'
      · simp only [hww', ↓reduceIte]
        have hcoal_inner : ∀ t : ℝ,
            P.seqExpect θ K (P.next x t)
              (fun ts => P.totalCoal (K + 1) x (Fin.cons t ts) w') =
            P.stageCoal x t w' +
              P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w') := by
          intro t
          have heq : (fun ts : Fin K → ℝ => P.totalCoal (K + 1) x (Fin.cons t ts) w') =
              fun ts => P.stageCoal x t w' + P.totalCoal K (P.next x t) ts w' := by
            funext ts
            simp [EpochClockKernel.totalCoal]
          rw [heq]
          have hc := seqIntegrable_const P θ K (P.next x t) (P.stageCoal x t w')
          have hadd := seqIntegrable_add P θ K (P.next x t) hc.1
            ((totalCoal_measurable_bdd_integrable P θ w' K).2.2 (P.next x t))
          rw [hadd.2, hc.2]
        simp only [hcoal_inner]
        have hcoal_step_int' : P.active x = true →
            IntegrableOn
              (fun t =>
                P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w') *
                  expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
              (Set.Ioi 0) := by
          intro hact
          have h := hcoal_step_int hact
          simpa [hww'] using h
        have hstage_coal_int' : P.active x = true →
            IntegrableOn
              (fun t => P.stageCoal x t w' *
                expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
              (Set.Ioi 0) := by
          simpa [hww'] using hstage_coal_int
        rw [stepExpect_add P θ x hstage_coal_int' hcoal_step_int']
      · simp [hww', EpochClockKernel.stepExpect]

theorem kingman_epoch_fisher_info_diagonal (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (K : ℕ) (x : S) (w w' : Fin m) :
    P.seqExpect θ K x (fun ts => P.totalScore θ K x ts w) = 0 ∧
    P.seqExpect θ K x (fun ts => P.totalScore θ K x ts w * P.totalScore θ K x ts w') =
      if w = w' then P.seqExpect θ K x (fun ts => P.totalCoal K x ts w) else 0 :=
  ⟨(kingman_epoch_fisher_info_aux P θ K x w w').2.1,
    (kingman_epoch_fisher_info_aux P θ K x w w').2.2.2⟩

def EpochClockKernel.stageLik (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (x : S) (t : ℝ) : ℝ :=
  if P.active x = true then
    if P.censored x = true then
      if t < P.horizon x then expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
      else Real.exp (-(P.rateCoeff x * Real.exp (-θ (P.ep x))) * P.horizon x)
    else expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
  else 1

theorem EpochClockKernel.stageLik_pos (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (x : S) (t : ℝ) : 0 < P.stageLik θ x t := by
  unfold EpochClockKernel.stageLik expDensity
  split_ifs
  · exact mul_pos (mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)) (Real.exp_pos _)
  · exact Real.exp_pos _
  · exact mul_pos (mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)) (Real.exp_pos _)
  · norm_num

def EpochClockKernel.multiEpochLik (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ K : ℕ, S → (Fin K → ℝ) → ℝ
  | 0, _, _ => 1
  | K + 1, x, ts =>
      P.stageLik θ x (ts 0) * P.multiEpochLik θ K (P.next x (ts 0)) (Fin.tail ts)

theorem EpochClockKernel.multiEpochLik_pos (P : EpochClockKernel m S) (θ : Fin m → ℝ) :
    ∀ (K : ℕ) (x : S) (ts : Fin K → ℝ), 0 < P.multiEpochLik θ K x ts
  | 0, _, _ => zero_lt_one
  | K + 1, x, ts =>
      mul_pos (P.stageLik_pos θ x (ts 0)) (P.multiEpochLik_pos θ K (P.next x (ts 0)) (Fin.tail ts))

def EpochClockKernel.multiEpochLogLik (P : EpochClockKernel m S) (θ : Fin m → ℝ)
    (K : ℕ) (x : S) (ts : Fin K → ℝ) : ℝ :=
  Real.log (P.multiEpochLik θ K x ts)

private lemma hasDerivAt_log_expDensity {c : ℝ} (hc : 0 < c) (t θ₀ : ℝ) :
    HasDerivAt (fun u => Real.log (expDensity (c * Real.exp (-u)) t))
      (-(1 - c * Real.exp (-θ₀) * t)) θ₀ := by
  have heq : (fun u => Real.log (expDensity (c * Real.exp (-u)) t)) =
      fun u => Real.log c - u - c * Real.exp (-u) * t := by
    funext u
    unfold expDensity
    rw [Real.log_mul (mul_pos hc (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun u => Real.log c - u) (-1) θ₀ := by
    simpa using (hasDerivAt_id' θ₀).const_sub (Real.log c)
  have h2 : HasDerivAt (fun u => c * Real.exp (-u) * t) (-c * Real.exp (-θ₀) * t) θ₀ := by
    have hexp : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-θ₀)) θ₀ := by
      simpa using (hasDerivAt_id' θ₀).neg.exp
    convert (hexp.const_mul c).mul_const t using 1
    ring
  convert h1.sub h2 using 1
  ring

private lemma hasDerivAt_log_expSurvival (c h θ₀ : ℝ) :
    HasDerivAt (fun u => Real.log (Real.exp (-(c * Real.exp (-u)) * h)))
      (c * Real.exp (-θ₀) * h) θ₀ := by
  have heq : (fun u => Real.log (Real.exp (-(c * Real.exp (-u)) * h))) =
      fun u => -(c * Real.exp (-u) * h) := by
    funext u
    rw [Real.log_exp]
    ring
  rw [heq]
  have hexp : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-θ₀)) θ₀ := by
    simpa using (hasDerivAt_id' θ₀).neg.exp
  convert ((hexp.const_mul c).mul_const h).neg using 1
  ring

theorem EpochClockKernel.hasDerivAt_stageLogLik (P : EpochClockKernel m S)
    (θ : Fin m → ℝ) (x : S) (t : ℝ) (w : Fin m) :
    HasDerivAt (fun u => Real.log (P.stageLik (Function.update θ w u) x t))
      (P.stageScore θ x t w) (θ w) := by
  unfold EpochClockKernel.stageLik EpochClockKernel.stageScore
  by_cases hact : P.active x = true
  · by_cases hew : P.ep x = w
    · subst hew
      by_cases hcen : P.censored x = true
      · by_cases ht : t < P.horizon x
        · simp only [hact, hcen, ht, and_self, ↓reduceIte, Function.update_self]
          rw [censoredExpScore_eq_lt ht]
          convert hasDerivAt_log_expDensity (P.rateCoeff_pos x) t (θ (P.ep x)) using 1
          ring
        · simp only [hact, hcen, ht, and_self, ↓reduceIte, Function.update_self]
          rw [censoredExpScore_eq_ge (not_lt.mp ht)]
          exact hasDerivAt_log_expSurvival (P.rateCoeff x) (P.horizon x) (θ (P.ep x))
      · simp only [hact, hcen, and_self, ↓reduceIte, Function.update_self]
        exact hasDerivAt_log_expDensity (P.rateCoeff_pos x) t (θ (P.ep x))
    · simp only [hact, hew, true_and, ↓reduceIte, Function.update_of_ne hew]
      exact hasDerivAt_const (θ w) _
  · simp only [hact, Bool.false_eq_true, false_and, ↓reduceIte, Real.log_one]
    exact hasDerivAt_const (θ w) (0 : ℝ)

theorem EpochClockKernel.hasDerivAt_multiEpochLogLik (P : EpochClockKernel m S)
    (θ : Fin m → ℝ) :
    ∀ (K : ℕ) (x : S) (ts : Fin K → ℝ) (w : Fin m),
      HasDerivAt (fun u => P.multiEpochLogLik (Function.update θ w u) K x ts)
        (P.totalScore θ K x ts w) (θ w)
  | 0, x, ts, w => by
    simp only [EpochClockKernel.multiEpochLogLik, EpochClockKernel.multiEpochLik,
      EpochClockKernel.totalScore, Real.log_one]
    exact hasDerivAt_const (θ w) (0 : ℝ)
  | K + 1, x, ts, w => by
    have heq : (fun u => P.multiEpochLogLik (Function.update θ w u) (K + 1) x ts) =
        fun u => Real.log (P.stageLik (Function.update θ w u) x (ts 0)) +
          P.multiEpochLogLik (Function.update θ w u) K (P.next x (ts 0)) (Fin.tail ts) := by
      funext u
      rw [EpochClockKernel.multiEpochLogLik, EpochClockKernel.multiEpochLik,
        Real.log_mul (P.stageLik_pos _ _ _).ne' (P.multiEpochLik_pos _ _ _ _).ne',
        EpochClockKernel.multiEpochLogLik]
    rw [heq, EpochClockKernel.totalScore]
    exact (P.hasDerivAt_stageLogLik θ x (ts 0) w).add
      (P.hasDerivAt_multiEpochLogLik θ K (P.next x (ts 0)) (Fin.tail ts) w)

abbrev KingmanEpochState (m : ℕ) (b : Fin m → ℝ) : Type :=
  {s : ℕ × ℝ × Fin m // s.2.2.val + 1 < m → s.2.1 < b s.2.2}

def kingmanMultiEpochKernel (m : ℕ) (b : Fin m → ℝ) (hb : StrictMono b) :
    EpochClockKernel m (KingmanEpochState m b) where
  active := fun s => decide (2 ≤ s.1.1)
  ep := fun s => s.1.2.2
  rateCoeff := fun s => if 2 ≤ s.1.1 then ((s.1.1 : ℝ) * ((s.1.1 : ℝ) - 1) / 2) else 1
  rateCoeff_pos := fun s => by
    split_ifs with h
    · have hs : (2 : ℝ) ≤ (s.1.1 : ℝ) := by exact_mod_cast h
      nlinarith
    · norm_num
  censored := fun s => decide (s.1.2.2.val + 1 < m)
  horizon := fun s => if s.1.2.2.val + 1 < m then b s.1.2.2 - s.1.2.1 else 1
  horizon_pos := fun s => by
    split_ifs with h
    · linarith [s.2 h]
    · norm_num
  next := fun s t =>
    if 2 ≤ s.1.1 then
      if h : s.1.2.2.val + 1 < m then
        if ht : t < b s.1.2.2 - s.1.2.1 then
          ⟨(s.1.1 - 1, s.1.2.1 + t, s.1.2.2), fun _ => by linarith⟩
        else
          ⟨(s.1.1, b s.1.2.2, ⟨s.1.2.2.val + 1, h⟩), fun _ =>
            hb (show s.1.2.2 < ⟨s.1.2.2.val + 1, h⟩ from Nat.lt_succ_self s.1.2.2.val)⟩
      else ⟨(s.1.1 - 1, s.1.2.1 + t, s.1.2.2), fun h' => (h h').elim⟩
    else s
  measurable_active :=
    (measurable_of_countable (fun k : ℕ => decide (2 ≤ k))).comp
      (measurable_fst.comp measurable_subtype_coe)
  measurable_ep := measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  measurable_rateCoeff :=
    (measurable_of_countable
      (fun k : ℕ => if 2 ≤ k then ((k : ℝ) * ((k : ℝ) - 1) / 2) else 1)).comp
      (measurable_fst.comp measurable_subtype_coe)
  measurable_censored :=
    (measurable_of_finite (fun e : Fin m => decide (e.val + 1 < m))).comp
      (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  measurable_horizon := by
    have hτ : Measurable (fun s : KingmanEpochState m b => s.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
    have he : Measurable (fun s : KingmanEpochState m b => s.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
    have hbm : Measurable (fun s : KingmanEpochState m b => b s.1.2.2) :=
      (measurable_of_finite b).comp he
    have hset : MeasurableSet {s : KingmanEpochState m b | s.1.2.2.val + 1 < m} := by
      have hm : Measurable (fun s : KingmanEpochState m b => decide (s.1.2.2.val + 1 < m)) :=
        (measurable_of_finite (fun e : Fin m => decide (e.val + 1 < m))).comp he
      have heq : {s : KingmanEpochState m b | s.1.2.2.val + 1 < m} =
          (fun s : KingmanEpochState m b => decide (s.1.2.2.val + 1 < m)) ⁻¹' {true} := by
        ext s
        simp
      rw [heq]
      exact hm (measurableSet_singleton true)
    exact Measurable.ite hset (hbm.sub hτ) measurable_const
  measurable_next := by
    have hbase : Measurable (fun p : KingmanEpochState m b × ℝ => p.1.1) :=
      measurable_subtype_coe.comp measurable_fst
    have hk : Measurable (fun p : KingmanEpochState m b × ℝ => p.1.1.1) :=
      measurable_fst.comp hbase
    have hτ : Measurable (fun p : KingmanEpochState m b × ℝ => p.1.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp hbase)
    have he : Measurable (fun p : KingmanEpochState m b × ℝ => p.1.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp hbase)
    have hbm : Measurable (fun p : KingmanEpochState m b × ℝ => b p.1.1.2.2) :=
      (measurable_of_finite b).comp he
    have hcoal : Measurable (fun p : KingmanEpochState m b × ℝ =>
        (p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2)) :=
      ((measurable_of_countable (fun k : ℕ => k - 1)).comp hk).prodMk
        ((hτ.add measurable_snd).prodMk he)
    let stepEp : Fin m → Fin m := fun e =>
      if h : e.val + 1 < m then ⟨e.val + 1, h⟩ else e
    have hbdry : Measurable (fun p : KingmanEpochState m b × ℝ =>
        (p.1.1.1, b p.1.1.2.2, stepEp p.1.1.2.2)) :=
      hk.prodMk (hbm.prodMk ((measurable_of_finite stepEp).comp he))
    have hset1 : MeasurableSet {p : KingmanEpochState m b × ℝ | 2 ≤ p.1.1.1} := by
      have hm : Measurable (fun p : KingmanEpochState m b × ℝ => decide (2 ≤ p.1.1.1)) :=
        (measurable_of_countable (fun k : ℕ => decide (2 ≤ k))).comp hk
      have heq : {p : KingmanEpochState m b × ℝ | 2 ≤ p.1.1.1} =
          (fun p : KingmanEpochState m b × ℝ => decide (2 ≤ p.1.1.1)) ⁻¹' {true} := by
        ext p
        simp
      rw [heq]
      exact hm (measurableSet_singleton true)
    have hset2 : MeasurableSet {p : KingmanEpochState m b × ℝ | p.1.1.2.2.val + 1 < m} := by
      have hm : Measurable (fun p : KingmanEpochState m b × ℝ =>
          decide (p.1.1.2.2.val + 1 < m)) :=
        (measurable_of_finite (fun e : Fin m => decide (e.val + 1 < m))).comp he
      have heq : {p : KingmanEpochState m b × ℝ | p.1.1.2.2.val + 1 < m} =
          (fun p : KingmanEpochState m b × ℝ => decide (p.1.1.2.2.val + 1 < m)) ⁻¹' {true} := by
        ext p
        simp
      rw [heq]
      exact hm (measurableSet_singleton true)
    have hset3 : MeasurableSet {p : KingmanEpochState m b × ℝ | p.2 < b p.1.1.2.2 - p.1.1.2.1} :=
      measurableSet_lt measurable_snd (hbm.sub hτ)
    have hval_meas : Measurable (fun p : KingmanEpochState m b × ℝ =>
        if 2 ≤ p.1.1.1 then
          if p.1.1.2.2.val + 1 < m then
            if p.2 < b p.1.1.2.2 - p.1.1.2.1 then (p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2)
            else (p.1.1.1, b p.1.1.2.2, stepEp p.1.1.2.2)
          else (p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2)
        else p.1.1) :=
      Measurable.ite hset1 (Measurable.ite hset2 (Measurable.ite hset3 hcoal hbdry) hcoal) hbase
    have hval_eq : (fun p : KingmanEpochState m b × ℝ =>
        (if 2 ≤ p.1.1.1 then
          if h : p.1.1.2.2.val + 1 < m then
            if ht : p.2 < b p.1.1.2.2 - p.1.1.2.1 then
              (⟨(p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2), fun _ => by linarith⟩ :
                KingmanEpochState m b)
            else
              ⟨(p.1.1.1, b p.1.1.2.2, ⟨p.1.1.2.2.val + 1, h⟩), fun _ =>
                hb (show p.1.1.2.2 < ⟨p.1.1.2.2.val + 1, h⟩ from Nat.lt_succ_self p.1.1.2.2.val)⟩
          else ⟨(p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2), fun h' => (h h').elim⟩
        else p.1).1) =
        fun p : KingmanEpochState m b × ℝ =>
          if 2 ≤ p.1.1.1 then
            if p.1.1.2.2.val + 1 < m then
              if p.2 < b p.1.1.2.2 - p.1.1.2.1 then (p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2)
              else (p.1.1.1, b p.1.1.2.2, stepEp p.1.1.2.2)
            else (p.1.1.1 - 1, p.1.1.2.1 + p.2, p.1.1.2.2)
          else p.1.1 := by
      funext p
      by_cases h1 : 2 ≤ p.1.1.1
      · by_cases h2 : p.1.1.2.2.val + 1 < m
        · by_cases h3 : p.2 < b p.1.1.2.2 - p.1.1.2.1
          · simp [h1, h2, h3]
          · simp [h1, h2, h3, stepEp]
        · simp [h1, h2]
      · simp [h1]
    exact (hval_eq ▸ hval_meas).subtype_mk

theorem kingmanMultiEpochKernel_censored_iff (m : ℕ) (b : Fin m → ℝ) (hb : StrictMono b)
    (s : KingmanEpochState m b) :
    (kingmanMultiEpochKernel m b hb).censored s = true ↔ s.1.2.2.val + 1 < m := by
  simp [kingmanMultiEpochKernel]

theorem kingmanMultiEpochKernel_step_progress (m : ℕ) (b : Fin m → ℝ) (hb : StrictMono b)
    (s : KingmanEpochState m b) (t : ℝ) (hact : 2 ≤ s.1.1) :
    (((kingmanMultiEpochKernel m b hb).next s t).1.1 - 1) +
        (m - 1 - ((kingmanMultiEpochKernel m b hb).next s t).1.2.2.val) + 1 =
      (s.1.1 - 1) + (m - 1 - s.1.2.2.val) := by
  dsimp only [kingmanMultiEpochKernel]
  rw [ite_eq_left hact]
  by_cases h : s.1.2.2.val + 1 < m
  · rw [dite_eq_left h]
    by_cases ht : t < b s.1.2.2 - s.1.2.1
    · rw [dite_eq_left ht]
      dsimp only
      omega
    · rw [dite_eq_right ht]
      dsimp only
      omega
  · rw [dite_eq_right h]
    dsimp only
    omega

def multiEpochLogLik (m : ℕ) (b : Fin m → ℝ) (hb : StrictMono b) (θ : Fin m → ℝ)
    (K : ℕ) (x : KingmanEpochState m b) (ts : Fin K → ℝ) : ℝ :=
  (kingmanMultiEpochKernel m b hb).multiEpochLogLik θ K x ts

theorem hasDerivAt_multiEpochLogLik (m : ℕ) (b : Fin m → ℝ) (hb : StrictMono b) (θ : Fin m → ℝ)
    (K : ℕ) (x : KingmanEpochState m b) (ts : Fin K → ℝ) (w : Fin m) :
    HasDerivAt (fun u => multiEpochLogLik m b hb (Function.update θ w u) K x ts)
      ((kingmanMultiEpochKernel m b hb).totalScore θ K x ts w) (θ w) :=
  (kingmanMultiEpochKernel m b hb).hasDerivAt_multiEpochLogLik θ K x ts w

end EpochFisherInformation

section GammaScaleEpochHorizons

def gammaScaleDensity (c : ℕ) (N a : ℝ) : ℝ :=
  if c = 0 ∨ a ≤ 0 then 0
  else a ^ (c - 1) * Real.exp (-a / N) / (((c - 1).factorial : ℝ) * N ^ c)

private lemma gammaScaleDensity_eq_on_Ioi {c : ℕ} {N a : ℝ} (hc : 1 ≤ c) (ha : 0 < a) :
    gammaScaleDensity c N a =
      (((c - 1).factorial : ℝ) * N ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N) * a)) := by
  unfold gammaScaleDensity
  have hne : ¬ (c = 0 ∨ a ≤ 0) := by
    push Not
    exact ⟨by omega, ha⟩
  rw [ite_eq_right hne]
  have hexp : -a / N = -(1 / N) * a := by ring
  rw [hexp]
  ring

theorem gammaScaleDensity_nonneg (c : ℕ) {N : ℝ} (hN : 0 < N) (a : ℝ) :
    0 ≤ gammaScaleDensity c N a := by
  unfold gammaScaleDensity
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact div_nonneg (mul_nonneg (pow_nonneg h.2.le _) (Real.exp_pos _).le) (by positivity)

theorem integrableOn_gammaScaleDensity {c : ℕ} {N : ℝ} (hc : 1 ≤ c) (hN : 0 < N) :
    IntegrableOn (gammaScaleDensity c N) (Set.Ioi 0) := by
  have hi : IntegrableOn
      (fun a : ℝ => (((c - 1).factorial : ℝ) * N ^ c)⁻¹ *
        (a ^ (c - 1) * Real.exp (-(1 / N) * a))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg (c - 1) (one_div_pos.mpr hN) le_rfl).const_mul _
  refine hi.congr_fun (fun a ha => ?_) measurableSet_Ioi
  exact (gammaScaleDensity_eq_on_Ioi hc ha).symm

theorem integral_gammaScaleDensity_eq_one {c : ℕ} {N : ℝ} (hc : 1 ≤ c) (hN : 0 < N) :
    ∫ a in Set.Ioi (0 : ℝ), gammaScaleDensity c N a = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha => gammaScaleDensity_eq_on_Ioi hc ha),
    integral_const_mul, integral_Ioi_zero_pow_mul_exp_neg (c - 1) (one_div_pos.mpr hN)]
  have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc
  rw [hc1, one_div, inv_pow, div_inv_eq_mul]
  have hf : ((c - 1).factorial : ℝ) ≠ 0 := by positivity
  have hNc : N ^ c ≠ 0 := by positivity
  field_simp [hf, hNc]

theorem integral_gammaScaleDensity_mean {c : ℕ} {N : ℝ} (hc : 1 ≤ c) (hN : 0 < N) :
    ∫ a in Set.Ioi (0 : ℝ), a * gammaScaleDensity c N a = (c : ℝ) * N := by
  have hcongr : ∀ a ∈ Set.Ioi (0 : ℝ),
      a * gammaScaleDensity c N a =
        (((c - 1).factorial : ℝ) * N ^ c)⁻¹ * (a ^ c * Real.exp (-(1 / N) * a)) := by
    intro a ha
    rw [gammaScaleDensity_eq_on_Ioi hc ha]
    have hpow : a * a ^ (c - 1) = a ^ c := by
      conv_rhs => rw [← Nat.sub_add_cancel hc, pow_succ']
    linear_combination (((c - 1).factorial : ℝ) * N ^ c)⁻¹ * Real.exp (-(1 / N) * a) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_zero_pow_mul_exp_neg c (one_div_pos.mpr hN)]
  have hfac : (c.factorial : ℝ) = (c : ℝ) * ((c - 1).factorial : ℝ) := by
    have hnat : c.factorial = c * (c - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hc, Nat.factorial_succ, Nat.sub_add_cancel hc]
    exact_mod_cast hnat
  rw [hfac, one_div, inv_pow, div_inv_eq_mul, pow_succ]
  have hf : ((c - 1).factorial : ℝ) ≠ 0 := by positivity
  have hNc : N ^ c ≠ 0 := by positivity
  field_simp [hf, hNc]

theorem integrableOn_sq_sub_gammaScaleDensity {c : ℕ} {N : ℝ} (hc : 1 ≤ c) (hN : 0 < N) :
    IntegrableOn (fun a => (a - (c : ℝ) * N) ^ 2 * gammaScaleDensity c N a) (Set.Ioi 0) := by
  have hlam : 0 < 1 / N := one_div_pos.mpr hN
  have h0 := integrableOn_pow_mul_exp_neg (c - 1) hlam le_rfl
  have h1 := integrableOn_pow_mul_exp_neg c hlam le_rfl
  have h2 := integrableOn_pow_mul_exp_neg (c + 1) hlam le_rfl
  set K : ℝ := (((c - 1).factorial : ℝ) * N ^ c)⁻¹
  have hcomb : IntegrableOn
      (fun a : ℝ =>
        (K * (a ^ (c + 1) * Real.exp (-(1 / N) * a)) -
          2 * (c : ℝ) * N * K * (a ^ c * Real.exp (-(1 / N) * a))) +
          ((c : ℝ) * N) ^ 2 * K * (a ^ (c - 1) * Real.exp (-(1 / N) * a))) (Set.Ioi 0) :=
    ((h2.const_mul K).sub (h1.const_mul (2 * (c : ℝ) * N * K))).add
      (h0.const_mul (((c : ℝ) * N) ^ 2 * K))
  refine hcomb.congr_fun (fun a ha => ?_) measurableSet_Ioi
  dsimp only
  rw [gammaScaleDensity_eq_on_Ioi hc ha]
  have hp1 : a * a ^ (c - 1) = a ^ c := by
    conv_rhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hp2 : a ^ 2 * a ^ (c - 1) = a ^ (c + 1) := by
    rw [sq, mul_assoc, hp1, pow_succ']
  calc K * (a ^ (c + 1) * Real.exp (-(1 / N) * a)) -
        2 * (c : ℝ) * N * K * (a ^ c * Real.exp (-(1 / N) * a)) +
        ((c : ℝ) * N) ^ 2 * K * (a ^ (c - 1) * Real.exp (-(1 / N) * a))
      = K * ((a ^ (c + 1) - 2 * (c : ℝ) * N * a ^ c + ((c : ℝ) * N) ^ 2 * a ^ (c - 1)) *
          Real.exp (-(1 / N) * a)) := by ring
    _ = K * (((a - (c : ℝ) * N) ^ 2 * a ^ (c - 1)) * Real.exp (-(1 / N) * a)) := by
          rw [← hp2, ← hp1]
          ring
    _ = (a - (c : ℝ) * N) ^ 2 * (K * (a ^ (c - 1) * Real.exp (-(1 / N) * a))) := by ring

theorem integral_gammaScaleDensity_var {c : ℕ} {N : ℝ} (hc : 1 ≤ c) (hN : 0 < N) :
    ∫ a in Set.Ioi (0 : ℝ), (a - (c : ℝ) * N) ^ 2 * gammaScaleDensity c N a = (c : ℝ) * N ^ 2 := by
  have hlam : 0 < 1 / N := one_div_pos.mpr hN
  have h0 := integrableOn_pow_mul_exp_neg (c - 1) hlam le_rfl
  have h1 := integrableOn_pow_mul_exp_neg c hlam le_rfl
  have h2 := integrableOn_pow_mul_exp_neg (c + 1) hlam le_rfl
  set K : ℝ := (((c - 1).factorial : ℝ) * N ^ c)⁻¹
  have h21 : IntegrableOn
      (fun a : ℝ => K * (a ^ (c + 1) * Real.exp (-(1 / N) * a)) -
        2 * (c : ℝ) * N * K * (a ^ c * Real.exp (-(1 / N) * a))) (Set.Ioi 0) :=
    (h2.const_mul K).sub (h1.const_mul (2 * (c : ℝ) * N * K))
  have hcongr : ∀ a ∈ Set.Ioi (0 : ℝ),
      (a - (c : ℝ) * N) ^ 2 * gammaScaleDensity c N a =
        (K * (a ^ (c + 1) * Real.exp (-(1 / N) * a)) -
          2 * (c : ℝ) * N * K * (a ^ c * Real.exp (-(1 / N) * a))) +
          ((c : ℝ) * N) ^ 2 * K * (a ^ (c - 1) * Real.exp (-(1 / N) * a)) := by
    intro a ha
    rw [gammaScaleDensity_eq_on_Ioi hc ha]
    have hp1 : a * a ^ (c - 1) = a ^ c := by
      conv_rhs => rw [← Nat.sub_add_cancel hc, pow_succ']
    have hp2 : a ^ 2 * a ^ (c - 1) = a ^ (c + 1) := by
      rw [sq, mul_assoc, hp1, pow_succ']
    rw [← hp2, ← hp1]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add h21 (h0.const_mul (((c : ℝ) * N) ^ 2 * K)),
    integral_sub (h2.const_mul K) (h1.const_mul (2 * (c : ℝ) * N * K)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_zero_pow_mul_exp_neg (c + 1) hlam,
    integral_Ioi_zero_pow_mul_exp_neg c hlam,
    integral_Ioi_zero_pow_mul_exp_neg (c - 1) hlam]
  have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc
  have hfac1 : (c.factorial : ℝ) = (c : ℝ) * ((c - 1).factorial : ℝ) := by
    have hnat : c.factorial = c * (c - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hc, Nat.factorial_succ, Nat.sub_add_cancel hc]
    exact_mod_cast hnat
  have hfac2 : ((c + 1).factorial : ℝ) = ((c : ℝ) + 1) * (c : ℝ) * ((c - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rw [hfac1]
    ring
  rw [hc1, hfac2, hfac1]
  simp only [one_div, inv_pow, div_inv_eq_mul, K]
  have hf : ((c - 1).factorial : ℝ) ≠ 0 := by positivity
  have hNc : N ^ c ≠ 0 := by positivity
  rw [show c + 1 + 1 = c + 2 by omega, pow_add, pow_succ]
  field_simp [hf, hNc]
  ring

theorem gammaScaleDensity_bhattacharyya {c : ℕ} {N₀ N₁ : ℝ}
    (hc : 1 ≤ c) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) :
    ∫ a in Set.Ioi (0 : ℝ),
      Real.sqrt (gammaScaleDensity c N₀ a * gammaScaleDensity c N₁ a) =
      (2 * Real.sqrt (N₀ * N₁) / (N₀ + N₁)) ^ c := by
  set lam : ℝ := (N₀ + N₁) / (2 * N₀ * N₁)
  have hlam : 0 < lam := div_pos (by linarith) (by positivity)
  set K : ℝ := (((c - 1).factorial : ℝ) * (Real.sqrt (N₀ * N₁)) ^ c)⁻¹
  have hcongr : ∀ a ∈ Set.Ioi (0 : ℝ),
      Real.sqrt (gammaScaleDensity c N₀ a * gammaScaleDensity c N₁ a) =
        K * (a ^ (c - 1) * Real.exp (-lam * a)) := by
    intro a ha
    rw [gammaScaleDensity_eq_on_Ioi hc ha, gammaScaleDensity_eq_on_Ioi hc ha]
    have hprod : (((c - 1).factorial : ℝ) * N₀ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₀) * a)) *
        ((((c - 1).factorial : ℝ) * N₁ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₁) * a))) =
        (K * (a ^ (c - 1) * Real.exp (-lam * a))) ^ 2 := by
      have hexp : Real.exp (-(1 / N₀) * a) * Real.exp (-(1 / N₁) * a) =
          (Real.exp (-lam * a)) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        dsimp [lam]
        field_simp [hN₀.ne', hN₁.ne']
        ring
      have hsqN : ((Real.sqrt (N₀ * N₁)) ^ c) ^ 2 = N₀ ^ c * N₁ ^ c := by
        rw [← pow_mul, mul_comm c 2, pow_mul, Real.sq_sqrt (mul_pos hN₀ hN₁).le, mul_pow]
      have hf : ((c - 1).factorial : ℝ) ≠ 0 := by positivity
      have hN₀c : N₀ ^ c ≠ 0 := by positivity
      have hN₁c : N₁ ^ c ≠ 0 := by positivity
      have hsqpos : (Real.sqrt (N₀ * N₁)) ^ c ≠ 0 := by positivity
      calc (((c - 1).factorial : ℝ) * N₀ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₀) * a)) *
            ((((c - 1).factorial : ℝ) * N₁ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₁) * a)))
          = (((c - 1).factorial : ℝ) ^ 2 * (N₀ ^ c * N₁ ^ c))⁻¹ *
              ((a ^ (c - 1)) ^ 2 * (Real.exp (-(1 / N₀) * a) * Real.exp (-(1 / N₁) * a))) := by
            ring
        _ = (((c - 1).factorial : ℝ) ^ 2 * ((Real.sqrt (N₀ * N₁)) ^ c) ^ 2)⁻¹ *
              ((a ^ (c - 1)) ^ 2 * (Real.exp (-lam * a)) ^ 2) := by rw [hsqN, hexp]
        _ = (K * (a ^ (c - 1) * Real.exp (-lam * a))) ^ 2 := by
            dsimp [K]
            ring
    rw [hprod, Real.sqrt_sq]
    have hKnn : 0 ≤ K := by positivity
    exact mul_nonneg hKnn (mul_nonneg (pow_nonneg ha.out.le _) (Real.exp_pos _).le)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_zero_pow_mul_exp_neg (c - 1) hlam]
  have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc
  rw [hc1]
  have hf : ((c - 1).factorial : ℝ) ≠ 0 := by positivity
  have hsqpos : 0 < Real.sqrt (N₀ * N₁) := Real.sqrt_pos.mpr (mul_pos hN₀ hN₁)
  have hfrac : (Real.sqrt (N₀ * N₁) * lam)⁻¹ = 2 * Real.sqrt (N₀ * N₁) / (N₀ + N₁) := by
    have hmul : Real.sqrt (N₀ * N₁) * (2 * Real.sqrt (N₀ * N₁)) = 2 * (N₀ * N₁) := by
      nlinarith [Real.sq_sqrt (mul_pos hN₀ hN₁).le]
    dsimp [lam]
    have hsum : N₀ + N₁ ≠ 0 := by linarith
    field_simp [hN₀.ne', hN₁.ne', hsqpos.ne', hsum]
    nlinarith [Real.sq_sqrt (mul_pos hN₀ hN₁).le]
  dsimp [K]
  calc (((c - 1).factorial : ℝ) * (Real.sqrt (N₀ * N₁)) ^ c)⁻¹ *
        (((c - 1).factorial : ℝ) / lam ^ c)
      = ((Real.sqrt (N₀ * N₁) * lam)⁻¹) ^ c := by
        rw [inv_pow, mul_pow]
        field_simp [hf, hsqpos.ne', hlam.ne']
    _ = (2 * Real.sqrt (N₀ * N₁) / (N₀ + N₁)) ^ c := by rw [hfrac]

private lemma integrableOn_sqrt_gammaScaleDensity_mul {c : ℕ} {N₀ N₁ : ℝ}
    (hc : 1 ≤ c) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) :
    IntegrableOn
      (fun a => Real.sqrt (gammaScaleDensity c N₀ a * gammaScaleDensity c N₁ a)) (Set.Ioi 0) := by
  set lam : ℝ := (N₀ + N₁) / (2 * N₀ * N₁)
  have hlam : 0 < lam := div_pos (by linarith) (by positivity)
  set K : ℝ := (((c - 1).factorial : ℝ) * (Real.sqrt (N₀ * N₁)) ^ c)⁻¹
  have hi : IntegrableOn (fun a : ℝ => K * (a ^ (c - 1) * Real.exp (-lam * a))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg (c - 1) hlam le_rfl).const_mul K
  refine hi.congr_fun (fun a ha => ?_) measurableSet_Ioi
  dsimp only
  rw [gammaScaleDensity_eq_on_Ioi hc ha, gammaScaleDensity_eq_on_Ioi hc ha]
  have hprod : (((c - 1).factorial : ℝ) * N₀ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₀) * a)) *
      ((((c - 1).factorial : ℝ) * N₁ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₁) * a))) =
      (K * (a ^ (c - 1) * Real.exp (-lam * a))) ^ 2 := by
    have hexp : Real.exp (-(1 / N₀) * a) * Real.exp (-(1 / N₁) * a) =
        (Real.exp (-lam * a)) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      dsimp [lam]
      field_simp [hN₀.ne', hN₁.ne']
      ring
    have hsqN : ((Real.sqrt (N₀ * N₁)) ^ c) ^ 2 = N₀ ^ c * N₁ ^ c := by
      rw [← pow_mul, mul_comm c 2, pow_mul, Real.sq_sqrt (mul_pos hN₀ hN₁).le, mul_pow]
    calc (((c - 1).factorial : ℝ) * N₀ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₀) * a)) *
          ((((c - 1).factorial : ℝ) * N₁ ^ c)⁻¹ * (a ^ (c - 1) * Real.exp (-(1 / N₁) * a)))
        = (((c - 1).factorial : ℝ) ^ 2 * (N₀ ^ c * N₁ ^ c))⁻¹ *
            ((a ^ (c - 1)) ^ 2 * (Real.exp (-(1 / N₀) * a) * Real.exp (-(1 / N₁) * a))) := by ring
      _ = (((c - 1).factorial : ℝ) ^ 2 * ((Real.sqrt (N₀ * N₁)) ^ c) ^ 2)⁻¹ *
            ((a ^ (c - 1)) ^ 2 * (Real.exp (-lam * a)) ^ 2) := by rw [hsqN, hexp]
      _ = (K * (a ^ (c - 1) * Real.exp (-lam * a))) ^ 2 := by
          dsimp [K]
          ring
  rw [hprod, Real.sqrt_sq]
  have hKnn : 0 ≤ K := by positivity
  exact mul_nonneg hKnn (mul_nonneg (pow_nonneg ha.out.le _) (Real.exp_pos _).le)

def epochMixtureBC {M : ℕ} (π : Law (Fin (M + 1))) (N₀ N₁ : ℝ) : ℝ :=
  π.mass 0 + ∑ c : Fin (M + 1),
    if c.val = 0 then 0
    else π.mass c * ∫ a in Set.Ioi (0 : ℝ),
      Real.sqrt (gammaScaleDensity c.val N₀ a * gammaScaleDensity c.val N₁ a)

def epochMixtureTV {M : ℕ} (π : Law (Fin (M + 1))) (N₀ N₁ : ℝ) : ℝ :=
  (1 / 2) * ∑ c : Fin (M + 1),
    if c.val = 0 then 0
    else π.mass c * ∫ a in Set.Ioi (0 : ℝ),
      |gammaScaleDensity c.val N₀ a - gammaScaleDensity c.val N₁ a|

def epochFailureProb {M : ℕ} (π : Law (Fin (M + 1))) (N ε : ℝ)
    (N_hat : Fin (M + 1) → ℝ → ℝ) : ℝ :=
  (if ε * N ≤ |N_hat 0 0 - N| then π.mass 0 else 0) +
    ∑ c : Fin (M + 1), if c.val = 0 then 0 else
      π.mass c * ∫ a in Set.Ioi (0 : ℝ),
        (if ε * N ≤ |N_hat c a - N| then (1 : ℝ) else 0) * gammaScaleDensity c.val N a

def epochMLE {M : ℕ} (c : Fin (M + 1)) (a : ℝ) : ℝ :=
  if c.val = 0 then 0 else a / (c.val : ℝ)

theorem oldest_epoch_bhattacharyya_ge {M : ℕ} (π : Law (Fin (M + 1))) {N₀ ε : ℝ}
    (hN₀ : 0 < N₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let m := ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)
    let N₁ := N₀ / (1 - ε) ^ 2
    Real.exp (-m * ε ^ 2 / (1 - ε)) ≤ (epochMixtureBC π N₀ N₁) ^ 2 := by
  intro m N₁
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hN₁ : 0 < N₁ := div_pos hN₀ (sq_pos_of_pos h1ε)
  set r : ℝ := 2 * Real.sqrt (N₀ * N₁) / (N₀ + N₁)
  have hr_pos : 0 < r := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hN₀ hN₁)))
    (by linarith)
  have hbc_sum : epochMixtureBC π N₀ N₁ = ∑ c : Fin (M + 1), π.mass c * r ^ c.val := by
    unfold epochMixtureBC
    have hsplit : ∑ c : Fin (M + 1), π.mass c * r ^ c.val =
        π.mass 0 * r ^ (0 : Fin (M + 1)).val +
          ∑ c : Fin (M + 1), if c.val = 0 then 0 else π.mass c * r ^ c.val := by
      have h0 : π.mass 0 * r ^ (0 : Fin (M + 1)).val =
          ∑ c : Fin (M + 1), if c.val = 0 then π.mass c * r ^ c.val else 0 := by
        rw [Finset.sum_eq_single (0 : Fin (M + 1))]
        · simp
        · intro c _ hc
          have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [hcv]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h0, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c.val = 0 <;> simp [hc]
    rw [hsplit]
    simp only [Fin.val_zero, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c.val = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rw [gammaScaleDensity_bhattacharyya (Nat.one_le_iff_ne_zero.mpr hc) hN₀ hN₁]
  have hjensen : Real.exp (m * Real.log r) ≤ epochMixtureBC π N₀ N₁ := by
    rw [hbc_sum]
    have harg : m * Real.log r = ∑ c : Fin (M + 1), π.mass c • ((c.val : ℝ) * Real.log r) := by
      dsimp [m]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      simp [mul_assoc]
    rw [harg]
    have hJ := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun c : Fin (M + 1) => π.mass c)
      (p := fun c : Fin (M + 1) => (c.val : ℝ) * Real.log r)
      (fun c _ => π.nonneg c) π.total (fun _ _ => Set.mem_univ _)
    refine hJ.trans_eq ?_
    apply Finset.sum_congr rfl
    intro c _
    rw [smul_eq_mul, mul_comm (c.val : ℝ), Real.exp_mul, Real.exp_log hr_pos, Real.rpow_natCast]
  have hr_eq : r = 2 * Real.sqrt ((1 - ε) ^ 2) / (1 + (1 - ε) ^ 2) := by
    dsimp [r, N₁]
    rw [Real.sqrt_sq h1ε.le]
    have hsqrt : Real.sqrt (N₀ * (N₀ / (1 - ε) ^ 2)) = N₀ / (1 - ε) := by
      have harg : N₀ * (N₀ / (1 - ε) ^ 2) = (N₀ / (1 - ε)) ^ 2 := by
        field_simp [h1ε.ne']
      rw [harg, Real.sqrt_sq (div_pos hN₀ h1ε).le]
    rw [hsqrt]
    have hden : 1 + (1 - ε) ^ 2 ≠ 0 := by positivity
    field_simp [hN₀.ne', h1ε.ne', hden]
    ring
  have hr_sq : Real.exp (-ε ^ 2 / (1 - ε)) ≤ r ^ 2 := by
    rw [hr_eq]
    exact gamma_bc_sq_lower hε
  have hlog : -ε ^ 2 / (1 - ε) ≤ 2 * Real.log r := by
    have h1 := Real.log_le_log (Real.exp_pos _) hr_sq
    rw [Real.log_exp, Real.log_pow] at h1
    simpa using h1
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun c _ => mul_nonneg (π.nonneg c) (Nat.cast_nonneg _)
  have hmul : -m * ε ^ 2 / (1 - ε) ≤ 2 * (m * Real.log r) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hm_nn
    linarith [show m * (-ε ^ 2 / (1 - ε)) = -m * ε ^ 2 / (1 - ε) by ring]
  have hexp_sq : Real.exp (-m * ε ^ 2 / (1 - ε)) ≤ (Real.exp (m * Real.log r)) ^ 2 := by
    have h1 := Real.exp_le_exp.mpr hmul
    rw [show 2 * (m * Real.log r) = m * Real.log r + m * Real.log r by ring,
      Real.exp_add, ← sq] at h1
    exact h1
  exact hexp_sq.trans (sq_le_sq₀ (Real.exp_pos _).le ((Real.exp_pos _).le.trans hjensen) |>.mpr
    hjensen)

private lemma integral_cauchy_schwarz_Ioi {u v : ℝ → ℝ}
    (hu2 : IntegrableOn (fun a => u a ^ 2) (Set.Ioi 0))
    (hv2 : IntegrableOn (fun a => v a ^ 2) (Set.Ioi 0))
    (huv : IntegrableOn (fun a => u a * v a) (Set.Ioi 0)) :
    (∫ a in Set.Ioi (0 : ℝ), u a * v a) ^ 2 ≤
      (∫ a in Set.Ioi (0 : ℝ), u a ^ 2) * (∫ a in Set.Ioi (0 : ℝ), v a ^ 2) := by
  set A := ∫ a in Set.Ioi (0 : ℝ), u a ^ 2
  set B := ∫ a in Set.Ioi (0 : ℝ), u a * v a
  set C := ∫ a in Set.Ioi (0 : ℝ), v a ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ a in Set.Ioi (0 : ℝ), (t * u a - v a) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun a _ => sq_nonneg _
    have hsub_int : IntegrableOn (fun a => t ^ 2 * u a ^ 2 - (2 * t) * (u a * v a)) (Set.Ioi 0) :=
      (hu2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))
    have hexp : (fun a => (t * u a - v a) ^ 2) =
        fun a => (t ^ 2 * u a ^ 2 - (2 * t) * (u a * v a)) + v a ^ 2 := by
      funext a
      ring
    rw [hexp, integral_add hsub_int hv2,
      integral_sub (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun a _ => sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · by_cases hB0 : B = 0
    · rw [hB0, ← hA0]
      simp
    · have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hB0]
      linarith
  · have hq := hquad (B / A)
    have hmul := mul_le_mul_of_nonneg_left hq hA_pos.le
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']
      ring
    linarith

private lemma gamma_tv_sq_le_one_sub_bc_sq {c : ℕ} {N₀ N₁ : ℝ}
    (hc : 1 ≤ c) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) :
    ((1 / 2) * ∫ a in Set.Ioi (0 : ℝ), |gammaScaleDensity c N₀ a - gammaScaleDensity c N₁ a|) ^ 2 ≤
      1 - (∫ a in Set.Ioi (0 : ℝ),
        Real.sqrt (gammaScaleDensity c N₀ a * gammaScaleDensity c N₁ a)) ^ 2 := by
  set f₀ := gammaScaleDensity c N₀
  set f₁ := gammaScaleDensity c N₁
  set bc := ∫ a in Set.Ioi (0 : ℝ), Real.sqrt (f₀ a * f₁ a)
  have hf₀ := integrableOn_gammaScaleDensity hc hN₀
  have hf₁ := integrableOn_gammaScaleDensity hc hN₁
  have hsq := integrableOn_sqrt_gammaScaleDensity_mul hc hN₀ hN₁
  let u : ℝ → ℝ := fun a => |Real.sqrt (f₀ a) - Real.sqrt (f₁ a)|
  let v : ℝ → ℝ := fun a => Real.sqrt (f₀ a) + Real.sqrt (f₁ a)
  have hu2_eq : ∀ a ∈ Set.Ioi (0 : ℝ), u a ^ 2 = f₀ a + f₁ a - 2 * Real.sqrt (f₀ a * f₁ a) := by
    intro a _
    dsimp [u]
    rw [sq_abs, Real.sqrt_mul (gammaScaleDensity_nonneg c hN₀ a)]
    nlinarith [Real.sq_sqrt (gammaScaleDensity_nonneg c hN₀ a),
      Real.sq_sqrt (gammaScaleDensity_nonneg c hN₁ a)]
  have hv2_eq : ∀ a ∈ Set.Ioi (0 : ℝ), v a ^ 2 = f₀ a + f₁ a + 2 * Real.sqrt (f₀ a * f₁ a) := by
    intro a _
    dsimp [v]
    rw [Real.sqrt_mul (gammaScaleDensity_nonneg c hN₀ a)]
    nlinarith [Real.sq_sqrt (gammaScaleDensity_nonneg c hN₀ a),
      Real.sq_sqrt (gammaScaleDensity_nonneg c hN₁ a)]
  have huv_eq : ∀ a ∈ Set.Ioi (0 : ℝ), u a * v a = |f₀ a - f₁ a| := by
    intro a _
    dsimp [u, v]
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (gammaScaleDensity_nonneg c hN₀ a),
      Real.sq_sqrt (gammaScaleDensity_nonneg c hN₁ a)]
  have hf01 : IntegrableOn (fun a => f₀ a + f₁ a) (Set.Ioi 0) := hf₀.add hf₁
  have hu2_int : IntegrableOn (fun a => u a ^ 2) (Set.Ioi 0) :=
    (hf01.sub (hsq.const_mul 2)).congr_fun (fun a ha => (hu2_eq a ha).symm) measurableSet_Ioi
  have hv2_int : IntegrableOn (fun a => v a ^ 2) (Set.Ioi 0) :=
    (hf01.add (hsq.const_mul 2)).congr_fun (fun a ha => (hv2_eq a ha).symm) measurableSet_Ioi
  have hnorm_int : IntegrableOn (fun a => |f₀ a - f₁ a|) (Set.Ioi 0) := (hf₀.sub hf₁).norm
  have huv_int : IntegrableOn (fun a => u a * v a) (Set.Ioi 0) :=
    hnorm_int.congr_fun (fun a ha => (huv_eq a ha).symm) measurableSet_Ioi
  have hcs := integral_cauchy_schwarz_Ioi hu2_int hv2_int huv_int
  have hIu2 : ∫ a in Set.Ioi (0 : ℝ), u a ^ 2 = 2 - 2 * bc := by
    rw [setIntegral_congr_fun measurableSet_Ioi hu2_eq,
      integral_sub hf01 (hsq.const_mul 2), integral_add hf₀ hf₁, integral_const_mul,
      integral_gammaScaleDensity_eq_one hc hN₀, integral_gammaScaleDensity_eq_one hc hN₁]
    dsimp [bc]
    ring
  have hIv2 : ∫ a in Set.Ioi (0 : ℝ), v a ^ 2 = 2 + 2 * bc := by
    rw [setIntegral_congr_fun measurableSet_Ioi hv2_eq,
      integral_add hf01 (hsq.const_mul 2), integral_add hf₀ hf₁, integral_const_mul,
      integral_gammaScaleDensity_eq_one hc hN₀, integral_gammaScaleDensity_eq_one hc hN₁]
    dsimp [bc]
    ring
  have hIuv : ∫ a in Set.Ioi (0 : ℝ), u a * v a = ∫ a in Set.Ioi (0 : ℝ), |f₀ a - f₁ a| :=
    setIntegral_congr_fun measurableSet_Ioi huv_eq
  rw [hIu2, hIv2, hIuv] at hcs
  nlinarith

theorem epochMixtureTV_sq_le_one_sub_BC_sq {M : ℕ} (π : Law (Fin (M + 1))) {N₀ N₁ : ℝ}
    (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) :
    (epochMixtureTV π N₀ N₁) ^ 2 ≤ 1 - (epochMixtureBC π N₀ N₁) ^ 2 := by
  let tv : Fin (M + 1) → ℝ := fun c =>
    if c.val = 0 then 0
    else (1 / 2) * ∫ a in Set.Ioi (0 : ℝ),
      |gammaScaleDensity c.val N₀ a - gammaScaleDensity c.val N₁ a|
  let bc : Fin (M + 1) → ℝ := fun c =>
    if c.val = 0 then 1
    else ∫ a in Set.Ioi (0 : ℝ),
      Real.sqrt (gammaScaleDensity c.val N₀ a * gammaScaleDensity c.val N₁ a)
  have hbc_bounds : ∀ c : Fin (M + 1), 0 ≤ bc c ∧ bc c ≤ 1 := by
    intro c
    dsimp [bc]
    split_ifs with hc
    · exact ⟨by norm_num, le_rfl⟩
    · rw [gammaScaleDensity_bhattacharyya (Nat.one_le_iff_ne_zero.mpr hc) hN₀ hN₁]
      have hr0 : 0 ≤ 2 * Real.sqrt (N₀ * N₁) / (N₀ + N₁) := by positivity
      have hr1 : 2 * Real.sqrt (N₀ * N₁) / (N₀ + N₁) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have hsq : (Real.sqrt N₀ - Real.sqrt N₁) ^ 2 ≥ 0 := sq_nonneg _
        rw [Real.sqrt_mul hN₀.le]
        nlinarith [Real.sq_sqrt hN₀.le, Real.sq_sqrt hN₁.le]
      exact ⟨pow_nonneg hr0 _, pow_le_one₀ hr0 hr1⟩
  have htv_le : ∀ c : Fin (M + 1), tv c ≤ Real.sqrt (1 - bc c) * Real.sqrt (1 + bc c) := by
    intro c
    have htv_nn : 0 ≤ tv c := by
      dsimp [tv]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by norm_num)
          (setIntegral_nonneg measurableSet_Ioi fun a _ => abs_nonneg _)
    have hsq : tv c ^ 2 ≤ (1 - bc c) * (1 + bc c) := by
      dsimp [tv, bc]
      split_ifs with hc
      · norm_num
      · have h := gamma_tv_sq_le_one_sub_bc_sq (Nat.one_le_iff_ne_zero.mpr hc) hN₀ hN₁
        linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq htv_nn, Real.sqrt_mul (sub_nonneg.mpr (hbc_bounds c).2)] at h1
    exact h1
  have htv_sum : epochMixtureTV π N₀ N₁ = ∑ c : Fin (M + 1), π.mass c * tv c := by
    unfold epochMixtureTV
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    dsimp [tv]
    split_ifs <;> ring
  have hbc_sum : epochMixtureBC π N₀ N₁ = ∑ c : Fin (M + 1), π.mass c * bc c := by
    unfold epochMixtureBC
    have h0 : π.mass 0 = ∑ c : Fin (M + 1), if c.val = 0 then π.mass c else 0 := by
      rw [Finset.sum_eq_single (0 : Fin (M + 1))]
      · simp
      · intro c _ hc
        have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
        simp [hcv]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h0, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    dsimp [bc]
    split_ifs <;> ring
  have htv_nn : 0 ≤ epochMixtureTV π N₀ N₁ := by
    rw [htv_sum]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (π.nonneg c) ?_
    dsimp [tv]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num)
        (setIntegral_nonneg measurableSet_Ioi fun a _ => abs_nonneg _)
  have hstep : epochMixtureTV π N₀ N₁ ≤
      ∑ c : Fin (M + 1),
        (Real.sqrt (π.mass c) * Real.sqrt (1 - bc c)) *
          (Real.sqrt (π.mass c) * Real.sqrt (1 + bc c)) := by
    rw [htv_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (htv_le c) (π.nonneg c)
    calc π.mass c * tv c
        ≤ π.mass c * (Real.sqrt (1 - bc c) * Real.sqrt (1 + bc c)) := h1
      _ = (Real.sqrt (π.mass c) * Real.sqrt (1 - bc c)) *
            (Real.sqrt (π.mass c) * Real.sqrt (1 + bc c)) := by
          have hsq : Real.sqrt (π.mass c) * Real.sqrt (π.mass c) = π.mass c :=
            Real.mul_self_sqrt (π.nonneg c)
          calc π.mass c * (Real.sqrt (1 - bc c) * Real.sqrt (1 + bc c))
              = (Real.sqrt (π.mass c) * Real.sqrt (π.mass c)) *
                  (Real.sqrt (1 - bc c) * Real.sqrt (1 + bc c)) := by rw [hsq]
            _ = (Real.sqrt (π.mass c) * Real.sqrt (1 - bc c)) *
                  (Real.sqrt (π.mass c) * Real.sqrt (1 + bc c)) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (M + 1)))
    (fun c => Real.sqrt (π.mass c) * Real.sqrt (1 - bc c))
    (fun c => Real.sqrt (π.mass c) * Real.sqrt (1 + bc c))
  have hS1 : ∑ c : Fin (M + 1), (Real.sqrt (π.mass c) * Real.sqrt (1 - bc c)) ^ 2 =
      1 - epochMixtureBC π N₀ N₁ := by
    calc ∑ c : Fin (M + 1), (Real.sqrt (π.mass c) * Real.sqrt (1 - bc c)) ^ 2
        = ∑ c : Fin (M + 1), (π.mass c - π.mass c * bc c) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [mul_pow, Real.sq_sqrt (π.nonneg c), Real.sq_sqrt (sub_nonneg.mpr (hbc_bounds c).2)]
          ring
      _ = (∑ c : Fin (M + 1), π.mass c) - ∑ c : Fin (M + 1), π.mass c * bc c :=
          Finset.sum_sub_distrib _ _
      _ = 1 - epochMixtureBC π N₀ N₁ := by rw [π.total, hbc_sum]
  have hS2 : ∑ c : Fin (M + 1), (Real.sqrt (π.mass c) * Real.sqrt (1 + bc c)) ^ 2 =
      1 + epochMixtureBC π N₀ N₁ := by
    calc ∑ c : Fin (M + 1), (Real.sqrt (π.mass c) * Real.sqrt (1 + bc c)) ^ 2
        = ∑ c : Fin (M + 1), (π.mass c + π.mass c * bc c) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [mul_pow, Real.sq_sqrt (π.nonneg c), Real.sq_sqrt (by linarith [(hbc_bounds c).1])]
          ring
      _ = (∑ c : Fin (M + 1), π.mass c) + ∑ c : Fin (M + 1), π.mass c * bc c :=
          Finset.sum_add_distrib
      _ = 1 + epochMixtureBC π N₀ N₁ := by rw [π.total, hbc_sum]
  rw [hS1, hS2] at hcs
  have hsq_step : (epochMixtureTV π N₀ N₁) ^ 2 ≤
      (∑ c : Fin (M + 1),
        (Real.sqrt (π.mass c) * Real.sqrt (1 - bc c)) *
          (Real.sqrt (π.mass c) * Real.sqrt (1 + bc c))) ^ 2 :=
    sq_le_sq₀ htv_nn (htv_nn.trans hstep) |>.mpr hstep
  linarith [hsq_step.trans hcs]

theorem unconditional_epoch_size_impossibility {M : ℕ} (π : Law (Fin (M + 1))) {N₀ ε : ℝ}
    (hN₀ : 0 < N₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : (∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)) * ε ^ 2 <
      (1 - ε) * Real.log (9 / 8))
    (N_hat : Fin (M + 1) → ℝ → ℝ) (hmeas : ∀ c, Measurable (N_hat c)) :
    let N₁ := N₀ / (1 - ε) ^ 2
    (1 / 3 : ℝ) <
      max (epochFailureProb π N₀ ε N_hat) (epochFailureProb π N₁ ε N_hat) := by
  intro N₁
  set m := ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hN₁ : 0 < N₁ := div_pos hN₀ (sq_pos_of_pos h1ε)
  have hdiv_lt : m * ε ^ 2 / (1 - ε) < Real.log (9 / 8) :=
    (div_lt_iff₀ h1ε).mpr (by linarith)
  have hexp_gt : (8 / 9 : ℝ) < Real.exp (-m * ε ^ 2 / (1 - ε)) := by
    have hneg : Real.log (8 / 9 : ℝ) < -m * ε ^ 2 / (1 - ε) := by
      have hlog : Real.log (8 / 9 : ℝ) = -Real.log (9 / 8 : ℝ) := by
        rw [← Real.log_inv]
        norm_num
      have hneg_eq : -m * ε ^ 2 / (1 - ε) = -(m * ε ^ 2 / (1 - ε)) := by ring
      linarith
    have h1 := Real.exp_lt_exp.mpr hneg
    rwa [Real.exp_log (by norm_num)] at h1
  have hbc_ge := oldest_epoch_bhattacharyya_ge π hN₀ hε
  have htv_sq : (epochMixtureTV π N₀ N₁) ^ 2 < 1 / 9 := by
    have h := epochMixtureTV_sq_le_one_sub_BC_sq π hN₀ hN₁
    linarith [hexp_gt.trans_le hbc_ge]
  have htv_nn : 0 ≤ epochMixtureTV π N₀ N₁ := by
    unfold epochMixtureTV
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (π.nonneg c)
        (setIntegral_nonneg measurableSet_Ioi fun a _ => abs_nonneg _)
  have htv_lt : epochMixtureTV π N₀ N₁ < 1 / 3 := by nlinarith
  have hdisj : ∀ c a, |N_hat c a - N₀| < ε * N₀ → ε * N₁ ≤ |N_hat c a - N₁| := by
    intro c a hx
    have hx_hi : N_hat c a < (1 + ε) * N₀ := by
      have := (abs_lt.mp hx).2
      linarith
    have hsep : (1 + ε) * N₀ < (1 - ε) * N₁ := by
      have h1 : (1 - ε) * N₁ = N₀ / (1 - ε) := by
        dsimp [N₁]
        field_simp [h1ε.ne']
      rw [h1, lt_div_iff₀ h1ε]
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
      nlinarith
    have hlt : N_hat c a < (1 - ε) * N₁ := hx_hi.trans hsep
    have hsub : ε * N₁ < N₁ - N_hat c a := by linarith
    have habs : N₁ - N_hat c a ≤ |N_hat c a - N₁| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have h0_sum : π.mass 0 ≤
      (if ε * N₀ ≤ |N_hat 0 0 - N₀| then π.mass 0 else 0) +
      (if ε * N₁ ≤ |N_hat 0 0 - N₁| then π.mass 0 else 0) := by
    by_cases h0 : ε * N₀ ≤ |N_hat 0 0 - N₀|
    · simp only [h0, ↓reduceIte]
      split_ifs <;> linarith [π.nonneg 0]
    · have h1 := hdisj 0 0 (lt_of_not_ge h0)
      simp [h0, h1]
  have hcomp_sum : ∀ c : Fin (M + 1), c.val ≠ 0 →
      1 - (1 / 2) * ∫ a in Set.Ioi (0 : ℝ),
        |gammaScaleDensity c.val N₀ a - gammaScaleDensity c.val N₁ a| ≤
      (∫ a in Set.Ioi (0 : ℝ),
        (if ε * N₀ ≤ |N_hat c a - N₀| then (1 : ℝ) else 0) * gammaScaleDensity c.val N₀ a) +
      (∫ a in Set.Ioi (0 : ℝ),
        (if ε * N₁ ≤ |N_hat c a - N₁| then (1 : ℝ) else 0) * gammaScaleDensity c.val N₁ a) := by
    intro c hc
    have hc1 : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr hc
    set f₀ := gammaScaleDensity c.val N₀
    set f₁ := gammaScaleDensity c.val N₁
    have hf₀ := integrableOn_gammaScaleDensity hc1 hN₀
    have hf₁ := integrableOn_gammaScaleDensity hc1 hN₁
    let indA : ℝ → ℝ := fun a => if |N_hat c a - N₀| < ε * N₀ then 1 else 0
    let ind0 : ℝ → ℝ := fun a => if ε * N₀ ≤ |N_hat c a - N₀| then 1 else 0
    let ind1 : ℝ → ℝ := fun a => if ε * N₁ ≤ |N_hat c a - N₁| then 1 else 0
    have hmeasA : Measurable indA := by
      have hs : MeasurableSet {a : ℝ | |N_hat c a - N₀| < ε * N₀} :=
        measurableSet_lt (continuous_abs.measurable.comp ((hmeas c).sub measurable_const))
          measurable_const
      exact Measurable.ite hs measurable_const measurable_const
    have hmeas0 : Measurable ind0 := by
      have hs : MeasurableSet {a : ℝ | ε * N₀ ≤ |N_hat c a - N₀|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hmeas c).sub measurable_const))
      exact Measurable.ite hs measurable_const measurable_const
    have hmeas1 : Measurable ind1 := by
      have hs : MeasurableSet {a : ℝ | ε * N₁ ≤ |N_hat c a - N₁|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hmeas c).sub measurable_const))
      exact Measurable.ite hs measurable_const measurable_const
    have hint_A0 : IntegrableOn (fun a => indA a * f₀ a) (Set.Ioi 0) := by
      refine hf₀.mono' (hmeasA.aestronglyMeasurable.mul hf₀.aestronglyMeasurable) ?_
      filter_upwards with a
      have hnn : 0 ≤ f₀ a := gammaScaleDensity_nonneg c.val hN₀ a
      dsimp [indA]
      split_ifs
      · rw [one_mul, abs_of_nonneg hnn]
      · rw [zero_mul, abs_zero]
        exact hnn
    have hint_A1 : IntegrableOn (fun a => indA a * f₁ a) (Set.Ioi 0) := by
      refine hf₁.mono' (hmeasA.aestronglyMeasurable.mul hf₁.aestronglyMeasurable) ?_
      filter_upwards with a
      have hnn : 0 ≤ f₁ a := gammaScaleDensity_nonneg c.val hN₁ a
      dsimp [indA]
      split_ifs
      · rw [one_mul, abs_of_nonneg hnn]
      · rw [zero_mul, abs_zero]
        exact hnn
    have hint_1 : IntegrableOn (fun a => ind1 a * f₁ a) (Set.Ioi 0) := by
      refine hf₁.mono' (hmeas1.aestronglyMeasurable.mul hf₁.aestronglyMeasurable) ?_
      filter_upwards with a
      have hnn : 0 ≤ f₁ a := gammaScaleDensity_nonneg c.val hN₁ a
      dsimp [ind1]
      split_ifs
      · rw [one_mul, abs_of_nonneg hnn]
      · rw [zero_mul, abs_zero]
        exact hnn
    have h0_eq : ∫ a in Set.Ioi (0 : ℝ), ind0 a * f₀ a =
        1 - ∫ a in Set.Ioi (0 : ℝ), indA a * f₀ a := by
      have hpt : ∀ a : ℝ, ind0 a * f₀ a = f₀ a - indA a * f₀ a := by
        intro a
        dsimp [ind0, indA]
        by_cases h : |N_hat c a - N₀| < ε * N₀
        · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]
          ring
        · rw [ite_eq_right h, ite_eq_left (not_lt.mp h)]
          ring
      simp only [hpt]
      rw [integral_sub hf₀ hint_A0, integral_gammaScaleDensity_eq_one hc1 hN₀]
    have h1_ge : ∫ a in Set.Ioi (0 : ℝ), indA a * f₁ a ≤
        ∫ a in Set.Ioi (0 : ℝ), ind1 a * f₁ a := by
      refine setIntegral_mono_on hint_A1 hint_1 measurableSet_Ioi fun a _ => ?_
      have hnn := gammaScaleDensity_nonneg c.val hN₁ a
      dsimp [indA, ind1]
      by_cases h : |N_hat c a - N₀| < ε * N₀
      · rw [ite_eq_left h, ite_eq_left (hdisj c a h)]
      · rw [ite_eq_right h, zero_mul]
        split_ifs <;> linarith
    have hdiff_le : (∫ a in Set.Ioi (0 : ℝ), indA a * f₀ a) -
        (∫ a in Set.Ioi (0 : ℝ), indA a * f₁ a) ≤
        (1 / 2) * ∫ a in Set.Ioi (0 : ℝ), |f₀ a - f₁ a| := by
      have hint_Adiff : IntegrableOn (fun a => indA a * f₀ a - indA a * f₁ a) (Set.Ioi 0) :=
        hint_A0.sub hint_A1
      have hint_half : IntegrableOn (fun a => (1 / 2 : ℝ) * (f₀ a - f₁ a)) (Set.Ioi 0) :=
        (hf₀.sub hf₁).const_mul (1 / 2)
      have hshift : (∫ a in Set.Ioi (0 : ℝ), indA a * f₀ a) -
          (∫ a in Set.Ioi (0 : ℝ), indA a * f₁ a) =
          ∫ a in Set.Ioi (0 : ℝ), (indA a - 1 / 2) * (f₀ a - f₁ a) := by
        have h1 : ∫ a in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * (f₀ a - f₁ a) = 0 := by
          rw [integral_const_mul, integral_sub hf₀ hf₁,
            integral_gammaScaleDensity_eq_one hc1 hN₀,
            integral_gammaScaleDensity_eq_one hc1 hN₁, sub_self, mul_zero]
        have h2 : (fun a => (indA a - 1 / 2) * (f₀ a - f₁ a)) =
            fun a => (indA a * f₀ a - indA a * f₁ a) - (1 / 2 : ℝ) * (f₀ a - f₁ a) := by
          funext a
          ring
        rw [h2, integral_sub hint_Adiff hint_half, integral_sub hint_A0 hint_A1, h1, sub_zero]
      rw [hshift, ← integral_const_mul]
      have h_int_lhs : IntegrableOn (fun a => (indA a - 1 / 2) * (f₀ a - f₁ a)) (Set.Ioi 0) := by
        have h2 : (fun a => (indA a - 1 / 2) * (f₀ a - f₁ a)) =
            fun a => (indA a * f₀ a - indA a * f₁ a) - (1 / 2 : ℝ) * (f₀ a - f₁ a) := by
          funext a
          ring
        rw [h2]
        exact hint_Adiff.sub hint_half
      have h_int_rhs : IntegrableOn (fun a => (1 / 2 : ℝ) * |f₀ a - f₁ a|) (Set.Ioi 0) :=
        (hf₀.sub hf₁).norm.const_mul (1 / 2)
      refine setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioi fun a _ => ?_
      have habs : |indA a - 1 / 2| = 1 / 2 := by
        dsimp [indA]
        split_ifs <;> norm_num
      calc (indA a - 1 / 2) * (f₀ a - f₁ a)
          ≤ |(indA a - 1 / 2) * (f₀ a - f₁ a)| := le_abs_self _
        _ = |indA a - 1 / 2| * |f₀ a - f₁ a| := abs_mul _ _
        _ = (1 / 2) * |f₀ a - f₁ a| := by rw [habs]
    linarith
  have htot_sum : 1 - epochMixtureTV π N₀ N₁ ≤
      epochFailureProb π N₀ ε N_hat + epochFailureProb π N₁ ε N_hat := by
    have hsplit_one : (1 : ℝ) = π.mass 0 +
        ∑ c : Fin (M + 1), if c.val = 0 then 0 else π.mass c := by
      have h0 : π.mass 0 = ∑ c : Fin (M + 1), if c.val = 0 then π.mass c else 0 := by
        rw [Finset.sum_eq_single (0 : Fin (M + 1))]
        · simp
        · intro c _ hc
          have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [hcv]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h0, ← Finset.sum_add_distrib, ← π.total]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c.val = 0 <;> simp [hc]
    unfold epochFailureProb epochMixtureTV
    rw [Finset.mul_sum]
    have hsum_ineq : ∑ c : Fin (M + 1),
        ((if c.val = 0 then 0 else π.mass c) -
          (1 / 2) * (if c.val = 0 then 0 else π.mass c *
            ∫ a in Set.Ioi (0 : ℝ), |gammaScaleDensity c.val N₀ a - gammaScaleDensity c.val N₁ a|))
        ≤ ∑ c : Fin (M + 1),
          ((if c.val = 0 then 0 else π.mass c *
            ∫ a in Set.Ioi (0 : ℝ),
              (if ε * N₀ ≤ |N_hat c a - N₀| then (1 : ℝ) else 0) * gammaScaleDensity c.val N₀ a) +
          (if c.val = 0 then 0 else π.mass c *
            ∫ a in Set.Ioi (0 : ℝ),
              (if ε * N₁ ≤ |N_hat c a - N₁| then (1 : ℝ) else 0) *
                gammaScaleDensity c.val N₁ a)) := by
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hc : c.val = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        have h := mul_le_mul_of_nonneg_left (hcomp_sum c hc) (π.nonneg c)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_ineq
    linarith
  have hle_max : epochFailureProb π N₀ ε N_hat + epochFailureProb π N₁ ε N_hat ≤
      2 * max (epochFailureProb π N₀ ε N_hat) (epochFailureProb π N₁ ε N_hat) := by
    linarith [le_max_left (epochFailureProb π N₀ ε N_hat) (epochFailureProb π N₁ ε N_hat),
      le_max_right (epochFailureProb π N₀ ε N_hat) (epochFailureProb π N₁ ε N_hat)]
  linarith

theorem epochMixture_sq_error_eq {M : ℕ} (π : Law (Fin (M + 1))) {N : ℝ} (hN : 0 < N) :
    ∑ c : Fin (M + 1),
      (if c.val = 0 then 0
      else π.mass c * ∫ a in Set.Ioi (0 : ℝ),
        (a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a) =
      N ^ 2 * ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.val = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hc1 : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr hc
    have hcongr : (fun a : ℝ => (a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a) =
        fun a => (a - (c.val : ℝ) * N) ^ 2 * gammaScaleDensity c.val N a := by
      funext a
      ring
    rw [hcongr, integral_gammaScaleDensity_var hc1 hN]
    ring

theorem unconditional_epoch_mle_upper {M : ℕ} (π : Law (Fin (M + 1))) {N ε : ℝ}
    (hN : 0 < N) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm_pos : 0 < ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ))
    (hsubP : ∑ c : Fin (M + 1), π.mass c *
        ((c.val : ℝ) - ∑ j : Fin (M + 1), π.mass j * (j.val : ℝ)) ^ 2 ≤
      ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)) :
    epochFailureProb π N ε epochMLE ≤
      8 / (ε ^ 2 * ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)) := by
  set m := ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)
  set t : ℝ := (1 / 2) * ε * N * m
  have ht_pos : 0 < t := by positivity
  let badC : Fin (M + 1) → Prop := fun c => (1 / 2) * m ≤ |(c.val : ℝ) - m|
  have hbad0 : badC 0 := by
    dsimp [badC]
    simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hm_pos]
    linarith
  have hterm : ∀ c : Fin (M + 1), c.val ≠ 0 →
      π.mass c * ∫ a in Set.Ioi (0 : ℝ),
        (if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) * gammaScaleDensity c.val N a ≤
      (if badC c then π.mass c else 0) +
        (1 / t ^ 2) * (π.mass c * ∫ a in Set.Ioi (0 : ℝ),
          (a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a) := by
    intro c hc
    have hc1 : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr hc
    have hcf : (0 : ℝ) < (c.val : ℝ) := by exact_mod_cast hc1
    have hf := integrableOn_gammaScaleDensity hc1 hN
    have hmeas_ind :
        Measurable (fun a : ℝ => if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) := by
      have hm_mle : Measurable (epochMLE c) := by
        unfold epochMLE
        simp only [hc, ↓reduceIte]
        exact measurable_id.div_const _
      have hs : MeasurableSet {a : ℝ | ε * N ≤ |epochMLE c a - N|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp (hm_mle.sub measurable_const))
      exact Measurable.ite hs measurable_const measurable_const
    have hint_lhs : IntegrableOn
        (fun a => (if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) * gammaScaleDensity c.val N a)
        (Set.Ioi 0) := by
      refine hf.mono' (hmeas_ind.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards with a
      have hnn := gammaScaleDensity_nonneg c.val hN a
      split_ifs
      · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hnn]
      · simp [hnn]
    by_cases hbc : badC c
    · rw [ite_eq_left hbc]
      have hle1 : ∫ a in Set.Ioi (0 : ℝ),
          (if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) *
            gammaScaleDensity c.val N a ≤ 1 := by
        calc ∫ a in Set.Ioi (0 : ℝ),
              (if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) * gammaScaleDensity c.val N a
            ≤ ∫ a in Set.Ioi (0 : ℝ), gammaScaleDensity c.val N a := by
              refine setIntegral_mono_on hint_lhs hf measurableSet_Ioi fun a _ => ?_
              have hnn := gammaScaleDensity_nonneg c.val hN a
              split_ifs <;> linarith
          _ = 1 := integral_gammaScaleDensity_eq_one hc1 hN
      have hvar_nn : 0 ≤ (1 / t ^ 2) * (π.mass c * ∫ a in Set.Ioi (0 : ℝ),
          (a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a) := by
        refine mul_nonneg (by positivity) (mul_nonneg (π.nonneg c) ?_)
        exact setIntegral_nonneg measurableSet_Ioi fun a _ =>
          mul_nonneg (sq_nonneg _) (gammaScaleDensity_nonneg c.val hN a)
      nlinarith [π.nonneg c]
    · rw [ite_eq_right hbc, zero_add]
      have hc_gt : (1 / 2) * m < (c.val : ℝ) := by
        dsimp [badC] at hbc
        push Not at hbc
        linarith [(abs_lt.mp hbc).1]
      have hvar_int : IntegrableOn
          (fun a => (1 / t ^ 2) * ((a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a))
          (Set.Ioi 0) := by
        have hcongr :
            (fun a : ℝ => (1 / t ^ 2) * ((a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a)) =
            fun a => (1 / t ^ 2) * ((a - (c.val : ℝ) * N) ^ 2 * gammaScaleDensity c.val N a) := by
          funext a
          ring
        rw [hcongr]
        exact (integrableOn_sq_sub_gammaScaleDensity hc1 hN).const_mul (1 / t ^ 2)
      have hpt : ∫ a in Set.Ioi (0 : ℝ),
          (if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) * gammaScaleDensity c.val N a ≤
          (1 / t ^ 2) * ∫ a in Set.Ioi (0 : ℝ),
            (a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_lhs hvar_int measurableSet_Ioi fun a _ => ?_
        have hnn := gammaScaleDensity_nonneg c.val hN a
        split_ifs with hfail
        · rw [one_mul]
          have hmle : epochMLE c a = a / (c.val : ℝ) := by simp [epochMLE, hc]
          rw [hmle] at hfail
          have hratio : |a / (c.val : ℝ) - N| = |a - N * (c.val : ℝ)| / (c.val : ℝ) := by
            rw [show a / (c.val : ℝ) - N = (a - N * (c.val : ℝ)) / (c.val : ℝ) by
              field_simp [hcf.ne'], abs_div, abs_of_pos hcf]
          rw [hratio, le_div_iff₀ hcf] at hfail
          have hge_t : t ≤ |a - N * (c.val : ℝ)| := by
            have h1 : t < ε * N * (c.val : ℝ) := by
              dsimp [t]
              nlinarith [mul_pos hε0 hN]
            linarith
          have hsq_ge : 1 ≤ (1 / t ^ 2) * (a - N * (c.val : ℝ)) ^ 2 := by
            have h1 : t ^ 2 ≤ (a - N * (c.val : ℝ)) ^ 2 := by
              simpa only [sq_abs] using (sq_le_sq₀ ht_pos.le (abs_nonneg _)).mpr hge_t
            have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr (sq_pos_of_pos ht_pos)).le
            rw [one_div, inv_mul_cancel₀ (sq_pos_of_pos ht_pos).ne'] at h2
            simpa [one_div] using h2
          calc gammaScaleDensity c.val N a = 1 * gammaScaleDensity c.val N a := (one_mul _).symm
            _ ≤ ((1 / t ^ 2) * (a - N * (c.val : ℝ)) ^ 2) * gammaScaleDensity c.val N a :=
              mul_le_mul_of_nonneg_right hsq_ge hnn
            _ = (1 / t ^ 2) * ((a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a) := by ring
        · rw [zero_mul]
          exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hnn)
      have hmul := mul_le_mul_of_nonneg_left hpt (π.nonneg c)
      linarith
  have hsum_all : epochFailureProb π N ε epochMLE ≤
      probability π badC +
        (1 / t ^ 2) * (N ^ 2 * m) := by
    unfold epochFailureProb
    have h0_le : (if ε * N ≤ |epochMLE (M := M) 0 0 - N| then π.mass 0 else 0) ≤
        if badC 0 then π.mass 0 else 0 := by
      rw [ite_eq_left hbad0]
      split_ifs <;> linarith [π.nonneg 0]
    have hprob_split : probability π badC = (if badC 0 then π.mass 0 else 0) +
        ∑ c : Fin (M + 1), if c.val = 0 then 0 else (if badC c then π.mass c else 0) := by
      classical
      unfold probability
      have h0 : (if badC 0 then π.mass 0 else 0) =
          ∑ c : Fin (M + 1), if c.val = 0 then (if badC c then π.mass c else 0) else 0 := by
        rw [Finset.sum_eq_single (0 : Fin (M + 1))]
        · simp
        · intro c _ hc
          have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [hcv]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h0, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c.val = 0 <;> simp [hc]
    have hmain : ∑ c : Fin (M + 1), (if c.val = 0 then 0 else
        π.mass c * ∫ a in Set.Ioi (0 : ℝ),
          (if ε * N ≤ |epochMLE c a - N| then (1 : ℝ) else 0) * gammaScaleDensity c.val N a) ≤
        (∑ c : Fin (M + 1), if c.val = 0 then 0 else (if badC c then π.mass c else 0)) +
        (1 / t ^ 2) * (N ^ 2 * m) := by
      have hsq_eq : (1 / t ^ 2) * (N ^ 2 * m) =
          ∑ c : Fin (M + 1), (1 / t ^ 2) * (if c.val = 0 then 0 else
            π.mass c * ∫ a in Set.Ioi (0 : ℝ),
              (a - N * (c.val : ℝ)) ^ 2 * gammaScaleDensity c.val N a) := by
        rw [← epochMixture_sq_error_eq π hN, Finset.mul_sum]
      rw [hsq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hc : c.val = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        exact hterm c hc
    linarith
  have hcheb_badC : probability π badC ≤ 4 / m := by
    have ht1 : 0 < (1 / 2) * m := by linarith
    have hc := finite_chebyshev π (fun c : Fin (M + 1) => (c.val : ℝ)) m ht1
    calc probability π badC
        ≤ rejection π (fun c : Fin (M + 1) => ((c.val : ℝ) - m) ^ 2) / ((1 / 2) * m) ^ 2 := hc
      _ ≤ m / ((1 / 2) * m) ^ 2 := div_le_div_of_nonneg_right hsubP (sq_nonneg _)
      _ = 4 / m := by
        field_simp [hm_pos.ne']
        ring
  have hterm2 : (1 / t ^ 2) * (N ^ 2 * m) = 4 / (ε ^ 2 * m) := by
    dsimp [t]
    field_simp [hε0.ne', hN.ne', hm_pos.ne']
    ring
  have h4m : 4 / m ≤ 4 / (ε ^ 2 * m) := by
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hden : ε ^ 2 * m ≤ m := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have h8 : 4 / (ε ^ 2 * m) + 4 / (ε ^ 2 * m) = 8 / (ε ^ 2 * m) := by ring
  linarith

private lemma binom_sum_eq (L : ℕ) (p q : ℝ) :
    ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) * p ^ k * q ^ (L - k) = (p + q) ^ L := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma binom_first_moment (L : ℕ) (p q : ℝ) :
    ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) * p ^ k * q ^ (L - k) * (k : ℝ) =
      (L : ℝ) * p * (p + q) ^ (L - 1) := by
  cases L with
  | zero => simp
  | succ L =>
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel,
      ← binom_sum_eq L p q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hch : ((L + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((L + 1 : ℕ) : ℝ) * (L.choose k : ℝ) := by
      have h := Nat.add_one_mul_choose_eq L k
      have h' : (L + 1) * L.choose k = (L + 1).choose (k + 1) * (k + 1) := by linarith
      exact_mod_cast h'.symm
    have hpow : p ^ (k + 1) = p * p ^ k := pow_succ' p k
    have hsub : L + 1 - (k + 1) = L - k := by omega
    rw [hsub, hpow]
    calc ((L + 1).choose (k + 1) : ℝ) * (p * p ^ k) * q ^ (L - k) * ((k + 1 : ℕ) : ℝ)
        = (((L + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * p * p ^ k * q ^ (L - k) := by ring
      _ = ((L + 1 : ℕ) : ℝ) * (L.choose k : ℝ) * p * p ^ k * q ^ (L - k) := by rw [hch]
      _ = ((L + 1 : ℕ) : ℝ) * p * ((L.choose k : ℝ) * p ^ k * q ^ (L - k)) := by ring

private lemma binom_second_factorial_moment (L : ℕ) (p q : ℝ) :
    ∑ k ∈ Finset.range (L + 1),
        (L.choose k : ℝ) * p ^ k * q ^ (L - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
      (L : ℝ) * ((L : ℝ) - 1) * p ^ 2 * (p + q) ^ (L - 2) := by
  rcases L with _ | _ | L
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_one, sub_self]
    rw [show L + 1 + 1 - 2 = L by omega, ← binom_sum_eq L p q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h1 := Nat.add_one_mul_choose_eq (L + 1) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq L k
    have hch_nat :
        (L + 2) * (L + 1) * L.choose k = (L + 2).choose (k + 2) * ((k + 2) * (k + 1)) := by
      calc (L + 2) * (L + 1) * L.choose k
          = (L + 2) * ((L + 1) * L.choose k) := by ring
        _ = (L + 2) * ((L + 1).choose (k + 1) * (k + 1)) := by rw [h2]
        _ = ((L + 2) * (L + 1).choose (k + 1)) * (k + 1) := by ring
        _ = ((L + 2).choose (k + 2) * (k + 2)) * (k + 1) := by rw [h1]
        _ = (L + 2).choose (k + 2) * ((k + 2) * (k + 1)) := by ring
    have hch : ((L + 2).choose (k + 2) : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) =
        (((L : ℝ) + 2) * ((L : ℝ) + 1)) * (L.choose k : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hch_nat.symm
      push_cast at h
      linarith
    have hsub : L + 1 + 1 - (k + 1 + 1) = L - k := by omega
    have hpow : p ^ (k + 1 + 1) = p ^ 2 * p ^ k := by
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]
      ring
    rw [hsub, hpow]
    push_cast
    have hcoeff : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
      ring
    have hLcoeff : ((L : ℝ) + 1 + 1) * ((L : ℝ) + 1 + 1 - 1) = ((L : ℝ) + 2) * ((L : ℝ) + 1) := by
      ring
    rw [hcoeff]
    calc ((L + 2).choose (k + 2) : ℝ) * (p ^ 2 * p ^ k) * q ^ (L - k) *
          (((k : ℝ) + 2) * ((k : ℝ) + 1))
        = (((L + 2).choose (k + 2) : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 1))) *
            p ^ 2 * p ^ k * q ^ (L - k) := by ring
      _ = (((L : ℝ) + 2) * ((L : ℝ) + 1)) * (L.choose k : ℝ) * p ^ 2 * p ^ k * q ^ (L - k) := by
            rw [hch]
      _ = ((L : ℝ) + 1 + 1) * ((L : ℝ) + 1 + 1 - 1) *
            p ^ 2 * ((L.choose k : ℝ) * p ^ k * q ^ (L - k)) := by
            rw [← hLcoeff]
            ring

def epochBinomialLaw (L : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law (Fin (L + 1)) where
  mass := fun k => (L.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (L - k.val)
  nonneg := fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (L.choose k : ℝ) * p ^ k * (1 - p) ^ (L - k)) (L + 1),
      binom_sum_eq L p (1 - p), add_sub_cancel, one_pow]

theorem epochBinomialLaw_mean (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin (L + 1), (epochBinomialLaw L p hp0 hp1).mass k * (k.val : ℝ) = (L : ℝ) * p := by
  dsimp [epochBinomialLaw]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (L.choose k : ℝ) * p ^ k * (1 - p) ^ (L - k) * (k : ℝ)) (L + 1),
    binom_first_moment L p (1 - p), add_sub_cancel, one_pow, mul_one]

theorem epochBinomialLaw_var (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin (L + 1), (epochBinomialLaw L p hp0 hp1).mass k * ((k.val : ℝ) - (L : ℝ) * p) ^ 2 =
      (L : ℝ) * p * (1 - p) := by
  have h1 := epochBinomialLaw_mean L hp0 hp1
  have h0 := (epochBinomialLaw L p hp0 hp1).total
  have h2 : ∑ k : Fin (L + 1),
      (epochBinomialLaw L p hp0 hp1).mass k * ((k.val : ℝ) * ((k.val : ℝ) - 1)) =
      (L : ℝ) * ((L : ℝ) - 1) * p ^ 2 := by
    dsimp [epochBinomialLaw]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (L.choose k : ℝ) * p ^ k * (1 - p) ^ (L - k) * ((k : ℝ) * ((k : ℝ) - 1))) (L + 1),
      binom_second_factorial_moment L p (1 - p), add_sub_cancel, one_pow, mul_one]
  have hexp : ∀ k : Fin (L + 1),
      (epochBinomialLaw L p hp0 hp1).mass k * ((k.val : ℝ) - (L : ℝ) * p) ^ 2 =
        (epochBinomialLaw L p hp0 hp1).mass k * ((k.val : ℝ) * ((k.val : ℝ) - 1)) +
        (1 - 2 * (L : ℝ) * p) * ((epochBinomialLaw L p hp0 hp1).mass k * (k.val : ℝ)) +
        ((L : ℝ) * p) ^ 2 * (epochBinomialLaw L p hp0 hp1).mass k := by
    intro k
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h1, h0]
  ring

theorem bern_subPoisson {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin 2, (epochBinomialLaw 1 p hp0 hp1).mass k *
        ((k.val : ℝ) - ∑ j : Fin 2, (epochBinomialLaw 1 p hp0 hp1).mass j * (j.val : ℝ)) ^ 2 ≤
      ∑ k : Fin 2, (epochBinomialLaw 1 p hp0 hp1).mass k * (k.val : ℝ) := by
  rw [epochBinomialLaw_mean 1 hp0 hp1, epochBinomialLaw_var 1 hp0 hp1]
  simp only [Nat.cast_one, one_mul]
  nlinarith

theorem binomial_subPoisson (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin (L + 1), (epochBinomialLaw L p hp0 hp1).mass k *
        ((k.val : ℝ) - ∑ j : Fin (L + 1), (epochBinomialLaw L p hp0 hp1).mass j * (j.val : ℝ)) ^ 2 ≤
      ∑ k : Fin (L + 1), (epochBinomialLaw L p hp0 hp1).mass k * (k.val : ℝ) := by
  rw [epochBinomialLaw_mean L hp0 hp1, epochBinomialLaw_var L hp0 hp1]
  have hLp : 0 ≤ (L : ℝ) * p := mul_nonneg (Nat.cast_nonneg L) hp0
  nlinarith

theorem unconditional_binomial_epoch_mle_upper (L : ℕ) (hL : 0 < L) {N κ ε : ℝ}
    (hN : 0 < N) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    epochFailureProb (epochBinomialLaw L κ hκ0.le hκ1) N ε epochMLE ≤
      8 / (ε ^ 2 * ((L : ℝ) * κ)) := by
  have hm_eq := epochBinomialLaw_mean L hκ0.le hκ1
  have hm_pos : 0 < ∑ c : Fin (L + 1), (epochBinomialLaw L κ hκ0.le hκ1).mass c * (c.val : ℝ) := by
    rw [hm_eq]
    exact mul_pos (Nat.cast_pos.mpr hL) hκ0
  have h := unconditional_epoch_mle_upper (epochBinomialLaw L κ hκ0.le hκ1) hN hε0 hε1 hm_pos
    (binomial_subPoisson L hκ0.le hκ1)
  rwa [hm_eq] at h

end GammaScaleEpochHorizons

section KingmanLogarithmicHorizon

def kingmanFallingRatio (n j : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico 1 j, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + (i : ℝ)))

def kingmanF (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    (2 * (j : ℝ) - 1) * kingmanFallingRatio n j *
      Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t))

def kingmanDoublingCoal (n : ℕ) (t : ℝ) : ℝ :=
  kingmanF n t - kingmanF n (2 * t)

private lemma alternating_choose_rising_sum (m x : ℕ) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) * ((x + r + m).choose m : ℝ) = 1 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ r ∈ Finset.range (m + 1 + 1),
        (-1 : ℝ) ^ (m + 1 - r) * ((m + 1).choose r : ℝ) * ((x + r + (m + 1)).choose (m + 1) : ℝ) =
        ∑ r ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) *
            (((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) -
              ((x + r + (m + 1)).choose (m + 1) : ℝ)) := by
      have hL := Finset.sum_range_succ'
        (fun r => (-1 : ℝ) ^ (m + 1 - r) * ((m + 1).choose r : ℝ) *
          ((x + r + (m + 1)).choose (m + 1) : ℝ)) (m + 1)
      have hterm : ∀ r ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m + 1 - (r + 1)) * ((m + 1).choose (r + 1) : ℝ) *
            ((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) =
          (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) *
            ((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) +
          (-1 : ℝ) ^ (m - r) * (m.choose (r + 1) : ℝ) *
            ((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) := by
        intro r _
        rw [show m + 1 - (r + 1) = m - r by omega, Nat.choose_succ_succ]
        push_cast
        ring
      rw [hL, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hshift : (∑ r ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (m - r) * (m.choose (r + 1) : ℝ) *
              ((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ)) +
          (-1 : ℝ) ^ (m + 1 - 0) * ((m + 1).choose 0 : ℝ) *
            ((x + 0 + (m + 1)).choose (m + 1) : ℝ) =
          - ∑ r ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) *
              ((x + r + (m + 1)).choose (m + 1) : ℝ) := by
        have hdrop : ∑ r ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (m - r) * (m.choose (r + 1) : ℝ) *
              ((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) =
            ∑ r ∈ Finset.range m,
              (-1 : ℝ) ^ (m - r) * (m.choose (r + 1) : ℝ) *
                ((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
          simp
        rw [hdrop, Finset.sum_range_succ'
          (fun r => (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) *
            ((x + r + (m + 1)).choose (m + 1) : ℝ)) m]
        rw [neg_add, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          have he : m - r = (m - (r + 1)) + 1 := by omega
          rw [he, pow_succ]
          ring
        · simp [pow_succ]
      rw [add_assoc, hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hsplit]
    have hpascal : ∀ r ∈ Finset.range (m + 1),
        (((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) -
          ((x + r + (m + 1)).choose (m + 1) : ℝ)) =
        (((x + 1) + r + m).choose m : ℝ) := by
      intro r _
      have h := Nat.choose_succ_succ (x + r + (m + 1)) m
      have h1 : x + (r + 1) + (m + 1) = (x + r + (m + 1)) + 1 := by omega
      have h2 : (x + 1) + r + m = x + r + (m + 1) := by omega
      rw [h1, h2, h]
      push_cast
      ring
    have hcongr : ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) *
          (((x + (r + 1) + (m + 1)).choose (m + 1) : ℝ) -
            ((x + r + (m + 1)).choose (m + 1) : ℝ)) =
        ∑ r ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) * (((x + 1) + r + m).choose m : ℝ) :=
      Finset.sum_congr rfl fun r hr => by rw [hpascal r hr]
    rw [hcongr]
    exact ih (x + 1)

private lemma kingmanFallingRatio_eq_factorial {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    kingmanFallingRatio n j =
      (n.factorial : ℝ) * ((n - 1).factorial : ℝ) /
        (((n - j).factorial : ℝ) * ((n + j - 1).factorial : ℝ)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj with h1 | hgt
    · have hj0 : j = 0 := by omega
      subst hj0
      unfold kingmanFallingRatio
      simp only [Finset.Ico_self, Finset.prod_empty, Nat.add_sub_cancel]
      have hn1 : n = (n - 1) + 1 := by omega
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hf1 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hf, hf1]
    · have hj1 : 1 ≤ j := by omega
      have hjn' : j ≤ n := by omega
      unfold kingmanFallingRatio
      rw [Finset.prod_Ico_succ_top hj1]
      change kingmanFallingRatio n j * (((n : ℝ) - (j : ℝ)) / ((n : ℝ) + (j : ℝ))) = _
      rw [ih hj1 hjn']
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      have hadd : n + (j + 1) - 1 = (n + j - 1) + 1 := by omega
      rw [hsub, Nat.factorial_succ (n - (j + 1)), hadd, Nat.factorial_succ (n + j - 1)]
      push_cast
      have hc1 : (((n - (j + 1) : ℕ) : ℝ) + 1) = (n : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hc2 : (((n + j - 1 : ℕ) : ℝ) + 1) = (n : ℝ) + (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hc1, hc2]
      have hd1 : ((n - (j + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hd2 : ((n + j - 1).factorial : ℝ) ≠ 0 := by positivity
      have hd3 : (n : ℝ) - (j : ℝ) ≠ 0 := by
        have hlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (show j < n by omega)
        linarith
      have hd4 : (n : ℝ) + (j : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2, hd3, hd4]

theorem kingmanF_eq_expected_lineageLaw (n : ℕ) (t : ℝ) :
    kingmanF n t = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Rhone.Coalescent.lineageLaw n t k := by
  have h1 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Rhone.Coalescent.lineageLaw n t k =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n,
        Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
          ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold Rhone.Coalescent.lineageLaw
    rw [ite_eq_left hk.1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1]
  have hswap : ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n,
        Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
          ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j) =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
        Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
          ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j) := by
    have hL : ∀ k ∈ Finset.Icc 1 n,
        ∑ j ∈ Finset.Icc k n,
          Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
            ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j) =
        ∑ j ∈ Finset.Icc 1 n,
          if k ≤ j then
            Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
              ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j)
          else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    have hR : ∀ j ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.Icc 1 j,
          Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
            ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j) =
        ∑ k ∈ Finset.Icc 1 n,
          if k ≤ j then
            Real.exp (-((Rhone.Coalescent.coalRate j : ℝ) * t)) *
              ((k : ℝ) * Rhone.Coalescent.lineageCoeff n k j)
          else 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
  rw [hswap]
  unfold kingmanF
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [← Finset.mul_sum]
  have hrate : (Rhone.Coalescent.coalRate j : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    unfold Rhone.Coalescent.coalRate
    push_cast
    rfl
  rw [hrate, mul_comm (Real.exp _)]
  congr 1
  have hinner : ∑ k ∈ Finset.Icc 1 j, (k : ℝ) * Rhone.Coalescent.lineageCoeff n k j =
      (2 * (j : ℝ) - 1) * kingmanFallingRatio n j := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [kingmanFallingRatio_eq_factorial hj.1 hj.2]
    have hreindex :
        ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * Rhone.Coalescent.lineageCoeff n k (m + 1) =
        ∑ r ∈ Finset.range (m + 1),
          ((r + 1 : ℕ) : ℝ) * Rhone.Coalescent.lineageCoeff n (r + 1) (m + 1) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Nat.sub_add_cancel hk.1]
    rw [hreindex]
    have hfactor : ∀ r ∈ Finset.range (m + 1),
        ((r + 1 : ℕ) : ℝ) * Rhone.Coalescent.lineageCoeff n (r + 1) (m + 1) =
          (2 * ((m + 1 : ℕ) : ℝ) - 1) *
            ((n.factorial : ℝ) * ((n - 1).factorial : ℝ) /
              (((n - (m + 1)).factorial : ℝ) * ((n + (m + 1) - 1).factorial : ℝ))) *
            ((-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) * ((0 + r + m).choose m : ℝ)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      unfold Rhone.Coalescent.lineageCoeff
      rw [show m + 1 - (r + 1) = m - r by omega,
        show r + 1 + (m + 1) - 2 = r + m by omega,
        show r + 1 - 1 = r by omega,
        Nat.factorial_succ r]
      have hch1 : (m.choose r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) =
          (m.factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ m by omega)
        exact_mod_cast h
      have hch2 : ((0 + r + m).choose m : ℝ) * (m.factorial : ℝ) * (r.factorial : ℝ) =
          ((r + m).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 0 + r + m by omega)
        rw [show 0 + r + m - m = r by omega, zero_add] at h
        have h' : (0 + r + m).choose m * m.factorial * r.factorial = (r + m).factorial := by
          simpa [zero_add] using h
        exact_mod_cast h'
      have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      have hmrf : ((m - r).factorial : ℝ) ≠ 0 := by positivity
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdn1 : ((n - (m + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hdn2 : ((n + (m + 1) - 1).factorial : ℝ) ≠ 0 := by positivity
      have hch1' : (m.choose r : ℝ) =
          (m.factorial : ℝ) / ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) := by
        field_simp [hrf, hmrf]
        linarith
      have hch2' : ((0 + r + m).choose m : ℝ) =
          ((r + m).factorial : ℝ) / ((m.factorial : ℝ) * (r.factorial : ℝ)) := by
        field_simp [hmf, hrf]
        linarith
      rw [hch1', hch2']
      push_cast
      field_simp [hrf, hmf, hmrf, hr1, hdn1, hdn2]
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, alternating_choose_rising_sum m 0, mul_one]
  exact hinner.symm

private lemma kingmanFallingRatio_mem_Ioc {n j : ℕ} (hjn : j ≤ n) :
    0 < kingmanFallingRatio n j ∧ kingmanFallingRatio n j ≤ 1 := by
  unfold kingmanFallingRatio
  constructor
  · refine Finset.prod_pos fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have hlt : (i : ℝ) < (n : ℝ) := by exact_mod_cast (hi.2.trans_le hjn)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    exact div_pos (by linarith) (by linarith)
  · have hprod_le : ∀ s : Finset ℕ,
        (∀ i ∈ s, 0 ≤ (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + (i : ℝ))) ∧
          (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + (i : ℝ))) ≤ 1) →
        ∏ i ∈ s, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + (i : ℝ))) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha' := hs a (Finset.mem_insert_self a s)
        have hs' := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
        have hnn : 0 ≤ ∏ i ∈ s, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + (i : ℝ))) :=
          Finset.prod_nonneg fun i hi => (hs i (Finset.mem_insert_of_mem hi)).1
        nlinarith
    refine hprod_le (Finset.Ico 1 j) fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have hlt : (i : ℝ) < (n : ℝ) := by exact_mod_cast (hi.2.trans_le hjn)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ m ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hid : (∑ m ∈ Finset.range N, r ^ m) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  linarith [pow_nonneg hr0 N]

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  have hid : (∑ m ∈ Finset.range N, (m : ℝ) * r ^ m) * (1 - r) ^ 2 =
      r - r ^ N * ((N : ℝ) * (1 - r) + r) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have hnn : 0 ≤ r ^ N * ((N : ℝ) * (1 - r) + r) :=
    mul_nonneg (pow_nonneg hr0 N) (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  linarith

private lemma exp_neg_three_lt : Real.exp (-3 : ℝ) < 1 / 20 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [hpow]
    have hcube : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
    have hmono : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
      nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
    linarith
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using h3)

theorem kingmanF_tail_bound {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    kingmanHorizonConst n * Real.exp (-t) ≤ kingmanF n t - 1 ∧
      kingmanF n t - 1 ≤ kingmanHorizonConst n * Real.exp (-t) + (54 / 10) * Real.exp (-3 * t) := by
  have hterm1 : (2 * ((1 : ℕ) : ℝ) - 1) * kingmanFallingRatio n 1 *
      Real.exp (-((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2) * t)) = 1 := by
    unfold kingmanFallingRatio
    norm_num
  have hterm2 : (2 * ((2 : ℕ) : ℝ) - 1) * kingmanFallingRatio n 2 *
      Real.exp (-((((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2) * t)) =
      kingmanHorizonConst n * Real.exp (-t) := by
    unfold kingmanFallingRatio kingmanHorizonConst
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]
    norm_num
    ring
  have hsplit : kingmanF n t - 1 = kingmanHorizonConst n * Real.exp (-t) +
      ∑ j ∈ Finset.Icc 3 n,
        (2 * (j : ℝ) - 1) * kingmanFallingRatio n j *
          Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t)) := by
    unfold kingmanF
    have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), hterm1, hterm2]
    ring
  rw [hsplit]
  constructor
  · have hnn : 0 ≤ ∑ j ∈ Finset.Icc 3 n,
        (2 * (j : ℝ) - 1) * kingmanFallingRatio n j *
          Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t)) := by
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hf := (kingmanFallingRatio_mem_Ioc hj.2).1
      exact mul_nonneg (mul_nonneg (by linarith) hf.le) (Real.exp_pos _).le
    linarith
  · set r : ℝ := Real.exp (-3 * t)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr_le : r ≤ Real.exp (-3 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have hr_lt : r < 1 / 20 := hr_le.trans_lt exp_neg_three_lt
    have hr1 : r < 1 := by linarith
    have htail_le : ∑ j ∈ Finset.Icc 3 n,
        (2 * (j : ℝ) - 1) * kingmanFallingRatio n j *
          Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t)) ≤
        r * ∑ m ∈ Finset.range (n - 2), (2 * (m : ℝ) + 5) * r ^ m := by
      have hreindex : ∑ j ∈ Finset.Icc 3 n,
          (2 * (j : ℝ) - 1) * kingmanFallingRatio n j *
            Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t)) =
          ∑ m ∈ Finset.range (n - 2),
            (2 * ((m + 3 : ℕ) : ℝ) - 1) * kingmanFallingRatio n (m + 3) *
              Real.exp (-((((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2) * t)) := by
        refine Finset.sum_bij (fun j _ => j - 3) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨m + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Nat.sub_add_cancel hj.1]
      rw [hreindex, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hf := kingmanFallingRatio_mem_Ioc (n := n) (j := m + 3) (by omega)
      have hrate : 3 * ((m : ℝ) + 1) ≤ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2 := by
        push_cast
        have hm_nat : (m : ℝ) * ((m : ℝ) - 1) ≥ 0 := by
          cases m with
          | zero => simp
          | succ m' =>
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) m']
        nlinarith
      have hexp : Real.exp (-((((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2) * t)) ≤
          r * r ^ m := by
        have hpow : r * r ^ m = Real.exp (-(3 * ((m : ℝ) + 1) * t)) := by
          dsimp [r]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
        rw [hpow]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hcoef : (2 * ((m + 3 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) + 5 := by
        push_cast
        ring
      rw [hcoef]
      have hpos : 0 ≤ 2 * (m : ℝ) + 5 := by positivity
      calc (2 * (m : ℝ) + 5) * kingmanFallingRatio n (m + 3) *
            Real.exp (-((((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2) * t))
          ≤ (2 * (m : ℝ) + 5) * 1 * (r * r ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf.2 hpos) hexp (Real.exp_pos _).le
              (by linarith)
        _ = r * ((2 * (m : ℝ) + 5) * r ^ m) := by ring
    have hsum_bd : ∑ m ∈ Finset.range (n - 2), (2 * (m : ℝ) + 5) * r ^ m ≤ 54 / 10 := by
      have hsplit_s : ∑ m ∈ Finset.range (n - 2), (2 * (m : ℝ) + 5) * r ^ m =
          2 * ∑ m ∈ Finset.range (n - 2), (m : ℝ) * r ^ m +
          5 * ∑ m ∈ Finset.range (n - 2), r ^ m := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        ring
      rw [hsplit_s]
      have h1 := geom_sum_le hr0 hr1 (n - 2)
      have h2 := weighted_geom_sum_le hr0 hr1 (n - 2)
      have h1r : 19 / 20 < 1 - r := by linarith
      have hb1 : 1 / (1 - r) ≤ 20 / 19 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hb2 : r / (1 - r) ^ 2 ≤ (1 / 20) / (19 / 20) ^ 2 := by
        have hsq : (19 / 20 : ℝ) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
        exact div_le_div₀ (by norm_num) hr_lt.le (by norm_num) hsq
      linarith
    have hfin := htail_le.trans (mul_le_mul_of_nonneg_left hsum_bd hr0)
    linarith

private lemma exp_055_ge_taylor : (170125 / 100000 : ℝ) ≤ Real.exp (55 / 100 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 55 / 100 by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

private lemma exp_neg_055_le_margin :
    Real.exp (-(55 / 100 : ℝ)) ≤ 1 - Real.exp (-1 : ℝ) - (54 / 10) * Real.exp (-5 : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.exp (-1 : ℝ) < 1 / 2.7182818283 := by
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using he)
  have h5 : Real.exp (-5 : ℝ) < 1 / (2.7182818283 : ℝ) ^ 5 := by
    have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hgt : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 := by
      rw [hpow]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hgt)
  have h055 : Real.exp (-(55 / 100 : ℝ)) ≤ 100000 / 170125 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 170125 / 100000) exp_055_ge_taylor
    simpa [inv_div] using hinv
  have hnum : (100000 / 170125 : ℝ) ≤
      1 - 1 / 2.7182818283 - (54 / 10) * (1 / (2.7182818283 : ℝ) ^ 5) := by norm_num
  linarith

theorem kingmanDoublingCoal_envelope_055 {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-t - 55 / 100) * kingmanHorizonConst n ≤ kingmanDoublingCoal n t ∧
      kingmanDoublingCoal n t ≤ Real.exp (-t + 55 / 100) * kingmanHorizonConst n := by
  have han_ge1 : (1 : ℝ) ≤ kingmanHorizonConst n := by
    unfold kingmanHorizonConst
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h1 := kingmanF_tail_bound hn ht
  have h2 := kingmanF_tail_bound hn (show (1 : ℝ) ≤ 2 * t by linarith)
  have hdiff_eq : kingmanDoublingCoal n t = (kingmanF n t - 1) - (kingmanF n (2 * t) - 1) := by
    unfold kingmanDoublingCoal
    ring
  constructor
  · have hlow : kingmanHorizonConst n * Real.exp (-t) -
        (kingmanHorizonConst n * Real.exp (-(2 * t)) + (54 / 10) * Real.exp (-3 * (2 * t))) ≤
        kingmanDoublingCoal n t := by
      rw [hdiff_eq]
      linarith [h1.1, h2.2]
    have he2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he6 : Real.exp (-3 * (2 * t)) = Real.exp (-t) * Real.exp (-5 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have ht1 : Real.exp (-t) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have ht5 : Real.exp (-5 * t) ≤ Real.exp (-5 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have hfactor : Real.exp (-t - 55 / 100) * kingmanHorizonConst n =
        Real.exp (-(55 / 100 : ℝ)) * (kingmanHorizonConst n * Real.exp (-t)) := by
      rw [show -t - 55 / 100 = -(55 / 100 : ℝ) + -t by ring, Real.exp_add]
      ring
    rw [hfactor]
    have hsub_le : kingmanHorizonConst n * Real.exp (-(2 * t)) +
          (54 / 10) * Real.exp (-3 * (2 * t)) ≤
        (Real.exp (-1 : ℝ) + (54 / 10) * Real.exp (-5 : ℝ)) *
          (kingmanHorizonConst n * Real.exp (-t)) := by
      rw [he2, he6]
      have ha_pos : 0 < kingmanHorizonConst n := by linarith
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have ha1 : (54 / 10 : ℝ) * (Real.exp (-t) * Real.exp (-5 * t)) ≤
          (54 / 10) * (Real.exp (-t) * Real.exp (-5 : ℝ)) * kingmanHorizonConst n := by
        have hstep1 : (54 / 10 : ℝ) * (Real.exp (-t) * Real.exp (-5 * t)) ≤
            (54 / 10) * (Real.exp (-t) * Real.exp (-5 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht5 hexp_pos.le) (by norm_num)
        have hstep2 : (54 / 10 : ℝ) * (Real.exp (-t) * Real.exp (-5 : ℝ)) ≤
            (54 / 10) * (Real.exp (-t) * Real.exp (-5 : ℝ)) * kingmanHorizonConst n :=
          le_mul_of_one_le_right (by positivity) han_ge1
        exact hstep1.trans hstep2
      have ha2 : kingmanHorizonConst n * (Real.exp (-t) * Real.exp (-t)) ≤
          kingmanHorizonConst n * (Real.exp (-t) * Real.exp (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 hexp_pos.le) ha_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right exp_neg_055_le_margin
      (mul_nonneg (by linarith : 0 ≤ kingmanHorizonConst n) (Real.exp_pos (-t)).le)
    linarith
  · rcases eq_or_lt_of_le hn with rfl | hn3
    · have hF2 : ∀ s : ℝ, kingmanF 2 s = 1 + Real.exp (-s) := by
        intro s
        unfold kingmanF kingmanFallingRatio
        rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
        rw [show Finset.Ico 1 1 = ∅ by decide, show Finset.Ico 1 2 = {1} by decide]
        norm_num
      have ha2 : kingmanHorizonConst 2 = 1 := by
        unfold kingmanHorizonConst
        norm_num
      unfold kingmanDoublingCoal
      rw [hF2 t, hF2 (2 * t), ha2, mul_one]
      have h1 : Real.exp (-t) ≤ Real.exp (-t + 55 / 100) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (-(2 * t))]
    · have han_ge32 : (3 / 2 : ℝ) ≤ kingmanHorizonConst n := by
        unfold kingmanHorizonConst
        have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hhi : kingmanDoublingCoal n t ≤
          kingmanHorizonConst n * Real.exp (-t) + (54 / 10) * Real.exp (-3 * t) := by
        rw [hdiff_eq]
        have hpos2 : 0 ≤ kingmanHorizonConst n * Real.exp (-(2 * t)) :=
          mul_nonneg (by linarith) (Real.exp_pos _).le
        linarith [h1.2, h2.1]
      have he3 : Real.exp (-3 * t) = Real.exp (-t) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have he2_lt : Real.exp (-2 * t) ≤ 1 / (2.7182818283 : ℝ) ^ 2 := by
        have hle : Real.exp (-2 * t) ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have h2gt : (2.7182818283 : ℝ) ^ 2 < Real.exp 2 := by
          have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          rw [hpow]
          exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have hinv : Real.exp (-2 : ℝ) ≤ 1 / (2.7182818283 : ℝ) ^ 2 := by
          rw [Real.exp_neg]
          exact (inv_lt_of_inv_lt₀ (by norm_num) (by simpa using h2gt)).le
        exact hle.trans hinv
      have h055 : (1 : ℝ) + (54 / 10) * (2 / 3) * (1 / (2.7182818283 : ℝ) ^ 2) ≤
          Real.exp (55 / 100 : ℝ) := by
        have hlin : (1 : ℝ) + 55 / 100 ≤ Real.exp (55 / 100 : ℝ) := by
          linarith [Real.add_one_le_exp (55 / 100 : ℝ)]
        have hnum : (1 : ℝ) + (54 / 10) * (2 / 3) * (1 / (2.7182818283 : ℝ) ^ 2) ≤
            1 + 55 / 100 := by norm_num
        linarith
      have hfactor : Real.exp (-t + 55 / 100) * kingmanHorizonConst n =
          Real.exp (55 / 100 : ℝ) * (kingmanHorizonConst n * Real.exp (-t)) := by
        rw [Real.exp_add]
        ring
      rw [hfactor]
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have htail : (54 / 10 : ℝ) * Real.exp (-3 * t) ≤
          ((54 / 10) * (2 / 3) * (1 / (2.7182818283 : ℝ) ^ 2)) *
            (kingmanHorizonConst n * Real.exp (-t)) := by
        rw [he3]
        have h1 : (54 / 10 : ℝ) * (Real.exp (-t) * Real.exp (-2 * t)) ≤
            (54 / 10) * (Real.exp (-t) * (1 / (2.7182818283 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2_lt hexp_pos.le) (by norm_num)
        have h2 : (1 : ℝ) ≤ (2 / 3) * kingmanHorizonConst n := by linarith
        have h3 : (54 / 10 : ℝ) * (Real.exp (-t) * (1 / (2.7182818283 : ℝ) ^ 2)) ≤
            ((54 / 10) * (Real.exp (-t) * (1 / (2.7182818283 : ℝ) ^ 2))) *
              ((2 / 3) * kingmanHorizonConst n) :=
          le_mul_of_one_le_right (by positivity) h2
        linarith [h1.trans h3]
      have hmul := mul_le_mul_of_nonneg_right h055
        (mul_nonneg (by linarith : 0 ≤ kingmanHorizonConst n) hexp_pos.le)
      linarith

theorem kingmanDoublingCoal_strictAntiOn {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (kingmanDoublingCoal n) (Set.Ici (1 : ℝ)) := by
  have hd : ∀ t : ℝ, HasDerivAt (kingmanDoublingCoal n)
      (∑ j ∈ Finset.Icc 2 n,
        (2 * (j : ℝ) - 1) * kingmanFallingRatio n j * ((j : ℝ) * ((j : ℝ) - 1) / 2) *
          (-Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t)) +
            2 * Real.exp (-(2 * ((j : ℝ) * ((j : ℝ) - 1) / 2) * t)))) t := by
    intro t
    have hrepr : kingmanDoublingCoal n = fun s =>
        ∑ j ∈ Finset.Icc 2 n,
          (2 * (j : ℝ) - 1) * kingmanFallingRatio n j *
            (Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * s)) -
              Real.exp (-(2 * ((j : ℝ) * ((j : ℝ) - 1) / 2) * s))) := by
      funext s
      unfold kingmanDoublingCoal kingmanF
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h1_eq : (2 * ((1 : ℕ) : ℝ) - 1) * kingmanFallingRatio n 1 *
          Real.exp (-((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2) * s)) =
          (2 * ((1 : ℕ) : ℝ) - 1) * kingmanFallingRatio n 1 *
            Real.exp (-((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2) * (2 * s))) := by
        simp
      rw [h1_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have he : -(((j : ℝ) * ((j : ℝ) - 1) / 2) * (2 * s)) =
          -(2 * ((j : ℝ) * ((j : ℝ) - 1) / 2) * s) := by ring
      rw [he]
      ring
    rw [hrepr]
    refine HasDerivAt.fun_sum (u := Finset.Icc 2 n) fun j _ => ?_
    set c : ℝ := (j : ℝ) * ((j : ℝ) - 1) / 2
    have hd1 : HasDerivAt (fun s => Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
      have h := ((hasDerivAt_id t).const_mul (-c)).exp
      convert h using 1
      · funext s
        simp only [id_eq, neg_mul]
      · simp only [id_eq, neg_mul]
        ring
    have hd2 : HasDerivAt (fun s => Real.exp (-(2 * c * s)))
        (-(2 * c) * Real.exp (-(2 * c * t))) t := by
      have h := ((hasDerivAt_id t).const_mul (-(2 * c))).exp
      convert h using 1
      · funext s
        simp only [id_eq, neg_mul]
      · simp only [id_eq, neg_mul]
        ring
    have hsub := (hd1.sub hd2).const_mul ((2 * (j : ℝ) - 1) * kingmanFallingRatio n j)
    convert hsub using 1
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (fun t _ => (hd t).differentiableAt.continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(hd t).deriv]
  have hterm_neg : ∀ j ∈ Finset.Icc 2 n,
      (2 * (j : ℝ) - 1) * kingmanFallingRatio n j * ((j : ℝ) * ((j : ℝ) - 1) / 2) *
        (-Real.exp (-(((j : ℝ) * ((j : ℝ) - 1) / 2) * t)) +
          2 * Real.exp (-(2 * ((j : ℝ) * ((j : ℝ) - 1) / 2) * t))) < 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    set c : ℝ := (j : ℝ) * ((j : ℝ) - 1) / 2
    have hc1 : 1 ≤ c := by
      dsimp [c]
      nlinarith
    have hw_pos : 0 < (2 * (j : ℝ) - 1) * kingmanFallingRatio n j * c :=
      mul_pos (mul_pos (by linarith) (kingmanFallingRatio_mem_Ioc hj.2).1)
        (by linarith)
    have hfact : -Real.exp (-(c * t)) + 2 * Real.exp (-(2 * c * t)) =
        Real.exp (-(c * t)) * (2 * Real.exp (-(c * t)) - 1) := by
      have h2 : Real.exp (-(2 * c * t)) = Real.exp (-(c * t)) * Real.exp (-(c * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2]
      ring
    have hexp_lt : Real.exp (-(c * t)) < 1 / 2 := by
      have hct : (1 : ℝ) < c * t := by nlinarith [ht.out]
      have hle : Real.exp (-(c * t)) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hinv : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using he2)
      exact hle.trans hinv
    rw [hfact]
    exact mul_neg_of_pos_of_neg hw_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith))
  exact Finset.sum_neg (fun j hj => hterm_neg j hj) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

theorem unconditional_kingman_logarithmic_horizon {n : ℕ} (hn : 2 ≤ n) {M c : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hMc : 5 * c ≤ M) :
    ∃! t_plus : ℝ, 1 ≤ t_plus ∧ M * kingmanDoublingCoal n t_plus = c ∧
      |t_plus - Real.log (kingmanHorizonConst n * M / c)| ≤ 55 / 100 := by
  have han_ge1 : (1 : ℝ) ≤ kingmanHorizonConst n := by
    unfold kingmanHorizonConst
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcont : Continuous (fun t => M * kingmanDoublingCoal n t) := by
    unfold kingmanDoublingCoal kingmanF
    fun_prop
  have hat1 : c ≤ M * kingmanDoublingCoal n 1 := by
    have h1 := kingmanF_tail_bound hn (le_rfl : (1 : ℝ) ≤ 1)
    have h2 := kingmanF_tail_bound hn (show (1 : ℝ) ≤ 2 * 1 by norm_num)
    have hdiff_eq : kingmanDoublingCoal n 1 =
        (kingmanF n 1 - 1) - (kingmanF n (2 * 1) - 1) := by
      unfold kingmanDoublingCoal
      ring
    have he2 : Real.exp (-(2 * (1 : ℝ))) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he6 : Real.exp (-3 * (2 * (1 : ℝ))) = Real.exp (-1 : ℝ) * Real.exp (-5 : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hge_low : (1 - Real.exp (-1 : ℝ) - (54 / 10) * Real.exp (-5 : ℝ)) * Real.exp (-1 : ℝ) ≤
        kingmanDoublingCoal n 1 := by
      have ha_pos : 0 < kingmanHorizonConst n := by linarith
      have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
      have hfactor : kingmanHorizonConst n * Real.exp (-1 : ℝ) -
          (kingmanHorizonConst n * Real.exp (-(2 * (1 : ℝ))) +
            (54 / 10) * Real.exp (-3 * (2 * (1 : ℝ)))) ≤ kingmanDoublingCoal n 1 := by
        rw [hdiff_eq]
        linarith [h1.1, h2.2]
      rw [he2, he6] at hfactor
      have h1sub : (0 : ℝ) ≤ 1 - Real.exp (-1 : ℝ) := by
        have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      have hstep : (1 - Real.exp (-1 : ℝ)) * Real.exp (-1 : ℝ) ≤
          kingmanHorizonConst n * Real.exp (-1 : ℝ) -
            kingmanHorizonConst n * (Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ)) := by
        have h := mul_le_mul_of_nonneg_right han_ge1 (mul_nonneg h1sub hexp_pos.le)
        linarith
      linarith
    have hgt_fifth : (1 / 5 : ℝ) ≤
        (1 - Real.exp (-1 : ℝ) - (54 / 10) * Real.exp (-5 : ℝ)) * Real.exp (-1 : ℝ) := by
      have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have hm1_lt : Real.exp (-1 : ℝ) < 1 / 2.7182818283 := by
        rw [Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using he_gt)
      have hm1_gt : 1 / 2.7182818286 < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg]
        exact lt_inv_of_lt_inv₀ (Real.exp_pos 1) (by simpa using he_lt)
      have hm5_lt : Real.exp (-5 : ℝ) < 1 / (2.7182818283 : ℝ) ^ 5 := by
        have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        have hgt : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 := by
          rw [hpow]
          exact pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        rw [Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hgt)
      have hbr_gt : (0.59 : ℝ) < 1 - Real.exp (-1 : ℝ) - (54 / 10) * Real.exp (-5 : ℝ) := by
        have hnum : (0.59 : ℝ) <
            1 - 1 / 2.7182818283 - (54 / 10) * (1 / (2.7182818283 : ℝ) ^ 5) := by norm_num
        linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hgt_fifth.trans hge_low) hM.le
    linarith
  set T : ℝ := max 1 (Real.log (kingmanHorizonConst n * M / c) + 2)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hatT : M * kingmanDoublingCoal n T ≤ c := by
    have hhi := (kingmanDoublingCoal_envelope_055 hn hT1).2
    have hT2 : Real.log (kingmanHorizonConst n * M / c) + 2 ≤ T := le_max_right _ _
    have hexp_le : Real.exp (-T + 55 / 100) ≤
        Real.exp (-Real.log (kingmanHorizonConst n * M / c)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by linarith) hM) hc), inv_div] at hexp_le
    have h1 : kingmanDoublingCoal n T ≤
        (c / (kingmanHorizonConst n * M)) * kingmanHorizonConst n :=
      hhi.trans (mul_le_mul_of_nonneg_right hexp_le (by linarith))
    have h2 : (c / (kingmanHorizonConst n * M)) * kingmanHorizonConst n = c / M := by
      have ha : kingmanHorizonConst n ≠ 0 := by linarith
      field_simp [ha, hM.ne']
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hM.le
    rwa [mul_div_cancel₀ c hM.ne'] at h3
  have hivt := intermediate_value_Icc' hT1 hcont.continuousOn ⟨hatT, hat1⟩
  rcases hivt with ⟨t_plus, ht_mem, ht_eq⟩
  have hband : |t_plus - Real.log (kingmanHorizonConst n * M / c)| ≤ 55 / 100 := by
    have henv := kingmanDoublingCoal_envelope_055 hn ht_mem.1
    have hlo' : Real.exp (-t_plus - 0.55) * kingmanHorizonConst n ≤
        kingmanDoublingCoal n t_plus := by
      convert henv.1 using 2
      norm_num
    have hhi' : kingmanDoublingCoal n t_plus ≤
        Real.exp (-t_plus + 0.55) * kingmanHorizonConst n := by
      convert henv.2 using 2
      norm_num
    have hlog := demography_horizon_logarithmic hn hM hc (kingmanDoublingCoal n) ht_eq hlo' hhi'
    convert hlog using 1
    norm_num
  refine ⟨t_plus, ⟨ht_mem.1, ht_eq, hband⟩, ?_⟩
  intro y ⟨hy1, hy_eq, _⟩
  by_contra hne
  have hanti := kingmanDoublingCoal_strictAntiOn hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := hanti hy1 ht_mem.1 hlt
    nlinarith [mul_lt_mul_of_pos_left hstrict hM]
  · have hstrict := hanti ht_mem.1 hy1 hgt
    nlinarith [mul_lt_mul_of_pos_left hstrict hM]

theorem unconditional_kingman_horizon_unbounded {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (t_plus : ℝ → ℝ)
    (ht1 : ∀ᶠ M in atTop, 1 ≤ t_plus M)
    (heq : ∀ᶠ M in atTop, M * kingmanDoublingCoal n (t_plus M) = c) :
    Tendsto t_plus atTop atTop := by
  refine demography_horizon_unbounded hn hc (kingmanDoublingCoal n) t_plus ht1 heq fun t ht => ?_
  have henv := kingmanDoublingCoal_envelope_055 hn ht
  constructor
  · convert henv.1 using 2
    norm_num
  · convert henv.2 using 2
    norm_num

theorem exists_unbounded_kingman_horizon {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∃ t_plus : ℝ → ℝ,
      (∀ M, 5 * c ≤ M → 1 ≤ t_plus M ∧ M * kingmanDoublingCoal n (t_plus M) = c ∧
        |t_plus M - Real.log (kingmanHorizonConst n * M / c)| ≤ 55 / 100) ∧
      Tendsto t_plus atTop atTop := by
  let t_plus : ℝ → ℝ := fun M =>
    if h : 5 * c ≤ M then
      Classical.choose (unconditional_kingman_logarithmic_horizon hn (by linarith) hc h)
    else 1
  have hspec : ∀ M, 5 * c ≤ M → 1 ≤ t_plus M ∧ M * kingmanDoublingCoal n (t_plus M) = c ∧
      |t_plus M - Real.log (kingmanHorizonConst n * M / c)| ≤ 55 / 100 := by
    intro M hM
    dsimp only [t_plus]
    rw [dite_eq_left hM]
    exact (Classical.choose_spec
      (unconditional_kingman_logarithmic_horizon hn (by linarith) hc hM)).1
  refine ⟨t_plus, hspec, ?_⟩
  refine unconditional_kingman_horizon_unbounded hn hc t_plus ?_ ?_
  · exact eventually_atTop.mpr ⟨5 * c, fun M hM => (hspec M hM).1⟩
  · exact eventually_atTop.mpr ⟨5 * c, fun M hM => (hspec M hM).2.1⟩

end KingmanLogarithmicHorizon

end Rhone.Statistics.InformationLimits
