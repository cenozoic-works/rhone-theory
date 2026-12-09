/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Sampling the neutral-marker spectrum after a logistic sweep

Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Theorem 6.15, equation (6.41), gives the population intensity. Conditioning
on the frequency of each site gives a binomial sample count. Linearity for a
countable collection of sampled sites requires no independence between sites.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Rhone.Statistics.LogisticSweepSampling

/-- Escape probability in the specified logistic trajectory approximation. -/
def escape (ε r s : ℝ) : ℝ := 1 - ε ^ (r / s)

theorem escape_mem {ε r s : ℝ} (hε : ε ∈ Ioo 0 1) (hr : 0 < r) (hs : 0 < s) :
    escape ε r s ∈ Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.rpow_lt_one hε.1.le hε.2 (div_pos hr hs)),
    sub_lt_self _ (Real.rpow_pos_of_pos hε.1 _)⟩

/-- Both terms contribute on the overlap when the escape probability exceeds one half. -/
def density (c θ x : ℝ) : ℝ :=
  (Ioc 0 c).indicator (fun y => θ / y - θ / c) x +
    (Icc (1-c) 1).indicator (fun _ => θ / c) x

theorem measurable_density (c θ : ℝ) : Measurable (density c θ) :=
  ((measurable_const.div measurable_id).sub measurable_const).indicator measurableSet_Ioc |>.add
    (measurable_const.indicator measurableSet_Icc)

def intensity (c θ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun y => ENNReal.ofReal (density c θ y))

/-- The success probability of an independent draw at a site of frequency `x`. -/
def frequency (x : ℝ) : I := projIcc 0 1 zero_le_one x

theorem measurable_sampling (n : ℕ) : Measurable (fun x => binomial n (frequency x)) := by
  classical
  have hfreq : Measurable (fun x => (frequency x : ℝ)) :=
    continuous_subtype_val.measurable.comp
      (show Continuous frequency from
        continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hsums : (fun x => binomial n (frequency x) s) =
      fun x => ∑' k : ℕ, s.indicator (fun j => binomial n (frequency x) {j}) k := by
    funext x
    exact ((binomial n (frequency x)).tsum_indicator_apply_singleton s hs).symm
  rw [hsums]
  apply Measurable.tsum
  intro k
  by_cases hk : k ∈ s
  · simp only [indicator_of_mem hk, binomial_singleton]
    fun_prop (disch := assumption)
  · simp [indicator_of_notMem hk]

/-- Number of segregating sites scored in class `i` for an observed sample. -/
def siteCount {Ω : Type*} (active : ℕ → Set Ω) (copies : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, (copies j ⁻¹' {i} ∩ active j).indicator (1 : Ω → ℝ≥0∞) ω

/-- The binomially marked first moment measure gives the expected *actual* site count.
An active site's copy-number law is the mixture over its frequency subprobability.
This allows dependence between the frequencies and between the observed sites. -/
theorem expected_siteCount {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (active : ℕ → Set Ω) (copies : ℕ → Ω → ℕ) (ν : ℕ → Measure ℝ) (n i : ℕ)
    (ha : ∀ j, MeasurableSet (active j)) (hm : ∀ j, Measurable (copies j))
    (hmark : ∀ j, (P.restrict (active j)).map (copies j) =
      (ν j).bind (fun x => binomial n (frequency x))) :
    ∫⁻ ω, siteCount active copies i ω ∂P =
      ∫⁻ x, binomial n (frequency x) {i} ∂(Measure.sum ν) := by
  have hs (j : ℕ) : MeasurableSet (copies j ⁻¹' {i}) := hm j (measurableSet_singleton i)
  unfold siteCount
  rw [lintegral_tsum, lintegral_sum_measure]
  · apply tsum_congr
    intro j
    rw [lintegral_indicator_one ((hs j).inter (ha j)), ← Measure.restrict_apply (hs j),
      ← Measure.map_apply (hm j) (measurableSet_singleton i), hmark j,
      Measure.bind_apply (measurableSet_singleton i) (measurable_sampling n).aemeasurable]
  · intro j
    exact (measurable_const.indicator ((hs j).inter (ha j))).aemeasurable

/-- Finite-sample thinning of Durrett's intensity, in the nonnegative integral. -/
theorem logistic_sweep_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (active : ℕ → Set Ω) (copies : ℕ → Ω → ℕ) (ν : ℕ → Measure ℝ) (n i : ℕ)
    (ha : ∀ j, MeasurableSet (active j)) (hm : ∀ j, Measurable (copies j))
    (hmark : ∀ j, (P.restrict (active j)).map (copies j) =
      (ν j).bind (fun x => binomial n (frequency x))) (c θ : ℝ)
    (hpop : Measure.sum ν = intensity c θ) :
    ∫⁻ ω, siteCount active copies i ω ∂P = (n.choose i : ℝ≥0∞) *
      ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (density c θ x) *
        ENNReal.ofReal (x ^ i * (1-x) ^ (n-i)) := by
  have hsingleton : Measurable (fun x => binomial n (frequency x) {i}) :=
    (Measure.measurable_coe (measurableSet_singleton i)).comp (measurable_sampling n)
  have hweight : Measurable (fun x : ℝ => ENNReal.ofReal (density c θ x) *
      ENNReal.ofReal (x ^ i * (1-x) ^ (n-i))) :=
    (measurable_density c θ).ennreal_ofReal.mul (by fun_prop)
  rw [expected_siteCount P active copies ν n i ha hm hmark, hpop, intensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density c θ).ennreal_ofReal
      hsingleton,
    ← lintegral_const_mul _ hweight]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hfreq : (frequency x : ℝ) = x := by
    simp [frequency,
      projIcc_of_mem (zero_le_one : (0:ℝ) ≤ 1) (show x ∈ Icc 0 1 from ⟨hx.1.le, hx.2⟩)]
  simp only [Pi.mul_apply, binomial_singleton, hfreq, mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ac_rfl

/-- The zero-frequency singularity is integrable after sampling a segregating class. -/
theorem weighted_bounds {c θ x : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ) (hx : x ∈ Ioc 0 1)
    (n i : ℕ) (hi : 0 < i) :
    0 ≤ density c θ x * (x ^ i * (1-x) ^ (n-i)) ∧
      density c θ x * (x ^ i * (1-x) ^ (n-i)) ≤ θ + θ/c := by
  have hθx := div_nonneg hθ hx.1.le
  have hθc := div_nonneg hθ hc.le
  have low : 0 ≤ (Ioc 0 c).indicator (fun y => θ/y - θ/c) x ∧
      (Ioc 0 c).indicator (fun y => θ/y - θ/c) x ≤ θ/x := by
    by_cases hxc : x ∈ Ioc 0 c
    · rw [indicator_of_mem hxc]
      exact ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left hθ hx.1 hxc.2), sub_le_self _ hθc⟩
    · simp [indicator_of_notMem hxc, hθx]
  have high : 0 ≤ (Icc (1-c) 1).indicator (fun _ => θ/c) x ∧
      (Icc (1-c) 1).indicator (fun _ => θ/c) x ≤ θ/c := by
    by_cases hxc : x ∈ Icc (1-c) 1 <;> simp [hxc, hθc]
  have hd : 0 ≤ density c θ x := add_nonneg low.1 high.1
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  have hk := pow_nonneg hx' (n-i)
  have hxpow := pow_nonneg hx.1.le i
  have hw := mul_nonneg hxpow hk
  have hwx : x ^ i * (1-x) ^ (n-i) ≤ x := calc
    _ ≤ x ^ i := mul_le_of_le_one_right hxpow
      (pow_le_one₀ hx' (sub_le_self _ hx.1.le) (n := n-i))
    _ ≤ x := pow_le_of_le_one hx.1.le hx.2 hi.ne'
  refine ⟨mul_nonneg hd hw, ?_⟩
  calc
    _ ≤ (θ/x + θ/c) * x := mul_le_mul (add_le_add low.2 high.2) hwx hw (add_nonneg hθx hθc)
    _ = θ + (θ/c) * x := by rw [add_mul, div_mul_cancel₀ _ hx.1.ne']
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right hθc hx.2) _

/-- Original segregating-class expectation as a finite real integral, for all legal
trajectory parameters and all sample sizes and frequency classes. -/
theorem expected_logistic_sweep_spectrum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (active : ℕ → Set Ω) (copies : ℕ → Ω → ℕ) (ν : ℕ → Measure ℝ)
    {n i : ℕ} (hi : 0 < i) (_hin : i < n)
    (ha : ∀ j, MeasurableSet (active j)) (hm : ∀ j, Measurable (copies j))
    (hmark : ∀ j, (P.restrict (active j)).map (copies j) =
      (ν j).bind (fun x => binomial n (frequency x)))
    {ε r s θ : ℝ} (hε : ε ∈ Ioo 0 1) (hr : 0 < r) (hs : 0 < s) (hθ : 0 ≤ θ)
    (hpop : Measure.sum ν = intensity (escape ε r s) θ) :
    Integrable (fun ω => (siteCount active copies i ω).toReal) P ∧
    (∫ ω, (siteCount active copies i ω).toReal ∂P) =
      (n.choose i : ℝ) * ∫ x in Ioc (0 : ℝ) 1,
        (x ^ i * (1-x) ^ (n-i)) * density (escape ε r s) θ x := by
  let c := escape ε r s
  have hc : 0 < c := (escape_mem hε hr hs).1
  have hmem : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc 0 1)), x ∈ Ioc 0 1 :=
    ae_restrict_mem measurableSet_Ioc
  let f := fun x : ℝ => density c θ x * (x ^ i * (1-x) ^ (n-i))
  have hf : Measurable f := (measurable_density c θ).mul (by fun_prop)
  have bounds := hmem.mono (fun x hx => weighted_bounds hc hθ hx n i hi)
  have hfint : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrable_of_le_of_le hf.aestronglyMeasurable (bounds.mono fun _ h => h.1)
      (bounds.mono fun _ h => h.2) (integrable_const 0) (integrable_const (θ + θ/c))
  have hnonneg : 0 ≤ᵐ[(volume.restrict (Ioc (0 : ℝ) 1))] f := bounds.mono fun _ h => h.1
  have hclass : Measurable (siteCount active copies i) :=
    Measurable.tsum fun j => measurable_const.indicator
      ((hm j (measurableSet_singleton i)).inter (ha j))
  have hlin := logistic_sweep_sample P active copies ν n i ha hm hmark c θ hpop
  have hprod : (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (density c θ x) *
      ENNReal.ofReal (x ^ i * (1-x) ^ (n-i))) =
      ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 1, f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfint hnonneg]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hw : 0 ≤ x ^ i * (1-x) ^ (n-i) :=
      mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    simp only [f, ENNReal.ofReal_mul' hw]
  rw [hprod] at hlin
  have hfinite : (∫⁻ ω, siteCount active copies i ω ∂P) ≠ ⊤ := by
    rw [hlin]
    finiteness
  refine ⟨integrable_toReal_of_lintegral_ne_top hclass.aemeasurable hfinite, ?_⟩
  rw [integral_toReal hclass.aemeasurable (ae_lt_top hclass hfinite), hlin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]
  simp only [f, c, mul_comm (density _ _ _)]

end Rhone.Statistics.LogisticSweepSampling
