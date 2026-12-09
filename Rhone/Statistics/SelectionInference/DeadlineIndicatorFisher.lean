/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformationExamples/Bernoulli.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_bernoulli_example_8de630ab33b1
  declarations: deadlineIndicatorInformation_eq <- bernoulli_fisherScore_zero
  changes: Adapt only the finite Boolean-sum expansion proof component to an exponential
    deadline family; the probability law, comparison, and limit are new.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module
public import Rhone.Statistics.SelectionInference.CensoredHoldingFisher
public import Rhone.Probability.FiniteDivergence.BinaryTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Instances.NNReal.Lemmas
/-! # Fisher information in a first-jump deadline indicator -/

@[expose] public section
namespace Rhone.Statistics.DeadlineIndicatorFisher
open MeasureTheory ProbabilityTheory Rhone.Probability.FiniteDivergence
open Rhone.Statistics.CensoredHoldingFisher
open scoped BigOperators NNReal

noncomputable def deadlineIndicatorLaw (rate H : ℝ≥0) : FiniteLaw Bool :=
  bernoulli (1 - Real.exp (-((rate : ℝ) * (H : ℝ))))
    (sub_nonneg.2 (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg rate.coe_nonneg H.coe_nonneg))))
    (sub_le_self 1 (Real.exp_nonneg _))

noncomputable def deadlineIndicatorScore (rate dr H : ℝ) (b : Bool) : ℝ :=
  if b then dr * H * Real.exp (-(rate * H)) / (1 - Real.exp (-(rate * H))) else -dr * H

noncomputable def deadlineIndicatorInformation (rate : ℝ → ℝ≥0) (θ : ℝ) (H : ℝ≥0) : ℝ :=
  Rhone.Probability.Fisher.fisherScore
    (fun s b => (deadlineIndicatorLaw (rate s) H).mass b) θ

theorem hasDerivAt_deadlineIndicatorMass
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ) (H : ℝ≥0) (b : Bool) :
    HasDerivAt (fun s => (deadlineIndicatorLaw (rate s) H).mass b)
      (if b then dr * (H : ℝ) * Real.exp (-((rate θ : ℝ) * (H : ℝ)))
        else -dr * (H : ℝ) * Real.exp (-((rate θ : ℝ) * (H : ℝ)))) θ := by
  have he := ((hd.mul_const (H : ℝ)).neg).exp
  cases b
  · simpa [deadlineIndicatorLaw, bernoulli, mul_comm, mul_left_comm, mul_assoc] using! he
  · simpa [deadlineIndicatorLaw, bernoulli, mul_comm, mul_left_comm, mul_assoc] using!
      (hasDerivAt_const θ (1 : ℝ)).sub he

theorem hasDerivAt_deadlineIndicatorLogMass
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ)
    {H : ℝ≥0} (hH : 0 < H) (b : Bool) :
    HasDerivAt (fun s => Real.log ((deadlineIndicatorLaw (rate s) H).mass b))
      (deadlineIndicatorScore (rate θ : ℝ) dr (H : ℝ) b) θ := by
  have hx : 0 < (rate θ : ℝ) * (H : ℝ) := mul_pos hr (by exact_mod_cast hH)
  have hp : 0 < 1 - Real.exp (-((rate θ : ℝ) * (H : ℝ))) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hx))
  cases b
  · have hlog := (hasDerivAt_deadlineIndicatorMass hd H false).log (by
      simp [deadlineIndicatorLaw, bernoulli])
    convert! hlog using 1
    dsimp [deadlineIndicatorLaw, bernoulli, deadlineIndicatorScore]
    rw [sub_sub_cancel]
    field_simp
  · exact (hasDerivAt_deadlineIndicatorMass hd H true).log (by
      simpa [deadlineIndicatorLaw, bernoulli] using hp.ne')

theorem deadlineIndicatorInformation_eq
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ) (H : ℝ≥0) :
    deadlineIndicatorInformation rate θ H =
      (dr * (H : ℝ)) ^ 2 * Real.exp (-((rate θ : ℝ) * (H : ℝ))) /
        (1 - Real.exp (-((rate θ : ℝ) * (H : ℝ)))) := by
  by_cases hH : H = 0
  · subst H
    simp [deadlineIndicatorInformation, deadlineIndicatorLaw, bernoulli,
      Rhone.Probability.Fisher.fisherScore]
  have hx : 0 < (rate θ : ℝ) * (H : ℝ) :=
    mul_pos hr (by exact_mod_cast (pos_iff_ne_zero.2 hH : 0 < H))
  have he : 1 - Real.exp (-((rate θ : ℝ) * (H : ℝ))) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hx))).ne'
  unfold deadlineIndicatorInformation Rhone.Probability.Fisher.fisherScore
  rw [Fintype.sum_bool, (hasDerivAt_deadlineIndicatorMass hd H false).deriv,
    (hasDerivAt_deadlineIndicatorMass hd H true).deriv]
  simp only [Bool.false_eq_true, ite_false, ite_true, deadlineIndicatorLaw, bernoulli,
    sub_sub_cancel]
  set E := Real.exp (-((rate θ : ℝ) * (H : ℝ))) with hE
  have hEne : E ≠ 0 := Real.exp_ne_zero _
  have hden : 1 - E ≠ 0 := he
  field_simp [hden, hEne]
  ring

theorem deadlineIndicatorInformation_zero
    (rate : ℝ → ℝ≥0) (θ : ℝ) :
    deadlineIndicatorInformation rate θ 0 = 0 := by
  simp [deadlineIndicatorInformation, deadlineIndicatorLaw, bernoulli,
    Rhone.Probability.Fisher.fisherScore]

theorem deadlineIndicatorInformation_lt_censored
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ)
    {H : ℝ≥0} (hH : 0 < H) (hdr : dr ≠ 0) :
    deadlineIndicatorInformation rate θ H <
      censoredClockInformation (fun s => (rate s : ℝ)) θ (H : ℝ) := by
  let x : ℝ := (rate θ : ℝ) * (H : ℝ)
  have hx : 0 < x := mul_pos hr (by exact_mod_cast hH)
  have hs : x / 2 < Real.sinh (x / 2) := Real.self_lt_sinh_iff.2 (half_pos hx)
  have hsq : x ^ 2 < (2 * Real.sinh (x / 2)) ^ 2 := by nlinarith
  have huv : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hv : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hi : (2 * Real.sinh (x / 2)) ^ 2 * Real.exp (-x) =
      (1 - Real.exp (-x)) ^ 2 := by
    rw [← hv, Real.sinh_eq]
    calc
      (2 * ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2)) ^ 2 *
          Real.exp (-(x / 2)) ^ 2 =
          ((Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (-(x / 2))) ^ 2 := by ring
      _ = (1 - Real.exp (-(x / 2)) ^ 2) ^ 2 := by
        rw [sub_mul, huv]
        ring
  have hgap : x ^ 2 * Real.exp (-x) < (1 - Real.exp (-x)) ^ 2 := by
    simpa only [hi] using mul_lt_mul_of_pos_right hsq (Real.exp_pos (-x))
  have hp : 0 < 1 - Real.exp (-x) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hx))
  have hg : 0 < (dr / (rate θ : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hdr hr.ne')
  have hfactor : (dr * (H : ℝ)) ^ 2 = (dr / (rate θ : ℝ)) ^ 2 * x ^ 2 := by
    dsimp [x]
    field_simp [hr.ne']
  rw [deadlineIndicatorInformation_eq hr hd H,
    censoredClockInformation_eq hr hd H.coe_nonneg, hfactor]
  change (dr / (rate θ : ℝ)) ^ 2 * x ^ 2 * Real.exp (-x) / (1 - Real.exp (-x)) <
    (dr / (rate θ : ℝ)) ^ 2 * (1 - Real.exp (-x))
  apply (div_lt_iff₀ hp).2
  nlinarith [mul_lt_mul_of_pos_left hgap hg]

theorem deadlineIndicatorInformation_le_censored
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ) (H : ℝ≥0) :
    deadlineIndicatorInformation rate θ H ≤
      censoredClockInformation (fun s => (rate s : ℝ)) θ (H : ℝ) := by
  by_cases hH : H = 0
  · subst H
    rw [deadlineIndicatorInformation_zero, NNReal.coe_zero, censoredClockInformation_zero]
  by_cases hdr : dr = 0
  · rw [deadlineIndicatorInformation_eq hr hd H, censoredClockInformation_eq hr hd H.coe_nonneg]
    simp [hdr]
  exact (deadlineIndicatorInformation_lt_censored hr hd (pos_iff_ne_zero.2 hH) hdr).le

theorem deadlineIndicatorInformation_eq_censored_iff
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ) (H : ℝ≥0) :
    deadlineIndicatorInformation rate θ H =
      censoredClockInformation (fun s => (rate s : ℝ)) θ (H : ℝ) ↔ H = 0 ∨ dr = 0 := by
  constructor
  · intro he
    by_contra hn
    have hH : H ≠ 0 := fun h => hn (Or.inl h)
    have hdr : dr ≠ 0 := fun h => hn (Or.inr h)
    exact (ne_of_lt (deadlineIndicatorInformation_lt_censored hr hd
      (pos_iff_ne_zero.2 hH) hdr)) he
  · rintro (rfl | hdr)
    · rw [deadlineIndicatorInformation_zero, NNReal.coe_zero, censoredClockInformation_zero]
    · rw [deadlineIndicatorInformation_eq hr hd H, censoredClockInformation_eq hr hd H.coe_nonneg]
      simp [hdr]

theorem tendsto_deadlineIndicatorInformation
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ) :
    Filter.Tendsto (fun H : ℝ≥0 => deadlineIndicatorInformation rate θ H)
      Filter.atTop (nhds 0) := by
  have hH : Filter.Tendsto (fun H : ℝ≥0 => (H : ℝ)) Filter.atTop Filter.atTop :=
    NNReal.tendsto_coe_atTop.2 Filter.tendsto_id
  have hx := hH.const_mul_atTop hr
  have he : Filter.Tendsto (fun H : ℝ≥0 =>
      Real.exp (-((rate θ : ℝ) * (H : ℝ)))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hx)
  have hn := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx
  have hdnom := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hl := (hn.div hdnom (by norm_num)).const_mul ((dr / (rate θ : ℝ)) ^ 2)
  have hlim : Filter.Tendsto (fun H : ℝ≥0 => (dr / (rate θ : ℝ)) ^ 2 *
      (((rate θ : ℝ) * (H : ℝ)) ^ 2 * Real.exp (-((rate θ : ℝ) * (H : ℝ))) /
        (1 - Real.exp (-((rate θ : ℝ) * (H : ℝ)))))) Filter.atTop (nhds 0) := by
    simpa using hl
  apply hlim.congr'
  exact Filter.Eventually.of_forall fun H => by
    dsimp only
    rw [deadlineIndicatorInformation_eq hr hd H]
    have hfactor : (dr * (H : ℝ)) ^ 2 =
        (dr / (rate θ : ℝ)) ^ 2 * ((rate θ : ℝ) * (H : ℝ)) ^ 2 := by
      field_simp [hr.ne']
    rw [hfactor]
    ring

end Rhone.Statistics.DeadlineIndicatorFisher
