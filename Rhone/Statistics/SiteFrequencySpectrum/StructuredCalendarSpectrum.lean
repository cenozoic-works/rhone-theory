/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.StructuredCalendarReward

/-! # Calendar and operational mutation clocks for marked structured spectra -/

@[expose] public section

namespace Rhone.Statistics.StructuredCalendarSpectrum

open Coalescent.Structured MarkovChain StructuredMarkedSpectrum
open MeasureTheory ProbabilityTheory Rhone.Probability Finset Set
open scoped NNReal ENNReal Matrix

variable {n d : ℕ}

noncomputable def cladeRate (B : Finset (Fin n)) (x : State n d) : ℝ≥0∞ :=
  if x ∈ single n d then 0 else ENNReal.ofReal (branchReward B x)

noncomputable def clockBinRate (i : ℕ) (x : State n d) : ℝ≥0∞ :=
  if x ∈ single n d then 0 else ENNReal.ofReal (binReward i x)

theorem cladeRates_sum (i : ℕ) (x : State n d) :
    (∑ B : Finset (Fin n), ENNReal.ofReal (binWeight i B) * cladeRate B x) =
      clockBinRate i x := by
  by_cases hx : x ∈ single n d
  · simp [cladeRate, hx, clockBinRate]
  · simp only [cladeRate, hx, ite_false, clockBinRate]
    simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg i _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ =>
      mul_nonneg (binWeight_nonneg i B) (branchReward_nonneg B x)), binReward_eq_sum]
    rfl

variable (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
variable (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a)

noncomputable def calendarExposure (clock : ℝ → ℝ≥0) (p : History n d)
    (B : Finset (Fin n)) : ℝ≥0∞ :=
  (genealogy M c hM hc n).timeChangedCost clock (cladeRate B) p

noncomputable def calendarBinExposure (clock : ℝ → ℝ≥0) (p : History n d) (i : ℕ) : ℝ≥0∞ :=
  (genealogy M c hM hc n).timeChangedCost clock (clockBinRate i) p

private theorem measurable_clocked_reward (clock : ℝ → ℝ≥0) (hclock : Measurable clock)
    (r : State n d → ℝ≥0∞) :
    Measurable (fun z : History n d × ℝ =>
      r ((genealogy M c hM hc n).observedState (clock z.2 : ℝ) z.1)) :=
  (Measurable.of_discrete : Measurable r).comp ((genealogy M c hM hc n).measurable_observedState.comp
    ((NNReal.continuous_coe.measurable.comp (hclock.comp measurable_snd)).prodMk measurable_fst))

theorem measurable_calendarExposure (clock : ℝ → ℝ≥0) (hclock : Measurable clock)
    (B : Finset (Fin n)) : Measurable (fun p : History n d => calendarExposure M c hM hc clock p B) :=
  (measurable_clocked_reward M c hM hc clock hclock (cladeRate B)).lintegral_prod_right'

theorem measurable_calendarBinExposure (clock : ℝ → ℝ≥0) (hclock : Measurable clock)
    (i : ℕ) : Measurable (fun p : History n d => calendarBinExposure M c hM hc clock p i) :=
  (measurable_clocked_reward M c hM hc clock hclock (clockBinRate i)).lintegral_prod_right'

noncomputable def calendarMutationKernel (clock : ℝ → ℝ≥0) (hclock : Measurable clock)
    (θ : ℝ≥0) : Kernel (History n d) (Finset (Fin n) → ℕ) :=
  (finitePoissonCountKernel (ι := Finset (Fin n)) (θ / 2)).comap _
    (measurable_pi_iff.mpr fun B =>
      (measurable_calendarExposure M c hM hc clock hclock B).ennreal_toReal)

instance (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (θ : ℝ≥0) :
    IsMarkovKernel (calendarMutationKernel M c hM hc (n := n) clock hclock θ) := by
  unfold calendarMutationKernel
  infer_instance

noncomputable def calendarMarkedLaw (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    (hclock : Measurable clock) (θ : ℝ≥0) : Measure (Observation n d) :=
  (genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) ⊗ₘ calendarMutationKernel M c hM hc clock hclock θ

theorem calendarExposure_finite (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (hclock : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (B : Finset (Fin n)) :
    (∫⁻ p, calendarExposure M c hM hc clock p B
      ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)) < ⊤ := by
  apply (genealogy M c hM hc n).lintegral_timeChangedCost_lt_top
    (closed_single M c hM hc n) (reaches M c hM hc n) (rate_ne_zero M c hM hc)
    (sampleStart deme) clock hδ hclock (cladeRate B)
    (fun y hy => by simp [cladeRate, hy]) 1
  · intro y
    unfold cladeRate branchReward
    split_ifs <;> simp
  · simp

theorem calendar_binExposure_sum (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (i : ℕ)
    (p : History n d) :
    (∑ B : Finset (Fin n), ENNReal.ofReal (binWeight i B) * calendarExposure M c hM hc clock p B) =
      calendarBinExposure M c hM hc clock p i := by
  have hm (B : Finset (Fin n)) : Measurable (fun t : ℝ =>
      cladeRate B ((genealogy M c hM hc n).observedState (clock t : ℝ) p)) :=
    (measurable_clocked_reward M c hM hc clock hclock (cladeRate B)).comp
      (measurable_const.prodMk measurable_id)
  unfold calendarExposure calendarBinExposure RateChain.timeChangedCost
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_finsetSum]
  · exact lintegral_congr fun t => cladeRates_sum i _
  · exact fun B _ => measurable_const.mul (hm B)

theorem calendarBinExposure_finite (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (i : ℕ) :
    (∫⁻ p, calendarBinExposure M c hM hc clock p i
      ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)) < ⊤ := by
  simp_rw [← calendar_binExposure_sum M c hM hc clock hclock i]
  rw [lintegral_finsetSum]
  · simp_rw [lintegral_const_mul _ (measurable_calendarExposure M c hM hc clock hclock _)]
    apply ENNReal.sum_lt_top.2
    intro B _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (calendarExposure_finite M c hM hc deme clock hδ hLower B)
  · intro B _
    exact measurable_const.mul (measurable_calendarExposure M c hM hc clock hclock B)

theorem calendarBinExposure_mean (hn : 2 ≤ n) (deme : Fin n → Fin d)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (i : ℕ) :
    let R := genealogy M c hM hc n
    let A := single n d
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient hn deme⟩
    (∫⁻ p, calendarBinExposure M c hM hc clock p i ∂R.jumpHoldLaw x) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient A,
        ENNReal.ofReal (binReward i y.val) *
          ENNReal.ofReal (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator A) x y) := by
  have hr (y : FinChain.Transient (single n d)) :
      clockBinRate i y.val = ENNReal.ofReal (binReward i y.val) := by
    simp [clockBinRate, y.property]
  have h := (genealogy M c hM hc n).lintegral_timeChangedCost_active
    (closed_single M c hM hc n) ⟨sampleStart deme, start_transient hn deme⟩
    clock hclock (clockBinRate i) (fun y hy => by simp [clockBinRate, hy])
  simpa only [calendarBinExposure, hr] using h

theorem calendar_marked_mean (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n d, spectrumCount i z.2
      ∂calendarMarkedLaw M c hM hc deme clock hclock θ) =
      (θ : ℝ) / 2 *
        (∫⁻ p, calendarBinExposure M c hM hc clock p i
          ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)).toReal := by
  classical
  let R := genealogy M c hM hc n
  let μ := R.jumpHoldLaw (sampleStart deme)
  let K := calendarMutationKernel M c hM hc (n := n) clock hclock θ
  let T := fun p : History n d => calendarBinExposure M c hM hc clock p i
  have hT : Measurable T := measurable_calendarBinExposure M c hM hc clock hclock i
  have hfinT : (∫⁻ p, T p ∂μ) ≠ ⊤ :=
    (calendarBinExposure_finite M c hM hc deme clock hclock hδ hLower i).ne
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable hfinT
  have hfin : ∀ᵐ p ∂μ, ∀ B : Finset (Fin n), calendarExposure M c hM hc clock p B < ⊤ := by
    rw [ae_all_iff]
    intro B
    exact ae_lt_top (measurable_calendarExposure M c hM hc clock hclock B)
      (calendarExposure_finite M c hM hc deme clock hδ hLower B).ne
  let rates (p : History n d) (B : Finset (Fin n)) :=
    θ / 2 * Real.toNNReal (calendarExposure M c hM hc clock p B).toReal
  have hk (p : History n d) : K p = Measure.pi (fun B => poissonMeasure (rates p B)) := rfl
  have hmean : (fun p => ∫ marks, spectrumCount i marks ∂K p) =ᵐ[μ]
      (fun p => ((θ : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold spectrumCount
    rw [pi_poisson_integral_weighted_count]
    have hr (B : Finset (Fin n)) : (rates p B : ℝ) =
        ((θ : ℝ) / 2) * (calendarExposure M c hM hc clock p B).toReal := by
      dsimp only [rates]
      rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    simp_rw [hr, show ∀ B : Finset (Fin n),
      binWeight i B * ((θ : ℝ) / 2 * (calendarExposure M c hM hc clock p B).toReal) =
        ((θ : ℝ) / 2) * (binWeight i B * (calendarExposure M c hM hc clock p B).toReal) by
          intro B; ring]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (calendar_binExposure_sum M c hM hc clock hclock i p)
    rw [ENNReal.toReal_sum (fun B _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp B).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg i _)] at h
    exact h
  have hobs : Measurable (fun z : Observation n d => spectrumCount i z.2) :=
    (Measurable.of_discrete (f := spectrumCount i)).comp measurable_snd
  have hi : Integrable (fun z : Observation n d => spectrumCount i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (rates p) (binWeight i)
    · have hn' (marks : Finset (Fin n) → ℕ) : 0 ≤ spectrumCount i marks :=
        sum_nonneg fun B _ => mul_nonneg (binWeight_nonneg i B) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn' _)]
      exact (hiT.const_mul ((θ : ℝ) / 2)).congr hmean.symm
  change (∫ z : Observation n d, spectrumCount i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT hfinT)]

theorem mean_calendar_spectrum (hn : 2 ≤ n) (deme : Fin n → Fin d)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (θ : ℝ≥0) (i : ℕ) :
    let R := genealogy M c hM hc n
    let A := single n d
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient hn deme⟩
    (∫ z : Observation n d, spectrumCount i z.2
      ∂calendarMarkedLaw M c hM hc deme clock hclock θ) =
      (θ : ℝ) / 2 * (∫⁻ t in Ioi 0, ∑ y : FinChain.Transient A,
        ENNReal.ofReal (binReward i y.val) *
          ENNReal.ofReal (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator A) x y)).toReal := by
  dsimp only
  rw [calendar_marked_mean M c hM hc deme clock hclock hδ hLower,
    calendarBinExposure_mean M c hM hc hn deme clock hclock]

theorem mean_operational_spectrum (hn : 2 ≤ n) (deme : Fin n → Fin d) (θ : ℝ≥0) (i : ℕ) :
    let R := genealogy M c hM hc n
    let A := single n d
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient hn deme⟩
    (∫ z : Observation n d, spectrumCount i z.2 ∂markedLaw M c hM hc deme θ) =
      (θ : ℝ) / 2 * ((-R.transientGenerator A)⁻¹ *ᵥ
        fun y : FinChain.Transient A => binReward i y.val) x :=
  mean_spectrum M c hM hc hn deme θ i

end Rhone.Statistics.StructuredCalendarSpectrum
