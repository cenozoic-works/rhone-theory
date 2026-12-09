/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.VariableSizeTreeMoments
public import Rhone.Statistics.SiteFrequencySpectrum.BolthausenSznitmanSpectrum

/-! # Calendar Poisson marking for finite labelled partition genealogies -/

@[expose] public section

namespace Rhone.Statistics.CalendarPartitionSpectrum

open MeasureTheory ProbabilityTheory Coalescent Coalescent.ExchangeablePartition
open Rhone.MarkovChain Rhone.Probability Finset
open MarkedPartitionPairwise BolthausenSznitmanSpectrum PartitionPairExposure
open scoped ENNReal NNReal

attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

def calendarLiveReward {n : ℕ} (π : Parts n) : ℝ≥0∞ :=
  if π = ⊤ then 0 else 1

noncomputable def calendarBranchReward {n : ℕ} (B : Branch n) (π : Parts n) : ℝ≥0∞ :=
  if π = ⊤ then 0 else ENNReal.ofReal (branchCost B π)

theorem calendarBranchReward_le_live {n : ℕ} (B : Branch n) (π : Parts n) :
    calendarBranchReward B π ≤ calendarLiveReward π := by
  by_cases ht : π = ⊤
  · simp [calendarBranchReward, calendarLiveReward, ht]
  · by_cases hB : B ∈ π.parts
    · simp [calendarBranchReward, calendarLiveReward, branchCost, ht, hB]
    · simp [calendarBranchReward, calendarLiveReward, branchCost, ht, hB]

noncomputable def calendarBinReward {n : ℕ} (i : ℕ) (π : Parts n) : ℝ≥0∞ :=
  ∑ B : Branch n, ENNReal.ofReal (binWeight i B) * calendarBranchReward B π

theorem calendarBinReward_eq_card {n : ℕ} (i : ℕ) (π : Parts n) :
    calendarBinReward i π =
      if π = ⊤ then 0 else ((π.parts.filter fun B => B.card = i).card : ℝ≥0∞) := by
  classical
  by_cases ht : π = ⊤
  · simp [calendarBinReward, calendarBranchReward, ht]
  · simp only [calendarBinReward, calendarBranchReward, ht, ite_false]
    simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg i _)]
    have hnonneg (B : Branch n) :
        0 ≤ binWeight i B * branchCost B π :=
      mul_nonneg (binWeight_nonneg i B) (by unfold branchCost; split_ifs <;> norm_num)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ => hnonneg B)]
    change ENNReal.ofReal (binReward i π) = _
    rw [binReward_eq_card, ENNReal.ofReal_natCast]

noncomputable def calendarBranchExposure {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (p : History n) (B : Branch n) : ℝ≥0∞ :=
  R.timeChangedCost clock (calendarBranchReward B) p

private theorem measurable_calendarCost {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) (r : Parts n → ℝ≥0∞) :
    Measurable (R.timeChangedCost clock r) := by
  have hm : Measurable (fun z : History n × ℝ =>
      r (R.observedState (clock z.2 : ℝ) z.1)) :=
    (Measurable.of_discrete : Measurable r).comp (R.measurable_observedState.comp
      ((NNReal.continuous_coe.measurable.comp (hc.comp measurable_snd)).prodMk measurable_fst))
  exact hm.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))

theorem measurable_calendarBranchExposure {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    Measurable (fun p : History n => fun B : Branch n => (calendarBranchExposure R clock p B).toReal) :=
  measurable_pi_iff.mpr fun B => (measurable_calendarCost R clock hc (calendarBranchReward B)).ennreal_toReal

noncomputable def calendarBranchMarkKernel {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) (θ : ℝ≥0) : Kernel (History n) (Branch n → ℕ) :=
  (finitePoissonCountKernel (ι := Branch n) (θ / 2)).comap _
    (measurable_calendarBranchExposure R clock hc)

instance {n : ℕ} (R : RateChain (Parts n)) (clock : ℝ → ℝ≥0) (hc : Measurable clock) (θ : ℝ≥0) :
    IsMarkovKernel (calendarBranchMarkKernel R clock hc θ) := by
  unfold calendarBranchMarkKernel
  infer_instance

noncomputable def calendarMarkedLaw {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) (θ : ℝ≥0) : Measure (Observation n) :=
  R.jumpHoldLaw ⊥ ⊗ₘ calendarBranchMarkKernel R clock hc θ

theorem timeChangedCost_calendarBinReward {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) (p : History n) (i : ℕ) :
    R.timeChangedCost clock (calendarBinReward i) p =
      ∑ B : Branch n, ENNReal.ofReal (binWeight i B) * calendarBranchExposure R clock p B := by
  classical
  unfold RateChain.timeChangedCost calendarBinReward calendarBranchExposure
  have hmeas (B : Branch n) :
      Measurable (fun t : ℝ => calendarBranchReward B (R.observedState (clock t : ℝ) p)) :=
    (Measurable.of_discrete : Measurable (calendarBranchReward B)).comp
      (R.measurable_observedState.comp ((NNReal.continuous_coe.measurable.comp hc).prodMk measurable_const))
  let f (B : Branch n) (t : ℝ) :=
    ENNReal.ofReal (binWeight i B) * calendarBranchReward B (R.observedState (clock t : ℝ) p)
  calc
    _ = ∑ B : Branch n, ∫⁻ t in Set.Ioi 0, f B t := by
      exact lintegral_finsetSum (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (univ : Finset (Branch n)) (f := f) (fun B _ => measurable_const.mul (hmeas B))
    _ = _ := by
      refine sum_congr rfl fun B _ => ?_
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Source: spence_kamm_song2016, Thm. 2.1, pp. 3–4. -/
theorem calendar_marked_spectrum_mean {n : ℕ} (R : RateChain (Parts n))
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) (θ : ℝ≥0) (i : ℕ)
    (hLive : (∫⁻ p, R.timeChangedCost clock calendarLiveReward p ∂R.jumpHoldLaw ⊥) < ⊤) :
    (∫ z : Observation n, spectrumCount i z.2 ∂calendarMarkedLaw R clock hc θ) =
      (θ : ℝ) / 2 *
        (∫⁻ t in Set.Ioi 0, ∑ π : Parts n, calendarBinReward i π *
          ENNReal.ofReal (R.semigroup (clock t : ℝ) ⊥ π)).toReal := by
  classical
  let μ := R.jumpHoldLaw ⊥
  let K := calendarBranchMarkKernel R clock hc θ
  let T := R.timeChangedCost clock (calendarBinReward i)
  let A (p : History n) (B : Branch n) := calendarBranchExposure R clock p B
  have hA (B : Branch n) : Measurable (fun p => A p B) :=
    measurable_calendarCost R clock hc (calendarBranchReward B)
  have hAFin (B : Branch n) : (∫⁻ p, A p B ∂μ) < ⊤ := by
    apply lt_of_le_of_lt _ hLive
    apply lintegral_mono
    intro p
    exact lintegral_mono fun t => calendarBranchReward_le_live B (R.observedState (clock t : ℝ) p)
  have hT : Measurable T := measurable_calendarCost R clock hc (calendarBinReward i)
  have hTFin : (∫⁻ p, T p ∂μ) ≠ ⊤ := by
    let f (B : Branch n) (p : History n) := ENNReal.ofReal (binWeight i B) * A p B
    have he : (∫⁻ p, T p ∂μ) = ∑ B : Branch n, ∫⁻ p, f B p ∂μ := by
      calc
        _ = ∫⁻ p, ∑ B : Branch n, f B p ∂μ := by
          apply lintegral_congr
          intro p
          exact timeChangedCost_calendarBinReward R clock hc p i
        _ = _ := lintegral_finsetSum (μ := μ) (univ : Finset (Branch n)) (f := f)
          (fun B _ => measurable_const.mul (hA B))
    rw [he]
    apply ne_of_lt
    refine ENNReal.sum_lt_top.mpr fun B _ => ?_
    dsimp only [f]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hAFin B)
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable hTFin
  have hfin : ∀ᵐ p ∂μ, ∀ B : Branch n, A p B < ⊤ := by
    rw [ae_all_iff]
    intro B
    exact ae_lt_top (hA B) (hAFin B).ne
  let rates (p : History n) (B : Branch n) := θ / 2 * Real.toNNReal (A p B).toReal
  have hk (p : History n) : K p = Measure.pi (fun B => poissonMeasure (rates p B)) := rfl
  have hmean : (fun p => ∫ marks, spectrumCount i marks ∂K p) =ᵐ[μ]
      (fun p => ((θ : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold spectrumCount
    rw [pi_poisson_integral_weighted_count]
    have hr (B : Branch n) : (rates p B : ℝ) = ((θ : ℝ) / 2) * (A p B).toReal := by
      dsimp only [rates]
      rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal (A p B).toReal ENNReal.toReal_nonneg]
    simp_rw [hr, show ∀ B : Branch n,
      binWeight i B * ((θ : ℝ) / 2 * (A p B).toReal) =
        ((θ : ℝ) / 2) * (binWeight i B * (A p B).toReal) by
          intro B
          ring]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (timeChangedCost_calendarBinReward R clock hc p i)
    rw [ENNReal.toReal_sum (fun B _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp B).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg i _)] at h
    exact h.symm
  have hobs : Measurable (fun z : Observation n => spectrumCount i z.2) :=
    (Measurable.of_discrete (f := spectrumCount i)).comp measurable_snd
  have hi : Integrable (fun z : Observation n => spectrumCount i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (rates p) (binWeight i)
    · have hn (marks : Branch n → ℕ) : 0 ≤ spectrumCount i marks :=
        sum_nonneg fun B _ => mul_nonneg (binWeight_nonneg i B) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn _)]
      exact (hiT.const_mul ((θ : ℝ) / 2)).congr hmean.symm
  change (∫ z : Observation n, spectrumCount i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT hTFin)]
  change (θ : ℝ) / 2 *
      (∫⁻ p, R.timeChangedCost clock (calendarBinReward i) p ∂R.jumpHoldLaw ⊥).toReal = _
  let : TopologicalSpace (Parts n) := ⊥
  let : DiscreteTopology (Parts n) := ⟨rfl⟩
  rw [R.lintegral_timeChangedCost ⊥ clock hc (calendarBinReward i)]

/-- Source: spence_kamm_song2016, Thm. 2.1, pp. 3–4. -/
theorem xi_calendar_marked_spectrum_mean (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) (i : ℕ)
    (hLive : (∫⁻ p, ((xiPartitionFamily Ξ).chains n).timeChangedCost
        (blockCalendarClock ν) calendarLiveReward p
        ∂((xiPartitionFamily Ξ).chains n).jumpHoldLaw ⊥) < ⊤) :
    let R := (xiPartitionFamily Ξ).chains n
    (∫ z : Observation n, spectrumCount i z.2
        ∂calendarMarkedLaw R (blockCalendarClock ν) hν.blockCalendarClock_measurable θ) =
      (θ : ℝ) / 2 *
        (∫⁻ t in Set.Ioi 0, ∑ π : Parts n, calendarBinReward i π *
          ENNReal.ofReal (R.semigroup (blockCalendarClock ν t : ℝ) ⊥ π)).toReal :=
  calendar_marked_spectrum_mean _ _ hν.blockCalendarClock_measurable θ i hLive

end Rhone.Statistics.CalendarPartitionSpectrum
