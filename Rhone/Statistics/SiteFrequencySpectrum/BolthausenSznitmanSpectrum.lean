/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.Process
public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.Statistics.SiteFrequencySpectrum.MarkedPartitionPairwise
public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward
public import Rhone.MarkovChain.RateReach

/-!
# Infinite-sites spectrum of the Bolthausen–Sznitman genealogy

Source: bolthausen_sznitman1998, eq. (1.33); hobolth_siri_jegousse_bladt2018, eq. (8), (14). -/

@[expose] public section

namespace Rhone.Statistics.BolthausenSznitmanSpectrum
open Coalescent Coalescent.ExchangeablePartition MarkovChain
open PartitionPairExposure MarkedPartitionPairwise Finset MeasureTheory ProbabilityTheory
open Rhone.Probability
open scoped ENNReal NNReal Matrix

noncomputable def lambda : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem lambda_finite_interval : lambda (Set.Icc 0 1) ≠ ⊤ := volume_restrict_Icc_ne_top

noncomputable def lambdaFamily : PartitionRateFamily :=
  PartitionRateFamily.ofLambda lambda lambda_finite_interval

noncomputable def rankedMeasure : Measure RankedMass := lambdaRankedMeasure lambda

noncomputable instance : IsFiniteMeasure rankedMeasure :=
  isFiniteMeasure_lambdaRankedMeasure lambda lambda_finite_interval

theorem xiFamily_eq_lambdaFamily : xiPartitionFamily rankedMeasure = lambdaFamily :=
  xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda lambda lambda_finite_interval

theorem chain_absorbs (n : ℕ) :
    (lambdaFamily.chains n).jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)) := by
  have hf := PartitionRateFamily.ofLambda_coarsens lambda lambda_finite_interval
  apply RateChain.jumpChain_isAbsorbingSet
  intro π hπ
  rw [mem_singleton.mp hπ, RateChain.rate_eq_sum]
  apply sum_eq_zero
  intro y hy
  exact hf n ⊤ y fun hh => ne_of_mem_erase hy (top_le_iff.mp hh)

theorem chain_adj_top {n : ℕ} (π : Parts n) (hp : π ≠ ⊤) :
    (lambdaFamily.chains n).Adj π ⊤ := by
  have hn : 2 ≤ π.parts.card :=
    not_lt.mp (fun h => hp (finpartition_eq_top_of_card_parts_le_one π (by omega)))
  have ha : π.parts ∈ mergeSets π := mem_mergeSets.mpr ⟨Subset.rfl, hn⟩
  have ht := mergeBlocks_all_parts π
  refine ⟨hp, ?_⟩
  change 0 < (bolthausenSznitmanChain (Fin n)).Q π ⊤
  rw [bolthausenSznitmanChain_Q_of_ne hp.symm]
  have hnon (s : Finset (Finset (Fin n))) :
      0 ≤ (if mergeBlocks π s = ⊤ then
        ((s.card - 2).factorial * (π.parts.card - s.card).factorial : ℝ) /
          ((π.parts.card - 1).factorial : ℝ) else 0) := by
    split_ifs <;> positivity
  have hh := single_le_sum (fun s _ => hnon s) ha
  rw [ite_eq_left ht] at hh
  exact lt_of_lt_of_le (by positivity) hh

theorem chain_reaches (n : ℕ) :
    (lambdaFamily.chains n).jumpChain.Reaches ({⊤} : Finset (Parts n)) := by
  apply RateChain.reaches_of_reflTransGen
  intro π
  by_cases h : π = ⊤
  · exact ⟨π, mem_singleton.mpr h, Relation.ReflTransGen.refl⟩
  · exact ⟨⊤, mem_singleton_self _, Relation.ReflTransGen.single (chain_adj_top π h)⟩

theorem chain_rate_ne_zero {n : ℕ} (π : Parts n) (hπ : π ∉ ({⊤} : Finset (Parts n))) :
    (lambdaFamily.chains n).rate π ≠ 0 :=
  (RateChain.rate_pos_of_adj (chain_adj_top π fun h => hπ (mem_singleton.mpr h))).ne'

theorem initial_transient {n : ℕ} (hn : 2 ≤ n) : (⊥ : Parts n) ∉ ({⊤} : Finset (Parts n)) := by
  intro h
  have hc := congrArg (fun π : Parts n => π.parts.card) (mem_singleton.mp h)
  rw [Finpartition.parts_bot, card_map, card_univ, Fintype.card_fin] at hc
  have hTop : (⊤ : Parts n).parts.card ≤ 1 := by
    simpa using card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin n)))
  omega

def binWeight {n : ℕ} (i : ℕ) (B : Branch n) : ℝ :=
  if B.card = i then 1 else 0

theorem binWeight_nonneg {n : ℕ} (i : ℕ) (B : Branch n) : 0 ≤ binWeight i B := by
  unfold binWeight
  split_ifs <;> norm_num

noncomputable def binReward {n : ℕ} (i : ℕ) (π : Parts n) : ℝ :=
  ∑ B : Branch n, binWeight i B * branchCost B π

theorem binReward_nonneg {n : ℕ} (i : ℕ) (π : Parts n) : 0 ≤ binReward i π := by
  apply sum_nonneg
  intro B _
  refine mul_nonneg (binWeight_nonneg i B) ?_
  unfold branchCost
  split_ifs <;> norm_num

theorem binReward_eq_card {n : ℕ} (i : ℕ) (π : Parts n) :
    binReward i π = ((π.parts.filter fun B => B.card = i).card : ℝ) := by
  classical
  rw [binReward, card_filter, Nat.cast_sum]
  have hg (B : Branch n) :
      binWeight i B * branchCost B π =
        if B ∈ π.parts then (if B.card = i then (1 : ℝ) else 0) else 0 := by
    by_cases h : B ∈ π.parts <;> simp [binWeight, branchCost, h]
  simp_rw [hg]
  rw [← sum_filter (s := univ) (p := fun B => B ∈ π.parts)]
  have h : univ.filter (fun B => B ∈ π.parts) = π.parts := by ext B; simp
  rw [h]
  apply sum_congr rfl
  intro B _
  split_ifs <;> norm_num

noncomputable def spectrumCount {n : ℕ} (i : ℕ) (marks : Branch n → ℕ) : ℝ :=
  ∑ B : Branch n, binWeight i B * (marks B : ℝ)

abbrev Site {n : ℕ} (marks : Branch n → ℕ) := (B : Branch n) × Fin (marks B)

theorem spectrumCount_eq_siteSum {n : ℕ} (i : ℕ) (marks : Branch n → ℕ) :
    spectrumCount i marks = ∑ s : Site marks,
      if ((univ : Finset (Fin n)).filter fun j => derivedAt j s.1 = true).card = i
      then 1 else 0 := by
  classical
  rw [Fintype.sum_sigma]
  unfold spectrumCount
  apply sum_congr rfl
  intro B _
  have h : (univ.filter fun j : Fin n => derivedAt j B = true) = B := by
    ext j
    simp [derivedAt]
  simp only [h]
  by_cases h' : B.card = i <;> simp [binWeight, h']

theorem sum_binExposure (F : PartitionRateFamily) (n i : ℕ) (p : History n) :
    (∑ B : Branch n, ENNReal.ofReal (binWeight i B) * branchExposure F n p B) =
      (F.chains n).costBefore {⊤} (binReward i) p := by
  classical
  let R := F.chains n
  let A := ({⊤} : Finset (Parts n))
  let f (B : Branch n) (k : ℕ) :=
    ENNReal.ofReal (binWeight i B) *
      (if p.1 k ∈ A then 0 else ENNReal.ofReal (branchCost B (p.1 k) * R.holdTime p k))
  have hbranch (B : Branch n) (π : Parts n) : 0 ≤ branchCost B π := by
    unfold branchCost
    split_ifs <;> norm_num
  calc
    _ = ∑' B : Branch n, ∑' k : ℕ, f B k := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro B _
      exact (ENNReal.tsum_mul_left).symm
    _ = ∑' k : ℕ, ∑' B : Branch n, f B k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ B, f B k) =
        if p.1 k ∈ A then 0 else ENNReal.ofReal (binReward i (p.1 k) * R.holdTime p k)
      by_cases ht : p.1 k ∈ A
      · simp [f, ht]
      · by_cases hh : 0 ≤ R.holdTime p k
        · simp only [f, ht, ite_false]
          simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg i _)]
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            simp_rw [← mul_assoc]
            rw [← sum_mul, binReward]
          · exact fun B _ => mul_nonneg (binWeight_nonneg i B)
              (mul_nonneg (hbranch B _) hh)
        · have hs (B : Branch n) :
              ENNReal.ofReal (branchCost B (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (hbranch B _) (le_of_not_ge hh))
          have hb : ENNReal.ofReal (binReward i (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (binReward_nonneg i _) (le_of_not_ge hh))
          simp [f, ht, hs, hb]

theorem mean_spectrum_expectedCost (F : PartitionRateFamily) {n : ℕ}
    (hA : (F.chains n).jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)))
    (hR : (F.chains n).jumpChain.Reaches ({⊤} : Finset (Parts n))) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n, spectrumCount i z.2 ∂markedLaw F n θ) =
      (θ : ℝ) / 2 * (F.chains n).expectedCost {⊤} (binReward i) ⊥ := by
  classical
  let R := F.chains n
  let A : Finset (Parts n) := {⊤}
  let μ := R.jumpHoldLaw ⊥
  let K := branchMarkKernel F n θ
  let T := R.costBefore A (binReward i)
  have hT : Measurable T := R.measurable_costBefore A (binReward i)
  have hEt : (∫⁻ p, T p ∂μ) = ENNReal.ofReal (R.expectedCost A (binReward i) ⊥) :=
    RateChain.lintegral_costBefore hA hR (binReward_nonneg i) ⊥
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable (hEt.trans_ne ENNReal.ofReal_ne_top)
  have hfin : ∀ᵐ p ∂μ, ∀ B : Branch n, branchExposure F n p B < ⊤ := by
    rw [ae_all_iff]
    intro B
    apply ae_lt_top (R.measurable_costBefore A (branchCost B))
    rw [RateChain.lintegral_costBefore hA hR (c := branchCost B)
      (fun π => by unfold branchCost; split_ifs <;> norm_num) ⊥]
    exact ENNReal.ofReal_ne_top
  let rates (p : History n) (B : Branch n) :=
    θ / 2 * Real.toNNReal (branchExposure F n p B).toReal
  have hk (p : History n) : K p = Measure.pi (fun B => poissonMeasure (rates p B)) := rfl
  have hmean : (fun p => ∫ marks, spectrumCount i marks ∂K p) =ᵐ[μ]
      (fun p => ((θ : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold spectrumCount
    rw [pi_poisson_integral_weighted_count]
    have hr (B : Branch n) : (rates p B : ℝ) =
        ((θ : ℝ) / 2) * (branchExposure F n p B).toReal := by
      dsimp only [rates]
      rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal (branchExposure F n p B).toReal ENNReal.toReal_nonneg]
    simp_rw [hr, show ∀ B : Branch n,
      binWeight i B * ((θ : ℝ) / 2 * (branchExposure F n p B).toReal) =
        ((θ : ℝ) / 2) * (binWeight i B * (branchExposure F n p B).toReal) by
          intro B; ring]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (sum_binExposure F n i p)
    rw [ENNReal.toReal_sum (fun B _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp B).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg i _)] at h
    exact h
  have hobs : Measurable (fun z : Observation n => spectrumCount i z.2) :=
    (Measurable.of_discrete (f := spectrumCount i)).comp measurable_snd
  have hi : Integrable (fun z : Observation n => spectrumCount i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (rates p) (binWeight i)
    · have hn' (marks : Branch n → ℕ) : 0 ≤ spectrumCount i marks :=
        sum_nonneg fun B _ => mul_nonneg (binWeight_nonneg i B) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn' _)]
      exact (hiT.const_mul ((θ : ℝ) / 2)).congr hmean.symm
  change (∫ z : Observation n, spectrumCount i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT (hEt.trans_ne ENNReal.ofReal_ne_top)), hEt,
    ENNReal.toReal_ofReal (R.expectedCost_nonneg A (binReward_nonneg i) ⊥)]

theorem lambda_mean_spectrum {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n, spectrumCount i z.2 ∂markedLaw lambdaFamily n θ) =
      (θ : ℝ) / 2 *
        (((-(lambdaFamily.chains n).transientGenerator {⊤})⁻¹ *ᵥ
          fun π : FinChain.Transient ({⊤} : Finset (Parts n)) => binReward i π.val)
            ⟨⊥, initial_transient hn⟩) := by
  rw [mean_spectrum_expectedCost lambdaFamily (chain_absorbs n) (chain_reaches n)]
  exact congrArg (fun z : ℝ => (θ : ℝ) / 2 * z)
    (congrFun (RateChain.expectedCost_eq_inverse_transientGenerator (chain_absorbs n)
      (chain_reaches n) chain_rate_ne_zero (binReward i)) ⟨⊥, initial_transient hn⟩)

theorem xi_mean_spectrum {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n, spectrumCount i z.2 ∂markedLaw (xiPartitionFamily rankedMeasure) n θ) =
      (θ : ℝ) / 2 *
        (((-((xiPartitionFamily rankedMeasure).chains n).transientGenerator {⊤})⁻¹ *ᵥ
          fun π : FinChain.Transient ({⊤} : Finset (Parts n)) => binReward i π.val)
            ⟨⊥, initial_transient hn⟩) := by
  rw [xiFamily_eq_lambdaFamily]
  exact lambda_mean_spectrum hn θ i

end Rhone.Statistics.BolthausenSznitmanSpectrum
