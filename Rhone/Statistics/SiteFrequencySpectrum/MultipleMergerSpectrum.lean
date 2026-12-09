/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.BolthausenSznitmanSpectrum
public import Rhone.Statistics.SiteFrequencySpectrum.MultipleMergerPairwise
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.MarkovChain.RateScale

/-! # Neutral infinite-sites spectrum means for finite multiple-merger samples -/

@[expose] public section

namespace Rhone.Statistics.MultipleMergerSpectrum

open MeasureTheory Coalescent Coalescent.ExchangeablePartition MarkovChain
open BolthausenSznitmanSpectrum MarkedPartitionPairwise PartitionPairExposure Finset
open scoped ENNReal NNReal Matrix

noncomputable def scaledFamily (F : PartitionRateFamily) (c : ℝ) (hc : 0 < c) :
    PartitionRateFamily where
  chains n := (F.chains n).scaled c hc
  sampling e x y := by
    change (∑ z with restrictAlong e z = y, c * (F.chains _).Q x z) =
      c * (F.chains _).Q (restrictAlong e x) y
    rw [← mul_sum, F.sampling e x y]

private theorem xi_exit_pos (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ ≠ 0)
    {n : ℕ} (π : Parts n) (hπ : π ≠ ⊤) : 0 < (xiPartitionChain Ξ).rate π := by
  rw [← xiBlockChain_rate_eq]
  apply xiBlockChain_rate_pos hΞ
  intro h
  apply hπ
  apply finpartition_eq_top_of_card_parts_le_one
  simpa [coe_xiBlockCount] using mem_coalesced.mp h

private theorem xi_absorbs (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    ((xiPartitionFamily Ξ).chains n).jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro π hπ
  rw [mem_singleton.mp hπ, RateChain.rate_eq_sum]
  apply sum_eq_zero
  intro y hy
  exact xiPartitionFamily_coarsens Ξ n ⊤ y (fun h => ne_of_mem_erase hy (top_le_iff.mp h))

private theorem xi_reaches (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ ≠ 0)
    (n : ℕ) : ((xiPartitionFamily Ξ).chains n).jumpChain.Reaches ({⊤} : Finset (Parts n)) := by
  have hL := (xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) n).jumpChain_lumps
    (fun x y hxy h => xiPartitionChain_Q_eq_zero_of_xiBlockCount_eq x y hxy h)
  have ht : preimageFinset (xiBlockCount (n := n)) (coalesced n) = {⊤} := by
    ext π
    simp only [mem_preimageFinset, mem_coalesced, mem_singleton, coe_xiBlockCount]
    constructor
    · exact finpartition_eq_top_of_card_parts_le_one π
    · rintro rfl
      simpa using card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin n)))
  change (xiPartitionChain (α := Fin n) Ξ).jumpChain.Reaches ({⊤} : Finset (Parts n))
  simpa only [ht] using hL.reaches_preimage (xiBlockChain_reaches hΞ n)

private theorem expectedCost_scaled {n : ℕ} (R : RateChain (Parts n))
    (hA : R.jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)))
    (hR : R.jumpChain.Reaches ({⊤} : Finset (Parts n))) (i : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    (R.scaled ζ⁻¹ (inv_pos.mpr hζ)).expectedCost {⊤} (binReward i) ⊥ =
      ζ * R.expectedCost {⊤} (binReward i) ⊥ := by
  let R' := R.scaled ζ⁻¹ (inv_pos.mpr hζ)
  have hj : R'.jumpChain = R.jumpChain := R.scaled_jumpChain _ _
  have hA' : R'.jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)) := hj ▸ hA
  have hR' : R'.jumpChain.Reaches ({⊤} : Finset (Parts n)) := hj ▸ hR
  have h := RateChain.lintegral_costBefore hA' hR' (binReward_nonneg i) ⊥
  change (∫⁻ p, R'.costBefore {⊤} (binReward i) p ∂R'.jumpHoldLaw ⊥) = _ at h
  rw [show R'.jumpHoldLaw ⊥ = R.jumpHoldLaw ⊥ from R.scaled_jumpHoldLaw _ _ _] at h
  simp_rw [show ∀ p, R'.costBefore {⊤} (binReward i) p =
      ENNReal.ofReal ζ * R.costBefore {⊤} (binReward i) p by
    intro p
    dsimp only [R']
    rw [RateChain.scaled_costBefore]
    simp] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    RateChain.lintegral_costBefore hA hR (binReward_nonneg i),
    ← ENNReal.ofReal_mul hζ.le] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (mul_nonneg hζ.le (R.expectedCost_nonneg _ (binReward_nonneg i) _)),
    ENNReal.toReal_ofReal (R'.expectedCost_nonneg _ (binReward_nonneg i) _)] at he
  exact he.symm

theorem mean_spectrum_const_size (F : PartitionRateFamily) {n : ℕ} (hn : 2 ≤ n)
    (hA : (F.chains n).jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)))
    (hR : (F.chains n).jumpChain.Reaches ({⊤} : Finset (Parts n)))
    (hRate : ∀ π ∉ ({⊤} : Finset (Parts n)), (F.chains n).rate π ≠ 0)
    (ζ : ℝ) (hζ : 0 < ζ) (θ : ℝ≥0) (i : ℕ) :
    (∫ z : Observation n, spectrumCount i z.2
      ∂markedLaw (scaledFamily F ζ⁻¹ (inv_pos.mpr hζ)) n θ) =
      (θ : ℝ) / 2 * (ζ * (((-(F.chains n).transientGenerator {⊤})⁻¹ *ᵥ
          fun π : FinChain.Transient ({⊤} : Finset (Parts n)) => binReward i π.val)
            ⟨⊥, initial_transient hn⟩)) := by
  let G := scaledFamily F ζ⁻¹ (inv_pos.mpr hζ)
  have hj : (G.chains n).jumpChain = (F.chains n).jumpChain :=
    (F.chains n).scaled_jumpChain ζ⁻¹ (inv_pos.mpr hζ)
  have ha : (G.chains n).jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)) := hj ▸ hA
  have hr : (G.chains n).jumpChain.Reaches ({⊤} : Finset (Parts n)) := hj ▸ hR
  change (∫ z : Observation n, spectrumCount i z.2 ∂markedLaw G n θ) = _
  rw [mean_spectrum_expectedCost G ha hr]
  change (θ : ℝ) / 2 *
    (((F.chains n).scaled ζ⁻¹ (inv_pos.mpr hζ)).expectedCost {⊤} (binReward i) ⊥) = _
  rw [expectedCost_scaled _ hA hR i ζ hζ]
  have h := congrFun (RateChain.expectedCost_eq_inverse_transientGenerator hA hR hRate
      (binReward i)) ⟨⊥, initial_transient hn⟩
  rw [← h]

theorem mean_pairwise_const_size (F : PartitionRateFamily) (hF : F.Coarsens)
    (hpair : (F.chains 2).Q ⊥ ⊤ = 1) {n : ℕ} (hn : 2 ≤ n)
    (ζ : ℝ) (hζ : 0 < ζ) (θ : ℝ≥0) :
    (∫ z : Observation n, averagePairDifference z.2
      ∂markedLaw (scaledFamily F ζ⁻¹ (inv_pos.mpr hζ)) n θ) = (θ : ℝ) * ζ := by
  let G := scaledFamily F ζ⁻¹ (inv_pos.mpr hζ)
  have hg : G.Coarsens := fun k x y hxy => by
    change ζ⁻¹ * (F.chains k).Q x y = 0
    rw [hF k x y hxy, mul_zero]
  have hr : (G.chains 2).Q ⊥ ⊤ = ζ⁻¹ := by
    change ζ⁻¹ * (F.chains 2).Q ⊥ ⊤ = ζ⁻¹
    rw [hpair, mul_one]
  rw [mean_averagePairDifference G hg (inv_pos.mpr hζ) hr hn, div_inv_eq_mul]

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem xi_mean_spectrum_const_size (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) {n : ℕ} (hn : 2 ≤ n) (ζ : ℝ) (hζ : 0 < ζ) (θ : ℝ≥0) (i : ℕ) :
    let F := xiPartitionFamily Ξ
    (∫ z : Observation n, spectrumCount i z.2
      ∂markedLaw (scaledFamily F ζ⁻¹ (inv_pos.mpr hζ)) n θ) =
      (θ : ℝ) / 2 * (ζ * (((-(F.chains n).transientGenerator {⊤})⁻¹ *ᵥ
          fun π : FinChain.Transient ({⊤} : Finset (Parts n)) => binReward i π.val)
            ⟨⊥, initial_transient hn⟩)) :=
  mean_spectrum_const_size (xiPartitionFamily Ξ) hn (xi_absorbs Ξ n) (xi_reaches Ξ hΞ n)
    (fun π hπ => (xi_exit_pos Ξ hΞ π (by simpa using hπ)).ne') ζ hζ θ i

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem lambda_mean_spectrum_const_size (Λ : Measure ℝ)
    (hf : Λ (Set.Icc 0 1) ≠ ⊤) (hΛ : Λ (Set.Icc 0 1) ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (ζ : ℝ) (hζ : 0 < ζ) (θ : ℝ≥0) (i : ℕ) :
    let F := PartitionRateFamily.ofLambda Λ hf
    (∫ z : Observation n, spectrumCount i z.2
      ∂markedLaw (scaledFamily F ζ⁻¹ (inv_pos.mpr hζ)) n θ) =
      (θ : ℝ) / 2 * (ζ * (((-(F.chains n).transientGenerator {⊤})⁻¹ *ᵥ
          fun π : FinChain.Transient ({⊤} : Finset (Parts n)) => binReward i π.val)
            ⟨⊥, initial_transient hn⟩)) := by
  let := isFiniteMeasure_lambdaRankedMeasure Λ hf
  have hΞ : lambdaRankedMeasure Λ ≠ 0 := by
    intro h
    exact hΛ (by rw [← lambdaRankedMeasure_univ, h]; simp)
  rw [← xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda Λ hf]
  exact xi_mean_spectrum_const_size (lambdaRankedMeasure Λ) hΞ hn ζ hζ θ i

end Rhone.Statistics.MultipleMergerSpectrum
