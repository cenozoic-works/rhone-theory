/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.IslandLinkedPairMoments
public import Rhone.Statistics.Structured.IslandPairwise

/-! # Local infinite-sites marks in a two-deme ancestral recombination graph

The focal local tree is read along a shared two-locus jump-hold path. Its two
terminal branches each receive independent Poisson marks at rate θ/2 per unit
of deme time. -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.StructuredARGPairMarks

open MeasureTheory ProbabilityTheory Set Rhone.Coalescent Rhone.MarkovChain
open IslandLinkedPairMoments SpatialPairDesign IslandPairCalendarMarks
open scoped NNReal ENNReal

local instance : MeasurableSpace (IslandLinkedPair.State 2) := ⊤
local instance : DiscreteMeasurableSpace (IslandLinkedPair.State 2) := ⟨fun _ => trivial⟩

abbrev Path := RateChain.HoldInput (IslandLinkedPair.State 2)

def pedigree (ρ : ℝ≥0) : RateChain (IslandLinkedPair.State 2) :=
  IslandLinkedPair.chain 2 (1/2) 1 ρ (by norm_num) (by norm_num) ρ.property

def ancestry (ρ : ℝ≥0) : Measure Path :=
  (pedigree ρ).jumpHoldLaw (IslandLinkedPair.initial 0 0)

instance (ρ : ℝ≥0) : IsProbabilityMeasure (ancestry ρ) := by
  unfold ancestry
  infer_instance

/-- Exposure of one terminal branch, accumulated until the local tips coalesce.
The other locus evolves throughout the same jump-hold path. -/
def exposure (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (p : Path) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), if IslandLinkedPair.observe l ((pedigree ρ).observedState t p) ≠ none
    then (1 : ℝ≥0∞) else 0

private theorem measurable_active (ρ : ℝ≥0) (l : IslandLinkedPair.Site) :
    Measurable fun z : Path × ℝ =>
      if IslandLinkedPair.observe l ((pedigree ρ).observedState z.2 z.1) ≠ none
      then (1 : ℝ≥0∞) else 0 := by
  apply Measurable.ite _ measurable_const measurable_const
  exact ((pedigree ρ).measurable_observedState.comp measurable_swap)
    (MeasurableSet.of_discrete (s := {s | IslandLinkedPair.observe l s ≠ none}))

theorem measurable_exposure (ρ : ℝ≥0) (l : IslandLinkedPair.Site) : Measurable (exposure ρ l) :=
  (measurable_active ρ l).lintegral_prod_right'

/-- From a same-deme pair the local branch exposure has mean two for every
nonnegative recombination rate. -/
theorem mean_exposure (ρ : ℝ≥0) (l : IslandLinkedPair.Site) :
    (∫⁻ p, exposure ρ l p ∂ancestry ρ) = 2 := by
  let ν := pairLaw 0 1 (1/2) 0
  have hpos : ∀ᵐ t ∂ν, 0 ≤ t := (pair_law_positive_support 0 1 (1/2) 0).mono fun _ h => h.le
  let : IsProbabilityMeasure ν := pair_law_probability 0 one_pos (by norm_num) 0
  have hi : Integrable id ν := pair_integrable 0 one_pos (by norm_num) 0
  have htail (t : ℝ) (ht : 0 < t) :
      ancestry ρ {p | IslandLinkedPair.observe l ((pedigree ρ).observedState t p) ≠ none} =
      ν (Ioi t) := by
    have h := survival_eq_phase_type 0 1 (1/2) ρ one_pos (by norm_num) ρ.property l 0 0 ⟨t,ht.le⟩
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    norm_num [ancestry, pedigree, ν, measureReal_def] at h ⊢
    exact h
  unfold exposure
  rw [lintegral_lintegral_swap (measurable_active ρ l).aemeasurable]
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ν (Ioi t) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hs : MeasurableSet {p | IslandLinkedPair.observe l ((pedigree ρ).observedState t p) ≠ none} :=
        ((pedigree ρ).measurable_observedState.comp (measurable_const.prodMk measurable_id))
          (MeasurableSet.of_discrete (s := {s | IslandLinkedPair.observe l s ≠ none}))
      dsimp only
      rw [← htail t ht, ← lintegral_indicator_one hs]
      apply lintegral_congr
      intro p
      by_cases h : IslandLinkedPair.observe l ((pedigree ρ).observedState t p) ≠ none <;>
        simp [Set.indicator, h]
    _ = ∫⁻ t, ENNReal.ofReal t ∂ν :=
      (lintegral_eq_lintegral_meas_lt ν hpos measurable_id.aemeasurable).symm
    _ = _ := by
      have hi' : Integrable (fun t : ℝ => t) ν := hi
      rw [← ofReal_integral_eq_lintegral_ofReal hi' hpos]
      have h := (height_moments_same 0 1 (1/2) one_pos (by norm_num)).1
      change ENNReal.ofReal (∫ t, t ∂(pairLaw 0 1 (1/2) 0)) = 2
      rw [h]
      norm_num

def localHeightLaw (ρ : ℝ≥0) (l : IslandLinkedPair.Site) : Measure ℝ :=
  (ancestry ρ).map (fun p => (exposure ρ l p).toReal)

instance (ρ : ℝ≥0) (l : IslandLinkedPair.Site) : IsProbabilityMeasure (localHeightLaw ρ l) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_exposure ρ l).ennreal_toReal.aemeasurable).mpr inferInstance

private theorem height_moments (ρ : ℝ≥0) (l : IslandLinkedPair.Site) :
    (∀ᵐ t ∂localHeightLaw ρ l, 0 ≤ t) ∧ Integrable id (localHeightLaw ρ l) ∧
      (∫ t, t ∂localHeightLaw ρ l) = 2 := by
  have hm := (measurable_exposure ρ l).ennreal_toReal
  have he := mean_exposure ρ l
  have hf : (∫⁻ p, exposure ρ l p ∂ancestry ρ) ≠ ⊤ := by rw [he]; norm_num
  have hi := integrable_toReal_of_lintegral_ne_top (measurable_exposure ρ l).aemeasurable hf
  refine ⟨(ae_map_iff hm.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hi, ?_⟩
  have ht : AEStronglyMeasurable (fun t : ℝ => t) (localHeightLaw ρ l) := measurable_id.aestronglyMeasurable
  rw [localHeightLaw, integral_map hm.aemeasurable ht,
    integral_toReal (measurable_exposure ρ l).aemeasurable (ae_lt_top (measurable_exposure ρ l) hf), he]
  norm_num

/-- Conditional independent marks on the two actual terminal branches. -/
def localMarks (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0) : Measure (ℝ × (ℕ × ℕ)) :=
  localHeightLaw ρ l ⊗ₘ terminalMarks θ

theorem mark_total_law (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0) :
    (localMarks ρ l θ).map (Prod.map id IslandPairwise.pairwiseDifferences) =
      localHeightLaw ρ l ⊗ₘ countKernel θ := by
  rw [show IslandPairwise.pairwiseDifferences = (fun p : ℕ × ℕ => p.1 + p.2) from
    funext IslandPairwise.pairwiseDifferences_eq_add, localMarks, ← Measure.compProd_map (by fun_prop),
    terminal_sum]

theorem mean_pairwise_differences (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0) :
    (∫ z, (IslandPairwise.pairwiseDifferences z.2 : ℝ) ∂localMarks ρ l θ) = 2 * θ := by
  obtain ⟨hp, hi, he⟩ := height_moments ρ l
  have h := pair_count_integral (localHeightLaw ρ l) θ hp hi
  rw [he, ← mark_total_law, integral_map (φ := Prod.map id IslandPairwise.pairwiseDifferences)
    ((measurable_id.prodMap (Measurable.of_discrete)).aemeasurable)
    (f := fun z : ℝ × ℕ => (z.2 : ℝ)) (by fun_prop)] at h
  simpa only [Prod.map_snd, mul_comm] using h

theorem mean_watterson_estimator (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0) :
    (∫ z, IslandPairWatterson.pairEstimator (z.2.1 + z.2.2) ∂localMarks ρ l θ) = 2 * θ := by
  simpa only [IslandPairWatterson.pairEstimator_eq, IslandPairwise.pairwiseDifferences_eq_add]
    using mean_pairwise_differences ρ l θ

theorem same_deme_counterexamples (l : IslandLinkedPair.Site) :
    (∫ z, (IslandPairwise.pairwiseDifferences z.2 : ℝ) ∂localMarks 1 l 1) ≠ 1 ∧
      (∫ z, IslandPairWatterson.pairEstimator (z.2.1 + z.2.2) ∂localMarks 1 l 1) ≠ 1 := by
  rw [mean_pairwise_differences, mean_watterson_estimator]
  norm_num

end Rhone.Statistics.StructuredARGPairMarks
