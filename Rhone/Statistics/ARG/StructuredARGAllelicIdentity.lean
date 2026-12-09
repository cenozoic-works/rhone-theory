/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.ARG.StructuredARGPairMarks
public import Rhone.Probability.Ewens

/-! # The local height law and allelic identity in a structured ARG

Along almost every linked pedigree the two focal tips stay together after they
first merge. The whole distribution of their shared terminal branch duration
therefore follows from the one-time focal survival probabilities. -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.StructuredARGAllelicIdentity

open MeasureTheory ProbabilityTheory Set Rhone.Coalescent Rhone.MarkovChain
open StructuredARGPairMarks SpatialPairDesign
open scoped ENNReal NNReal

private abbrev active (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (p : StructuredARGPairMarks.Path)
    (t : ℝ) := IslandLinkedPair.observe l ((pedigree ρ).observedState t p) ≠ none

private theorem initial_interval (ρ : ℝ≥0) (l : IslandLinkedPair.Site) :
    ∀ᵐ p ∂ancestry ρ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → active ρ l p t → active ρ l p s := by
  have h := IslandLinkedPairMoments.resolved_persists_ae 0 (1/2) 1 ρ
    (by norm_num) (by norm_num) ρ.property l (IslandLinkedPair.initial 0 0)
  filter_upwards [h] with p hp
  intro s t hs hst hactive hmerged
  exact hactive (hp ⟨s,hs⟩ ⟨t,hs.trans hst⟩ hst hmerged)

private theorem exposure_bounds (ρ : ℝ≥0) (l : IslandLinkedPair.Site) :
    ∀ᵐ p ∂ancestry ρ, ∀ t : ℝ, 0 ≤ t →
      (active ρ l p t → t ≤ (exposure ρ l p).toReal) ∧
      (¬active ρ l p t → (exposure ρ l p).toReal ≤ t) := by
  have hf : (∫⁻ p, exposure ρ l p ∂ancestry ρ) ≠ ⊤ := by rw [mean_exposure]; norm_num
  filter_upwards [initial_interval ρ l, ae_lt_top (measurable_exposure ρ l) hf] with p hp hpfin
  intro t ht
  have hvol : (∫⁻ s in Ioi (0:ℝ), (Iio t).indicator (fun _ => (1:ℝ≥0∞)) s) =
      ENNReal.ofReal t := by
    rw [lintegral_indicator measurableSet_Iio, lintegral_const,
      Measure.restrict_restrict measurableSet_Iio, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, inter_comm, Ioi_inter_Iio, Real.volume_Ioo, sub_zero, one_mul]
  constructor
  · intro hat
    have hle : ENNReal.ofReal t ≤ exposure ρ l p := by
      rw [← hvol]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      by_cases hst : s < t
      · have has := hp s t (le_of_lt hs) hst.le hat
        simp [Set.indicator, hst, has, active] at *
      · simp [Set.indicator, hst]
    simpa [ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono hpfin.ne hle
  · intro hat
    have hle : exposure ρ l p ≤ ENNReal.ofReal t := by
      rw [← hvol]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      by_cases hst : s < t
      · simp [Set.indicator, hst]
        split <;> simp
      · have has : ¬ active ρ l p s := fun ha => hat (hp t s ht (le_of_not_gt hst) ha)
        have he : IslandLinkedPair.observe l ((pedigree ρ).observedState s p) = none :=
          Classical.not_not.mp has
        simp [Set.indicator, hst, he]
    simpa [ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

abbrev islandHeight := pairLaw 0 1 (1 / 2) 0

private theorem active_tail (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (t : ℝ) (ht : 0 ≤ t) :
    ancestry ρ {p | active ρ l p t} = islandHeight (Ioi t) := by
  let : IsProbabilityMeasure islandHeight := pair_law_probability 0 one_pos (by norm_num) 0
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h := IslandLinkedPairMoments.survival_eq_phase_type 0 1 (1/2) ρ one_pos
    (by norm_num) ρ.property l 0 0 ⟨t,ht⟩
  norm_num [ancestry, pedigree, active, islandHeight, measureReal_def] at h ⊢
  exact h

/-- Distributional identification for a same-deme sample, at every recombination rate. -/
theorem height_law_eq (ρ : ℝ≥0) (l : IslandLinkedPair.Site) :
    localHeightLaw ρ l = islandHeight := by
  let : IsProbabilityMeasure islandHeight := pair_law_probability 0 one_pos (by norm_num) 0
  have hm := (measurable_exposure ρ l).ennreal_toReal
  have map_tail (t : ℝ) : localHeightLaw ρ l (Ioi t) =
      ancestry ρ {p | t < (exposure ρ l p).toReal} :=
    Measure.map_apply hm measurableSet_Ioi
  have tails (t : ℝ) : localHeightLaw ρ l (Ioi t) = islandHeight (Ioi t) := by
    by_cases ht : 0 ≤ t
    · rw [map_tail]
      apply le_antisymm
      · rw [← active_tail ρ l t ht]
        apply measure_mono_ae
        filter_upwards [exposure_bounds ρ l] with p hp
        intro h
        by_contra hn
        exact (not_lt_of_ge ((hp t ht).2 (fun ha => ha hn))) h
      · let a (n : ℕ) : ℝ := t + 1/((n:ℝ)+1)
        have hlt (n : ℕ) : t < a n := by dsimp [a]; linarith [show 0 < 1/((n:ℝ)+1) by positivity]
        have hUnion : (⋃ n, Ioi (a n)) = Ioi t := by
          ext x
          simp only [mem_iUnion, mem_Ioi]
          constructor
          · rintro ⟨n,hn⟩
            exact (hlt n).trans hn
          · intro hx
            obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
            exact ⟨n, by dsimp [a]; linarith⟩
        have hmono : Monotone fun n => Ioi (a n) := by
          intro n m hnm y hy
          apply lt_of_le_of_lt _ hy
          dsimp [a]
          gcongr
        rw [← hUnion, hmono.measure_iUnion]
        apply iSup_le
        intro n
        rw [← active_tail ρ l (a n) (ht.trans (hlt n).le)]
        apply measure_mono_ae
        filter_upwards [exposure_bounds ρ l] with p hp
        exact fun h => (hlt n).trans_le ((hp (a n) (ht.trans (hlt n).le)).1 h)
    · have hneg : t < 0 := lt_of_not_ge ht
      have hμ : localHeightLaw ρ l (Ioi t) = 1 := by
        rw [map_tail]
        apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hm)).mp
        exact ae_of_all _ fun p => hneg.trans_le ENNReal.toReal_nonneg
      have hν : islandHeight (Ioi t) = 1 := by
        apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp
        exact (pair_law_positive_support 0 1 (1/2) 0).mono fun s hs => hneg.trans hs
      rw [hμ,hν]
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), tails, measure_univ, measure_univ]

/-- The event that the two terminal types agree in the infinitely-many-alleles model. -/
def agreement (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0) : ℝ :=
  (localMarks ρ l θ).real {z |
    IslandPairAllelicIdentity.sampleLabel 0 z.2.1 = IslandPairAllelicIdentity.sampleLabel 1 z.2.2}

theorem agreement_eq_pair_laplace (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0) :
    agreement ρ l θ = Identifiability.pairLaplacePotential 0 1 (1/2) θ 0 := by
  let : IsProbabilityMeasure islandHeight := pair_law_probability 0 one_pos (by norm_num) 0
  have hpos : ∀ᵐ t ∂islandHeight, 0 ≤ t :=
    (pair_law_positive_support 0 1 (1/2) 0).mono fun _ h => h.le
  have hset : {z : ℝ × ℕ × ℕ |
      IslandPairAllelicIdentity.sampleLabel 0 z.2.1 =
        IslandPairAllelicIdentity.sampleLabel 1 z.2.2} =
      Set.univ ×ˢ ({0} ×ˢ {0}) := by
    ext ⟨t,u,v⟩
    simp [IslandPairAllelicIdentity.sampleLabel_identity_iff]
  rw [agreement, measureReal_def, hset, localMarks, height_law_eq,
    Measure.compProd_apply_prod MeasurableSet.univ
      ((measurableSet_singleton _).prod (measurableSet_singleton _)), Measure.restrict_univ]
  have hmark : (∫⁻ t, IslandPairCalendarMarks.terminalMarks θ t ({0} ×ˢ {0}) ∂islandHeight) =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(θ:ℝ)*t)) ∂islandHeight := by
    apply lintegral_congr_ae
    filter_upwards [hpos] with t ht
    rw [IslandPairCalendarMarks.terminalMarks, Kernel.prod_apply_prod]
    change poissonMeasure ((θ/2) * Real.toNNReal t) {0} *
      poissonMeasure ((θ/2) * Real.toNNReal t) {0} = _
    rw [poissonMeasure_singleton]
    norm_num
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [max_eq_left ht]
    ring
  rw [hmark]
  let f : ℝ → ℝ := fun t => Real.exp (-(θ:ℝ)*t)
  have hi : Integrable f islandHeight :=
    PairObservationChannel.exp_integrable islandHeight θ.property hpos
  have hnon : ∀ t, 0 ≤ f t := fun t => (Real.exp_pos _).le
  calc
    _ = (ENNReal.ofReal (∫ t, f t ∂islandHeight)).toReal :=
      congrArg ENNReal.toReal (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon)).symm
    _ = ∫ t, f t ∂islandHeight := ENNReal.toReal_ofReal (integral_nonneg hnon)
    _ = _ := pairLaplace_pairLaw_eq_potential 0 one_pos (by norm_num) θ.property 0

/-- The structure-induced deficit occurs at every positive deme-scaled θ. -/
theorem agreement_lt_ewens_pair (ρ : ℝ≥0) (l : IslandLinkedPair.Site) (θ : ℝ≥0)
    (hθ : 0 < θ) : agreement ρ l θ < 1 / (1 + (θ:ℝ)) := by
  have hp : (0:ℝ) < θ := by exact_mod_cast hθ
  have hd : 0 < (θ:ℝ)^2 + 3*θ + 1 := by positivity
  have he : agreement ρ l θ = ((θ:ℝ)+1) / ((θ:ℝ)^2 + 3*θ + 1) := by
    rw [agreement_eq_pair_laplace]
    norm_num [Identifiability.pairLaplacePotential, Identifiability.pairLaplaceDenominator]
    ring
  rw [he, div_lt_div_iff₀ hd (by positivity)]
  nlinarith

/-- At γ=θ=1 the same-deme sample has agreement 2/5 against the ESF value 1/2,
also when recombination is strictly positive. -/
theorem ewens_structured_arg_counterexample (l : IslandLinkedPair.Site) :
    agreement 1 l 1 = 2/5 ∧ agreement 1 l 1 ≠ 1 / (1 + 1) := by
  rw [agreement_eq_pair_laplace]
  norm_num [Identifiability.pairLaplacePotential, Identifiability.pairLaplaceDenominator]

/-- For two sampled genes the one-class size profile is precisely the indiscrete
partition of two. Evaluate the library's ESF on that actual size profile. -/
theorem ewens_indiscrete_two :
    Rhone.Probability.esf (1:ℝ) (Nat.Partition.indiscrete 2) = 1/2 := by
  norm_num [Rhone.Probability.esf, Nat.Partition.indiscrete_parts (show 2 ≠ 0 by decide),
    Rhone.Combinatorics.partWeight, Nat.factorial, ascPochhammer_succ_eval]

theorem agreement_ne_ewens_mass (l : IslandLinkedPair.Site) :
    agreement 1 l 1 ≠ Rhone.Probability.esf (1:ℝ) (Nat.Partition.indiscrete 2) := by
  rw [ewens_indiscrete_two, (ewens_structured_arg_counterexample l).1]
  norm_num

end Rhone.Statistics.StructuredARGAllelicIdentity
