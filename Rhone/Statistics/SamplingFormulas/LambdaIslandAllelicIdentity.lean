/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.TwoDemePairMeans
public import Rhone.Probability.Ewens

/-! # Allelic identity for an island sample with local Λ mergers

The pair carries two deme labels until merger. Each lineage migrates at rate
one half. Each branch receives independent infinite-alleles marks at rate θ/2.
The local merger entry is that of the Λ partition generator. -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.LambdaIslandAllelicIdentity

open Rhone.Coalescent Rhone.Statistics.TwoDemePair
open Rhone.Statistics.IslandPairAllelicIdentity
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Each branch mark receives its own allele label. -/
def sameAllele (Λ : Measure ℝ) (θ : ℝ≥0) (a b : Fin 2) : ℝ :=
  (branchMarkedLaw (lambdaPartitionChain (Fin 2) Λ) (θ / 2) a b
    {z | sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2}).toReal

theorem sameAllele_eq_island (Λ : Measure ℝ) (hnorm : Λ (Set.Icc 0 1) = 1)
    (θ : ℝ≥0) (a b : Fin 2) :
    sameAllele Λ θ a b = identityProbability (1/2) 1 (by norm_num) (by norm_num) (θ/2) a b := by
  unfold sameAllele identityProbability
  rw [branchMarkedLaw_eq_island _ (lambda_local_merge_rate_normalized Λ hnorm)]

theorem same_deme_agreement (Λ : Measure ℝ) (hnorm : Λ (Set.Icc 0 1) = 1)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    sameAllele Λ θ 0 0 = ((θ : ℝ) + 1) / ((θ:ℝ)^2 + 3*θ + 1) := by
  rw [sameAllele_eq_island Λ hnorm, identityProbability_eq_potential _ _ _ _ _ (by positivity)]
  norm_num [Identifiability.pairLaplacePotential, Identifiability.pairLaplaceDenominator]
  ring

theorem same_deme_below_ewens (Λ : Measure ℝ) (hnorm : Λ (Set.Icc 0 1) = 1)
    (θ : ℝ≥0) (hθ : 0 < θ) : sameAllele Λ θ 0 0 < 1 / (1 + (θ:ℝ)) := by
  have ht : 0 < (θ : ℝ) := by exact_mod_cast hθ
  rw [same_deme_agreement Λ hnorm θ hθ, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The example Λ atom has strictly positive triple mergers in its three-tip restriction. -/
theorem delta_half_genuine_multiple_merger : lambdaRate (Measure.dirac (1/2 : ℝ)) 3 3 = 1/2 := by
  rw [lambdaRate, setIntegral_dirac]
  norm_num

private theorem half_normalized : (Measure.dirac (1/2 : ℝ)) (Set.Icc 0 1) = 1 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc]
  norm_num

/-- The two sampling designs and the Ewens mass of the same one-class pair partition. -/
theorem delta_half_ewens_counterexample :
    sameAllele (Measure.dirac (1/2 : ℝ)) 1 0 0 = 2/5 ∧
    sameAllele (Measure.dirac (1/2 : ℝ)) 1 0 1 = 1/5 ∧
    Rhone.Probability.esf (1 : ℝ) (Nat.Partition.indiscrete 2) = 1/2 ∧
    sameAllele (Measure.dirac (1/2 : ℝ)) 1 0 0 ≠
      Rhone.Probability.esf (1 : ℝ) (Nat.Partition.indiscrete 2) := by
  have hs := sameAllele_eq_island _ half_normalized 1 0 0
  have hd := sameAllele_eq_island _ half_normalized 1 0 1
  rw [identity_same_deme_example] at hs
  rw [identity_split_example] at hd
  have he : Rhone.Probability.esf (1 : ℝ) (Nat.Partition.indiscrete 2) = 1/2 := by
    norm_num [Rhone.Probability.esf, Nat.Partition.indiscrete_parts (show 2 ≠ 0 by decide),
      Rhone.Combinatorics.partWeight, Nat.factorial, ascPochhammer_succ_eval]
  exact ⟨hs, hd, he, by rw [hs, he]; norm_num⟩

end Rhone.Statistics.LambdaIslandAllelicIdentity
