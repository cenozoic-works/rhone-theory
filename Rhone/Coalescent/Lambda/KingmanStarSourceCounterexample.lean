/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.KingmanStarGlobalTV
public import Rhone.Coalescent.Xi.PathSourceConvergence

/-! # Weakly convergent sources with separated whole-population path laws -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Filter MohleSagitov.XiExpansion Rhone.MarkovChain Rhone.Probability
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal Topology

noncomputable def singleFamilySimplexDirac (x : unitInterval) :
    FiniteMeasure RankedSimplex := ⟨Measure.dirac (singleFamilySimplex x), inferInstance⟩

noncomputable def kingmanStarSimplexSource (c e : ℝ≥0) : FiniteMeasure RankedSimplex :=
  c • singleFamilySimplexDirac 0 + e • singleFamilySimplexDirac 1

theorem continuous_kingmanStarSimplexSource :
    Continuous (Function.uncurry kingmanStarSimplexSource) := by
  unfold Function.uncurry kingmanStarSimplexSource
  exact (continuous_fst.smul (continuous_const (y := singleFamilySimplexDirac 0))).add
    (continuous_snd.smul (continuous_const (y := singleFamilySimplexDirac 1)))

theorem kingmanStarSimplexSource_map (c e : ℝ≥0) :
    ((kingmanStarSimplexSource c e : Measure RankedSimplex).map simplexToMass) =
      kingmanStarXi c e := by
  have hEmb := MeasurableEmbedding.subtype_coe
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
  have hDirac (x : unitInterval) :
      (Measure.dirac (x : ℝ)).comap (Subtype.val : unitInterval → ℝ) = Measure.dirac x := by
    have h := hEmb.comap_map (μ := Measure.dirac x)
    rwa [Measure.map_dirac' measurable_subtype_coe] at h
  simp only [kingmanStarSimplexSource, FiniteMeasure.toMeasure_add,
    singleFamilySimplexDirac]
  change (c • Measure.dirac (singleFamilySimplex 0) +
    e • Measure.dirac (singleFamilySimplex 1)).map simplexToMass =
      ((kingmanStarLambda c e).comap (Subtype.val : unitInterval → ℝ)).map singleFamilyRankedMass
  unfold kingmanStarLambda
  rw [hEmb.comap_add]
  change (c • Measure.dirac (singleFamilySimplex 0) +
    e • Measure.dirac (singleFamilySimplex 1)).map simplexToMass =
      (((c : ℝ≥0∞) • Measure.dirac (0 : ℝ)).comap (Subtype.val : unitInterval → ℝ) +
        ((e : ℝ≥0∞) • Measure.dirac (1 : ℝ)).comap (Subtype.val : unitInterval → ℝ)).map
          singleFamilyRankedMass
  rw [Measure.comap_smul, Measure.comap_smul, ← show ((0 : unitInterval) : ℝ) = 0 from rfl,
    ← show ((1 : unitInterval) : ℝ) = 1 from rfl, hDirac, hDirac]
  rw [Measure.map_add _ _ measurable_simplexToMass,
    Measure.map_add _ _ measurable_singleFamilyRankedMass,
    Measure.map_smul c measurable_simplexToMass.aemeasurable,
    Measure.map_smul e measurable_simplexToMass.aemeasurable,
    Measure.map_smul (c : ℝ≥0∞) measurable_singleFamilyRankedMass.aemeasurable,
    Measure.map_smul (e : ℝ≥0∞) measurable_singleFamilyRankedMass.aemeasurable]
  simp only [Measure.map_dirac' measurable_simplexToMass,
    Measure.map_dirac' measurable_singleFamilyRankedMass, singleFamilyRankedMass]
  rfl

theorem tendsto_kingmanStarSimplexSource {I : Type*} {l : Filter I}
    {c e : I → ℝ≥0} {M : ℝ≥0}
    (hc : Tendsto c l (𝓝 M)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => kingmanStarSimplexSource (c i) (e i)) l
      (𝓝 (kingmanStarSimplexSource M 0)) :=
  continuous_kingmanStarSimplexSource.continuousAt.tendsto.comp (hc.prodMk_nhds he)

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem kingmanStarXi_matched_window_counterexample {I : Type*} {l : Filter I}
    [∀ n, MetricSpace (XiPrefixState n)] {c e : I → ℝ≥0} {M T : ℝ≥0}
    (hT : 0 < T) (hc : Tendsto c l (𝓝 M)) (he : Tendsto e l (𝓝 0))
    (hM : ∀ i, c i + e i = M) (hc₀ : ∀ i, 0 < (c i : ℝ)) (he₀ : ∀ i, 0 < (e i : ℝ)) :
    Tendsto (fun i => kingmanStarSimplexSource (c i) (e i)) l
        (𝓝 (kingmanStarSimplexSource M 0)) ∧
      (∀ i, kingmanStarXi (c i) (e i) Set.univ = M) ∧
      ∀ i, eventTV (xiPopulationWindowLaw (kingmanStarXi M 0) T)
        (xiPopulationWindowLaw (kingmanStarXi (c i) (e i)) T) = 1 := by
  refine ⟨tendsto_kingmanStarSimplexSource hc he, ?_, ?_⟩
  · intro i
    rw [kingmanStarXi_univ, hM i]
  · intro i
    have h := kingmanStarXi_populationWindow_eventTV_eq_one
      (c i) (e i) (hc₀ i) (he₀ i) T hT
    rwa [hM i] at h

end Rhone.Coalescent.ExchangeablePartition
