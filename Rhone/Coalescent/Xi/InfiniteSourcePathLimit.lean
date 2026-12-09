/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteQPathLimit
public import Rhone.Coalescent.Xi.SourceWeakContinuity
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Joint weak source and starting-state continuity of Xi paths -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Finset Rhone.MarkovChain
open Rhone.Coalescent.PartitionRateFamily
open Rhone.Coalescent.MohleSagitov.XiExpansion
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem tendsto_xiPathProbabilityMeasure_map_simplexToMass
    {ν : ℕ → FiniteMeasure RankedSimplex} {ν₀ : FiniteMeasure RankedSimplex}
    (hν : Tendsto ν atTop (𝓝 ν₀)) {R : ℕ → EInf} {R₀ : EInf}
    (hR : Tendsto R atTop (𝓝 R₀)) :
    Tendsto
      (fun m => xiPathProbabilityMeasure ((ν m : Measure _).map simplexToMass) (R m))
      atTop (𝓝 (xiPathProbabilityMeasure ((ν₀ : Measure _).map simplexToMass) R₀)) := by
  let Ξ (m : ℕ) : Measure RankedMass := (ν m : Measure RankedSimplex).map simplexToMass
  let Ξ₀ : Measure RankedMass := (ν₀ : Measure RankedSimplex).map simplexToMass
  let _ (m : ℕ) : IsFiniteMeasure (Ξ m) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure Ξ₀ := Measure.isFiniteMeasure_map _ _
  have hQ (n : ℕ) : Tendsto (fun m => (xiPartitionChain (α := Fin n) (Ξ m)).Q) atTop
      (𝓝 (xiPartitionChain (α := Fin n) Ξ₀).Q) :=
    tendsto_xiPartitionChain_Q_map_simplexToMass (α := Fin n) hν
  exact tendsto_xiPathProbabilityMeasure_of_Q Ξ Ξ₀ R R₀ hR hQ

omit [∀ n, MetricSpace (XiPrefixState n)] in
private theorem pseudoMetrizableSpace_finiteMeasure_rankedSimplex :
    TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure RankedSimplex) := by
  let : Nonempty RankedSimplex := ⟨zeroSimplex⟩
  let : TopologicalSpace.PseudoMetrizableSpace RankedSimplex :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace ↥rankedSimplexSet)
  let : SecondCountableTopology RankedSimplex :=
    inferInstanceAs (SecondCountableTopology ↥rankedSimplexSet)
  let δ : FiniteMeasure RankedSimplex := ⟨Measure.dirac zeroSimplex, inferInstance⟩
  let F (μ : FiniteMeasure RankedSimplex) := ((μ + δ).normalize, (μ + δ).mass)
  have hne (μ : FiniteMeasure RankedSimplex) : μ + δ ≠ 0 := by
    intro h
    have e := congrArg
      (fun ν : FiniteMeasure RankedSimplex => (ν : Measure RankedSimplex) Set.univ) h
    change ((μ : Measure RankedSimplex) + Measure.dirac zeroSimplex) Set.univ =
      (0 : Measure RankedSimplex) Set.univ at e
    simp at e
  have hInd : IsInducing F := by
    apply isInducing_iff_nhds.mpr
    intro μ
    apply le_antisymm
    · have hplus : Tendsto (fun ν => ν + δ) (𝓝 μ) (𝓝 (μ + δ)) :=
        tendsto_id.add_const δ
      exact ((FiniteMeasure.tendsto_normalize_of_tendsto hplus (hne μ)).prodMk_nhds
        hplus.mass).le_comap
    · let l := comap F (𝓝 (F μ))
      change Tendsto id l (𝓝 μ)
      have hF : Tendsto F l (𝓝 (F μ)) := tendsto_comap
      have hplus : Tendsto (fun ν : FiniteMeasure RankedSimplex => ν + δ) l (𝓝 (μ + δ)) :=
        (FiniteMeasure.tendsto_normalize_iff_tendsto (hne μ)).mp
          ((Prod.tendsto_iff F (F μ)).mp hF)
      apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro g
      have hG := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hplus g).sub_const
        (∫ z, g z ∂(δ : Measure RankedSimplex))
      have he (ν : FiniteMeasure RankedSimplex) :
          (∫ z, g z ∂((ν + δ : FiniteMeasure RankedSimplex) : Measure RankedSimplex)) -
            (∫ z, g z ∂(δ : Measure RankedSimplex)) = ∫ z, g z ∂(ν : Measure RankedSimplex) := by
        change (∫ z, g z ∂((ν : Measure RankedSimplex) + (δ : Measure RankedSimplex))) -
          (∫ z, g z ∂(δ : Measure RankedSimplex)) = _
        rw [integral_add_measure (g.integrable _) (g.integrable _), add_sub_cancel_right]
      simpa only [he, id_eq] using hG
  exact hInd.pseudoMetrizableSpace

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem continuous_xiPathProbabilityMeasure_map_simplexToMass :
    Continuous (fun z : FiniteMeasure RankedSimplex × EInf =>
      xiPathProbabilityMeasure ((z.1 : Measure _).map simplexToMass) z.2) := by
  let : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure RankedSimplex) :=
    pseudoMetrizableSpace_finiteMeasure_rankedSimplex
  apply continuous_iff_seqContinuous.mpr
  intro u a hu
  exact tendsto_xiPathProbabilityMeasure_map_simplexToMass
    (continuous_fst.continuousAt.tendsto.comp hu) (continuous_snd.continuousAt.tendsto.comp hu)

end Rhone.Coalescent.ExchangeablePartition
