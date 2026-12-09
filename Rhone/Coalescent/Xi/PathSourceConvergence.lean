/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PathSourceIdentification
public import Rhone.Coalescent.MohleSagitov.XiGenerator.FiniteGeneratorSourceLimit
public import Rhone.MarkovChain.JumpProcesses.PathGeneratorConvergence

/-! # Weak convergence of Xi sources from compact singleton path total variation -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.MarkovChain MohleSagitov.XiExpansion
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {I : Type*} {l : Filter I} {ν : I → FiniteMeasure RankedSimplex}
  (μ : FiniteMeasure RankedSimplex) {T : ℝ} (hT : 0 < T)
  [∀ n, MetricSpace (XiPrefixState n)] [∀ n, MeasurableSpace (D T (XiPrefixState n))]
  [∀ n, BorelSpace (D T (XiPrefixState n))]

theorem tendsto_xiSource_of_pathEventTV_bot [l.NeBot]
    (h : ∀ n : ℕ, Tendsto (fun i =>
      (xiPartitionChain (α := Fin n) ((ν i : Measure _).map simplexToMass)).pathEventTV
        (xiPartitionChain ((μ : Measure _).map simplexToMass)) ⊥ hT) l (𝓝 0)) :
    Tendsto ν l (𝓝 μ) := by
  apply (tendsto_iff_tendsto_xiFiniteGenerators μ).2
  intro n
  apply tendsto_pi_nhds.2
  intro π
  apply tendsto_pi_nhds.2
  intro σ
  by_cases hπσ : π ≤ σ
  · simp only [xiPartitionChain_Q_eq_bot_restrict_representatives _ hπσ]
    have hrow := RateChain.tendsto_Q_row_of_pathEventTV
      _ ⊥ hT (h (xiInitialRepresentatives π).card)
    exact tendsto_pi_nhds.1 hrow _
  · simp only [xiPartitionChain_Q_zero_of_not_le _ π σ hπσ]
    exact tendsto_const_nhds

theorem tendsto_pathEventTV_of_xiSource
    [∀ n, MeasurableSpace (D T (XiPrefixState n × XiPrefixState n))]
    [∀ n, BorelSpace (D T (XiPrefixState n × XiPrefixState n))]
    (h : Tendsto ν l (𝓝 μ)) (n : ℕ) (π : XiPrefixState n) :
    Tendsto (fun i =>
      (xiPartitionChain (α := Fin n) ((ν i : Measure _).map simplexToMass)).pathEventTV
        (xiPartitionChain ((μ : Measure _).map simplexToMass)) π hT) l (𝓝 0) := by
  exact RateChain.tendsto_pathEventTV_of_Q _ π hT
    (tendsto_xiPartitionChain_Q_map_simplexToMass h)

theorem tendsto_iff_tendsto_xiSingletonPathEventTV [l.NeBot]
    [∀ n, MeasurableSpace (D T (XiPrefixState n × XiPrefixState n))]
    [∀ n, BorelSpace (D T (XiPrefixState n × XiPrefixState n))] :
    Tendsto ν l (𝓝 μ) ↔ ∀ n : ℕ, Tendsto (fun i =>
      (xiPartitionChain (α := Fin n) ((ν i : Measure _).map simplexToMass)).pathEventTV
        (xiPartitionChain ((μ : Measure _).map simplexToMass)) ⊥ hT) l (𝓝 0) :=
  ⟨fun h n => tendsto_pathEventTV_of_xiSource μ hT h n ⊥,
    tendsto_xiSource_of_pathEventTV_bot μ hT⟩

end Rhone.Coalescent.ExchangeablePartition
