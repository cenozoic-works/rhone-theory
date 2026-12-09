/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionPrefixMetric
public import Rhone.Coalescent.Xi.InfinitePath

/-! # Compact Skorokhod convergence for infinite partitions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

local instance (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem continuous_finitePartitionPrefix (n : ℕ) :
    Continuous (fun p : EInf => finitePartitionOfSetoid (restrictInf n p)) :=
  (continuous_of_discreteTopology : Continuous (finitePartitionOfSetoid (n := n))).comp
    (continuous_restrictInf n)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def partitionPrefixPath {T : ℝ} (n : ℕ) (f : D T EInf) : D T (XiPrefixState n) :=
  skorokhodStateMap (continuous_finitePartitionPrefix n) f

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def extendPartitionPrefixPath {T : ℝ} (n : ℕ)
    (f : D T (XiPrefixState n)) : D T EInf :=
  skorokhodStateMap (continuous_of_discreteTopology :
    Continuous (extendPartitionPrefix n ∘ finpartitionSetoid)) f

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_partitionPrefixPath {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Continuous (partitionPrefixPath (T := T) n) :=
  continuous_skorokhodStateMap hT
    (CompactSpace.uniformContinuous_of_continuous (continuous_finitePartitionPrefix n))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_extendPartitionPrefixPath {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Continuous (extendPartitionPrefixPath (T := T) n) :=
  continuous_skorokhodStateMap_finite hT (extendPartitionPrefix n ∘ finpartitionSetoid)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem dist_extendPartitionPrefixPath {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (f : D T EInf) :
    dist (extendPartitionPrefixPath n (partitionPrefixPath n f)) f ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  apply (dist_le_iSup_dist _ _).trans
  refine ciSup_le fun t => dist_le_of_restrictInf_eq ?_
  change restrictInf n (extendPartitionPrefix n
    (finpartitionSetoid (finitePartitionOfSetoid (restrictInf n (f t))))) = restrictInf n (f t)
  rw [restrictInf_extendPartitionPrefix, finpartitionSetoid_finitePartitionOfSetoid]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_partitionPrefixPath_iff {T : ℝ} (hT : 0 ≤ T)
    {ι : Type*} {l : Filter ι} {u : ι → D T EInf} {f : D T EInf} :
    Tendsto u l (𝓝 f) ↔
      ∀ n, Tendsto (fun i => partitionPrefixPath n (u i)) l (𝓝 (partitionPrefixPath n f)) := by
  constructor
  · intro h n
    exact ((continuous_partitionPrefixPath hT n).tendsto _).comp h
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hn' : (1 / 2 : ℝ) ^ (n + 1) < ε / 3 := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt hn
    let g := extendPartitionPrefixPath (T := T) n
    have hg := ((continuous_extendPartitionPrefixPath hT n).tendsto _).comp (h n)
    filter_upwards [Metric.tendsto_nhds.mp hg (ε / 3) (by positivity)] with i hi
    have h₁ := dist_extendPartitionPrefixPath hT n (u i)
    have h₂ := dist_extendPartitionPrefixPath hT n f
    calc
      dist (u i) f ≤ dist (u i) (g (partitionPrefixPath n (u i))) +
          dist (g (partitionPrefixPath n (u i))) (g (partitionPrefixPath n f)) +
          dist (g (partitionPrefixPath n f)) f := dist_triangle4 _ _ _ _
      _ < ε := by
        rw [dist_comm (u i)]
        change dist (g (partitionPrefixPath n (u i))) (g (partitionPrefixPath n f)) < ε / 3 at hi
        linarith

end Rhone.Coalescent.ExchangeablePartition
