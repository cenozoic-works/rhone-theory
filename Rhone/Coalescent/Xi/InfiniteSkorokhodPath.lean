/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionPrefixSkorokhod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # The infinite-partition Skorokhod law of the Xi process -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal

local instance (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiInfinitePartitionPath {T : ℝ} (hT : 0 < T) (p : ℝ≥0 → EInf) : D T EInf := by
  let f (t : Set.Icc (0 : ℝ) T) := xiProcess Ξ ⟨t.val, t.property.1⟩ p
  refine ⟨f, isCadlag_of_restrictInf fun n => ?_⟩
  let : TopologicalSpace (XiPrefixState n) := ⊥
  let : DiscreteTopology (XiPrefixState n) := ⟨rfl⟩
  have h := (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag
    (xiCompactPath Ξ n hT p)).continuous_comp
      (continuous_of_discreteTopology : Continuous (finpartitionSetoid (n := n)))
  convert h using 1
  funext t
  rw [Function.comp_apply, Function.comp_apply, xiCompactPath_apply]
  change _ = finpartitionSetoid
    (finitePartitionOfSetoid (restrictInf n (xiProcess Ξ ⟨t.val, t.property.1⟩ p)))
  rw [finpartitionSetoid_finitePartitionOfSetoid]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiInfinitePartitionPath_apply {T : ℝ} (hT : 0 < T) (p : ℝ≥0 → EInf)
    (t : Set.Icc (0 : ℝ) T) :
    xiInfinitePartitionPath Ξ hT p t = xiProcess Ξ ⟨t.val, t.property.1⟩ p := rfl

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem partitionPrefixPath_xiInfinitePartitionPath {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0 → EInf) (n : ℕ) :
    partitionPrefixPath n (xiInfinitePartitionPath Ξ hT p) = xiCompactPath Ξ n hT p := by
  apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
  intro t
  rw [xiCompactPath_apply]
  change finitePartitionOfSetoid (restrictInf n (xiInfinitePartitionPath Ξ hT p t)) = _
  rw [xiInfinitePartitionPath_apply]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem tendsto_extend_xiCompactPath {T : ℝ} (hT : 0 < T) (p : ℝ≥0 → EInf) :
    Tendsto (fun n => extendPartitionPrefixPath n (xiCompactPath Ξ n hT p))
      atTop (𝓝 (xiInfinitePartitionPath Ξ hT p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)).mul_const (1 / 2 : ℝ)
  filter_upwards [hpow.eventually_lt_const hε] with n hn
  rw [← partitionPrefixPath_xiInfinitePartitionPath]
  exact (dist_extendPartitionPrefixPath hT.le n _).trans_lt hn

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiInfinitePartitionPath {T : ℝ} (hT : 0 < T) :
    @Measurable (ℝ≥0 → EInf) (D T EInf) _ (borel _) (xiInfinitePartitionPath Ξ hT) := by
  let : MeasurableSpace (D T EInf) := borel _
  let : BorelSpace (D T EInf) := ⟨rfl⟩
  refine measurable_of_tendsto_metrizable (fun n => ?_)
    (tendsto_pi_nhds.mpr (tendsto_extend_xiCompactPath Ξ hT))
  let : MeasurableSpace (D T (XiPrefixState n)) := borel _
  let : BorelSpace (D T (XiPrefixState n)) := ⟨rfl⟩
  exact (continuous_extendPartitionPrefixPath hT.le n).measurable.comp
    (measurable_xiCompactPath Ξ n hT)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
abbrev XiInfinitePathSpace := ∀ h : ℕ, D (xiIntegerHorizon h) EInf

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiInfinitePartitionPathFamily (p : ℝ≥0 → EInf) : XiInfinitePathSpace :=
  fun h => xiInfinitePartitionPath Ξ (xiIntegerHorizon_pos h) p

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiInfinitePartitionPathFamily :
    @Measurable (ℝ≥0 → EInf) XiInfinitePathSpace _ (borel _) (xiInfinitePartitionPathFamily Ξ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let F (n : ℕ) (p : ℝ≥0 → EInf) : XiInfinitePathSpace := fun h =>
    extendPartitionPrefixPath n (xiCompactPath Ξ n (xiIntegerHorizon_pos h) p)
  have hF (n : ℕ) : Measurable (F n) := by
    let row (p : XiPathSpace) : XiInfinitePathSpace := fun h =>
      extendPartitionPrefixPath n (p (n, h))
    let : MeasurableSpace XiPathSpace := borel _
    let : BorelSpace XiPathSpace := ⟨rfl⟩
    have hrow : Continuous row := continuous_pi fun h =>
      (continuous_extendPartitionPrefixPath (xiIntegerHorizon_pos h).le n).comp
        (continuous_apply (n, h))
    have hm : Measurable row := hrow.measurable
    have hXi : Measurable (xiPathFamily Ξ) := measurable_xiPathFamily Ξ
    change Measurable (row ∘ xiPathFamily Ξ)
    exact hm.comp hXi
  have hlim : Tendsto F atTop (𝓝 (xiInfinitePartitionPathFamily Ξ)) := by
    refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun h => ?_
    exact tendsto_extend_xiCompactPath Ξ (xiIntegerHorizon_pos h) p
  exact measurable_of_tendsto_metrizable hF hlim

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiInfinitePartitionPathLaw :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    Measure XiInfinitePathSpace := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  exact (xiProcessLaw Ξ).map (xiInfinitePartitionPathFamily Ξ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem isProbabilityMeasure_xiInfinitePartitionPathLaw :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    IsProbabilityMeasure (xiInfinitePartitionPathLaw Ξ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_xiInfinitePartitionPathFamily Ξ).aemeasurable).mpr inferInstance

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def observeInfinitePartitionPathFamily (p : XiInfinitePathSpace) :
    XiPathSpace :=
  fun i => partitionPrefixPath i.1 (p i.2)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem continuous_observeInfinitePartitionPathFamily :
    Continuous observeInfinitePartitionPathFamily :=
  continuous_pi fun i =>
    (continuous_partitionPrefixPath (xiIntegerHorizon_pos i.2).le i.1).comp
      (continuous_apply i.2)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isInducing_observeInfinitePartitionPathFamily :
    IsInducing observeInfinitePartitionPathFamily := by
  apply isInducing_iff_nhds.mpr
  intro p
  apply le_antisymm
  · exact (continuous_observeInfinitePartitionPathFamily.tendsto p).le_comap
  · rw [← Filter.map_id (f := Filter.comap observeInfinitePartitionPathFamily
      (𝓝 (observeInfinitePartitionPathFamily p)))]
    apply tendsto_pi_nhds.mpr
    intro h
    apply (tendsto_partitionPrefixPath_iff (xiIntegerHorizon_pos h).le).mpr
    intro n
    exact ((continuous_apply (n, h)).tendsto (observeInfinitePartitionPathFamily p)).comp
      (tendsto_comap : Tendsto observeInfinitePartitionPathFamily _ _)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiInfinitePartitionPathLaw_observe :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : MeasurableSpace XiPathSpace := borel _
    (xiInfinitePartitionPathLaw Ξ).map observeInfinitePartitionPathFamily =
      xiJointPathLaw Ξ := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  change ((xiProcessLaw Ξ).map (xiInfinitePartitionPathFamily Ξ)).map
    observeInfinitePartitionPathFamily = (xiProcessLaw Ξ).map (xiPathFamily Ξ)
  rw [Measure.map_map continuous_observeInfinitePartitionPathFamily.measurable
    (measurable_xiInfinitePartitionPathFamily Ξ)]
  congr 1
  funext p i
  exact partitionPrefixPath_xiInfinitePartitionPath Ξ (xiIntegerHorizon_pos i.2) p i.1

end Rhone.Coalescent.ExchangeablePartition
