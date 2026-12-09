/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteSkorokhodConvergence
public import Rhone.Coalescent.Xi.InfiniteDiscretePathLimit
public import Rhone.Coalescent.Xi.DiscreteClockLimit

/-! # The affine clock limit on literal infinite-partition paths -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def infiniteDiscreteGridPath (a : ℝ) (w : ℕ → EInf) : XiInfinitePathSpace :=
  fun h => integerGridPath a (xiIntegerHorizon_pos h) w

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem infiniteDiscreteGridPath_apply {a : ℝ} (ha : 0 < a) (w : ℕ → EInf) (h : ℕ)
    (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)) :
    infiniteDiscreteGridPath a w h t = w ⌊(t : ℝ) / a⌋₊ :=
  integerGridPath_apply ha (xiIntegerHorizon_pos h) _ t

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_infiniteDiscreteGridPath (a : ℝ) :
    @Measurable (ℕ → EInf) XiInfinitePathSpace _ (borel _) (infiniteDiscreteGridPath a) :=
  measurable_integerGridPath_family xiIntegerHorizon xiIntegerHorizon_pos a id measurable_id

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem observeInfinitePartitionPathFamily_comp_infiniteDiscreteGridPath
    [∀ n, MetricSpace (XiPrefixState n)] (a : ℝ) :
    observeInfinitePartitionPathFamily ∘ infiniteDiscreteGridPath a =
      discreteSampleGridPath a ∘ observeDiscretePartitionPath := by
  funext w i
  unfold observeInfinitePartitionPathFamily partitionPrefixPath infiniteDiscreteGridPath
    discreteSampleGridPath integerGridPath
  exact skorokhodStateMap_finiteArrivalPath (continuous_finitePartitionPrefix i.1)
    (xiIntegerHorizon_pos i.2) _ _

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiAffineInfiniteDiscretePathLaw (a : ℝ)
    (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) :
    Measure (ℕ → EInf) :=
  infiniteDiscretePartitionPathLaw C (CanningsModel.xi_affine_transition_lumps Ξ a C hC)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
instance isProbabilityMeasure_xiAffineInfiniteDiscretePathLaw (a : ℝ)
    (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) :
    IsProbabilityMeasure (xiAffineInfiniteDiscretePathLaw Ξ a C hC) := by
  unfold xiAffineInfiniteDiscretePathLaw
  infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiAffineInfiniteDiscretePathLaw_observe (a : ℝ)
    (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) :
    (xiAffineInfiniteDiscretePathLaw Ξ a C hC).map observeDiscretePartitionPath =
      xiAffineDiscretePathLaw Ξ a C hC :=
  map_infiniteDiscretePartitionPathLaw_observe C (CanningsModel.xi_affine_transition_lumps Ξ a C hC)

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_xiAffineInfiniteDiscretePathLaw_grid
    {a : ℕ → ℝ} (C : ℕ → ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ N n, (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q)
    (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0)) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
    TendstoInDistribution (fun N => infiniteDiscreteGridPath (a N)) atTop
      (xiInfinitePartitionPathFamily Ξ)
      (fun N => xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hC N)) (xiProcessLaw Ξ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  have hgrid (N : ℕ) : Measurable (infiniteDiscreteGridPath (a N)) :=
    measurable_infiniteDiscreteGridPath (a N)
  have hXi : Measurable (xiInfinitePartitionPathFamily Ξ) :=
    measurable_xiInfinitePartitionPathFamily Ξ
  refine ⟨fun N => (hgrid N).aemeasurable, hXi.aemeasurable, ?_⟩
  let ν (N : ℕ) := xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hC N)
  let μ (N : ℕ) : ProbabilityMeasure XiInfinitePathSpace :=
    ⟨(ν N).map (infiniteDiscreteGridPath (a N)), inferInstance⟩
  change Tendsto μ atTop (𝓝 (⟨xiInfinitePartitionPathLaw Ξ,
    isProbabilityMeasure_xiInfinitePartitionPathLaw Ξ⟩ : ProbabilityMeasure XiInfinitePathSpace))
  apply tendsto_infinitePartitionPathLaw_of_finite_projections Ξ μ
  intro I
  let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let η : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
    isProbabilityMeasure_xiJointPathLaw Ξ⟩
  let pI : XiPathSpace → Y := I.restrict
  have hπ : Measurable pI := I.continuous_restrict.measurable
  have hObs : Measurable observeInfinitePartitionPathFamily :=
    continuous_observeInfinitePartitionPathFamily.measurable
  change Tendsto (fun N => (μ N).map (pI ∘ observeInfinitePartitionPathFamily))
    atTop (𝓝 (η.map pI))
  have hEnd : η.map pI =
      (⟨(xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)),
        inferInstance⟩ : ProbabilityMeasure Y) :=
    Subtype.ext (Measure.map_map hπ (measurable_xiPathFamily Ξ))
  rw [hEnd]
  have hlim := tendstoInDistribution_discreteSampleGridPath_restrict Ξ C hC hc hc0 I
  apply hlim.tendsto.congr
  intro N
  apply Subtype.ext
  symm
  change ((ν N).map (infiniteDiscreteGridPath (a N))).map
    (pI ∘ observeInfinitePartitionPathFamily) =
      (xiAffineDiscretePathLaw Ξ (a N) (C N) (hC N)).map
        (fun p => I.restrict (discreteSampleGridPath (a N) p))
  rw [Measure.map_map (hπ.comp hObs) (hgrid N), Function.comp_assoc,
    observeInfinitePartitionPathFamily_comp_infiniteDiscreteGridPath,
    ← Function.comp_assoc, ← Measure.map_map
      (hπ.comp (measurable_discreteSampleGridPath (a N))) measurable_observeDiscretePartitionPath]
  rw [show (ν N).map observeDiscretePartitionPath = _ from
    map_xiAffineInfiniteDiscretePathLaw_observe Ξ (a N) (C N) (hC N)]
  rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_xiAffineInfiniteDiscretePathLaw_grid_of_stochastic
    {a : ℕ → ℝ} (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0))
    (h : ∀ (N n : ℕ), (1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q) ∈
      Matrix.rowStochastic ℝ (XiPrefixState n)) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
    let C (N n : ℕ) : FinChain (XiPrefixState n) := FinChain.ofRowStochastic _ (h N n)
    let hP (N n : ℕ) : (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q := rfl
    let : ∀ N, IsProbabilityMeasure (xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hP N)) :=
      fun N => isProbabilityMeasure_xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hP N)
    TendstoInDistribution (fun N => infiniteDiscreteGridPath (a N)) atTop
      (xiInfinitePartitionPathFamily Ξ)
      (fun N => xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hP N)) (xiProcessLaw Ξ) := by
  let C (N n : ℕ) : FinChain (XiPrefixState n) := FinChain.ofRowStochastic _ (h N n)
  have hP (N n : ℕ) : (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q := rfl
  exact tendstoInDistribution_xiAffineInfiniteDiscretePathLaw_grid Ξ C hP hc hc0

end Rhone.Coalescent.ExchangeablePartition

namespace Rhone.MarkovChain.CanningsModel

open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open External.RandomTrees.Skorokhod

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem infiniteDiscreteGridPath_populationInfiniteDiscretePath
    [∀ n, MetricSpace (XiPrefixState n)] {N : ℕ} (a : ℝ) (w : ℕ → XiPrefixState N) :
    infiniteDiscreteGridPath a (populationInfiniteDiscretePath w) =
      populationInfiniteGridPath a w := by
  funext h
  unfold infiniteDiscreteGridPath populationInfiniteGridPath extendPartitionPrefixPath
    integerGridPath
  exact (skorokhodStateMap_finiteArrivalPath
    (continuous_of_discreteTopology :
      Continuous (extendPartitionPrefix N ∘ finpartitionSetoid))
    (xiIntegerHorizon_pos h) _ _).symm

end Rhone.MarkovChain.CanningsModel
