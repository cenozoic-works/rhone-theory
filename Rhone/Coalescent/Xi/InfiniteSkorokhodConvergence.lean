/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteSkorokhodPath
public import Rhone.Coalescent.ScalingLimits.CanningsPopulationLimit
public import Rhone.MarkovChain.JumpProcesses.UncappedJointHorizonLimit

/-! # Population convergence on literal infinite-partition paths -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

local instance : MeasurableSpace XiInfinitePathSpace := borel _
local instance : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
local instance : MeasurableSpace XiPathSpace := borel _
local instance : BorelSpace XiPathSpace := ⟨rfl⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_infinitePartitionPathLaw_of_finite_projections
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (μ : ℕ → ProbabilityMeasure XiInfinitePathSpace)
    (h : ∀ I : Finset (ℕ × ℕ),
      let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
      let : MeasurableSpace Y := borel _
      let : BorelSpace Y := ⟨rfl⟩
      let ν : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
        isProbabilityMeasure_xiJointPathLaw Ξ⟩
      Tendsto (fun N => (μ N).map (I.restrict ∘ observeInfinitePartitionPathFamily))
        atTop (𝓝 (ν.map I.restrict))) :
    Tendsto μ atTop
      (𝓝 (⟨xiInfinitePartitionPathLaw Ξ, isProbabilityMeasure_xiInfinitePartitionPathLaw Ξ⟩ :
        ProbabilityMeasure XiInfinitePathSpace)) := by
  let A (i : ℕ × ℕ) := D (xiIntegerHorizon i.2) (XiPrefixState i.1)
  let : ∀ i, MeasurableSpace (A i) := fun _ => borel _
  let : ∀ i, BorelSpace (A i) := fun _ => ⟨rfl⟩
  let f := observeInfinitePartitionPathFamily
  have hf : Continuous f := continuous_observeInfinitePartitionPathFamily
  let P (i : ℕ × ℕ) := ↥(finiteMeshPaths (xiIntegerHorizon i.2) (XiPrefixState i.1))
  let : ∀ i, TopologicalSpace.SeparableSpace (P i) :=
    fun i => (isSeparable_finiteMeshPaths (xiIntegerHorizon i.2)).separableSpace
  let : ∀ i, SecondCountableTopology (P i) := fun _ => UniformSpace.secondCountable_of_separable _
  let Q := ∀ i, P i
  let : MeasurableSpace Q := inferInstanceAs (MeasurableSpace (∀ i, P i))
  let : BorelSpace Q := inferInstanceAs (BorelSpace (∀ i, P i))
  let g (q : Q) : XiPathSpace := fun i => (q i).val
  have hg : Continuous g := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let Z (p : ℝ≥0 → EInf) : Q := fun i =>
    ⟨xiPathFamily Ξ p i, xiCompactPath_mem_finiteMeshPaths Ξ i.1 (xiIntegerHorizon_pos i.2) p⟩
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    (measurable_xiCompactPath Ξ i.1 (xiIntegerHorizon_pos i.2)).subtype_mk
  let ν : ProbabilityMeasure XiInfinitePathSpace := ⟨xiInfinitePartitionPathLaw Ξ,
    isProbabilityMeasure_xiInfinitePartitionPathLaw Ξ⟩
  let ν' : ProbabilityMeasure Q := ⟨(xiProcessLaw Ξ).map Z, inferInstance⟩
  let η : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
    isProbabilityMeasure_xiJointPathLaw Ξ⟩
  have hη : ν'.map g = η := by
    apply Subtype.ext
    change ((xiProcessLaw Ξ).map Z).map g = (xiProcessLaw Ξ).map (xiPathFamily Ξ)
    rw [Measure.map_map hg.measurable hZ]
    rfl
  have hObs : Tendsto (fun N => (μ N).map f) atTop (𝓝 η) := by
    rw [← hη]
    apply tendsto_probabilityMeasure_of_finite_projections hg ν'
    intro I
    let Y := ∀ i : I, A i
    let : MeasurableSpace Y := borel _
    let : BorelSpace Y := ⟨rfl⟩
    change Tendsto (fun N => ((μ N).map f).map (I.restrict : XiPathSpace → Y))
      atTop (𝓝 ((ν'.map g).map I.restrict))
    rw [hη]
    have hpi : Measurable (I.restrict : XiPathSpace → Y) := I.continuous_restrict.measurable
    apply (h I).congr
    intro N
    exact Subtype.ext (Measure.map_map hpi hf.measurable).symm
  have hmap : ν.map f = η := Subtype.ext (map_xiInfinitePartitionPathLaw_observe Ξ)
  change Tendsto μ atTop (𝓝 ν)
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have hOpen : IsOpen[(inferInstance : TopologicalSpace XiPathSpace).induced f] U :=
    isInducing_observeInfinitePartitionPathFamily.eq_induced ▸ hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hOpen
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hObs hV
  rw [← hmap] at hm
  simpa only [ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable hV.measurableSet] using hm

end Rhone.Coalescent.ExchangeablePartition

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov
open External.RandomTrees.Skorokhod
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def populationInfiniteGridPath {N : ℕ} (c : ℝ)
    (w : ℕ → XiPrefixState N) : XiInfinitePathSpace :=
  fun h => extendPartitionPrefixPath N (integerGridPath c (xiIntegerHorizon_pos h) w)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_populationInfiniteGridPath {N : ℕ} (c : ℝ) :
    @Measurable (ℕ → XiPrefixState N) XiInfinitePathSpace _ (borel _)
      (populationInfiniteGridPath c) := by
  let W := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState N)
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let E (w : W) : XiInfinitePathSpace := fun h => extendPartitionPrefixPath N (w h)
  have hE : Measurable E := (continuous_pi fun h =>
    (continuous_extendPartitionPrefixPath (xiIntegerHorizon_pos h).le N).comp
      (continuous_apply h)).measurable
  exact hE.comp (measurable_integerGridPath_family xiIntegerHorizon xiIntegerHorizon_pos
    c id measurable_id)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem observe_populationInfiniteGridPath {N : ℕ} {c : ℝ} (hc : 0 < c)
    (w : ℕ → XiPrefixState N) (i : ℕ × ℕ) (hi : i.1 ≤ N) :
    observeInfinitePartitionPathFamily (populationInfiniteGridPath c w) i =
      populationGridPath c w i := by
  apply External.RandomTrees.Skorokhod.ext
  intro t
  change finitePartitionOfSetoid (restrictInf i.1 (extendPartitionPrefix N
      (finpartitionSetoid (integerGridPath c (xiIntegerHorizon_pos i.2) w t)))) =
    populationGridPath c w i t
  simp only [populationGridPath, dite_eq_left hi, integerGridPath_apply hc]
  rw [← restrictInf_restrictFinite hi, restrictInf_extendPartitionPrefix]
  change finitePartitionOfSetoid (Setoid.comap (Fin.castLEEmb hi) (finpartitionSetoid _)) = _
  rw [← finitePartitionOfSetoid_restrictAlong, finitePartitionOfSetoid_finpartitionSetoid]
  rfl

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_populationInfiniteGridPath_of_generator
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : ∀ n : ℕ, Tendsto (fun N => fun π σ : XiPrefixState n =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q)) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
    TendstoInDistribution (fun N => populationInfiniteGridPath (c N)) atTop
      (xiInfinitePartitionPathFamily Ξ) (fun N => (M N).populationAncestralLaw)
      (xiProcessLaw Ξ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  have hpop (N : ℕ) : Measurable (populationInfiniteGridPath (N := N) (c N)) :=
    measurable_populationInfiniteGridPath (c N)
  have hXi : Measurable (xiInfinitePartitionPathFamily Ξ) :=
    measurable_xiInfinitePartitionPathFamily Ξ
  refine ⟨fun N => (hpop N).aemeasurable, hXi.aemeasurable, ?_⟩
  let μ (N : ℕ) : ProbabilityMeasure XiInfinitePathSpace :=
    ⟨(M N).populationAncestralLaw.map (populationInfiniteGridPath (c N)), inferInstance⟩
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
  have hlim := tendstoInDistribution_populationGridPath_restrict_of_generator M c Ξ hc hc0 hG I
  apply hlim.tendsto.congr'
  filter_upwards [hc, eventually_ge_atTop (I.sup Prod.fst)] with N hN hI
  apply Subtype.ext
  change _ = ((M N).populationAncestralLaw.map (populationInfiniteGridPath (c N))).map
    (pI ∘ observeInfinitePartitionPathFamily)
  rw [Measure.map_map (hπ.comp hObs) (hpop N)]
  change (M N).populationAncestralLaw.map (fun w => I.restrict (populationGridPath (c N) w)) = _
  congr 1
  funext w i
  exact (observe_populationInfiniteGridPath hN w i.1 ((Finset.le_sup i.2).trans hI)).symm

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendstoInDistribution_populationInfiniteGridPath
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      let : MeasurableSpace XiInfinitePathSpace := borel _
      let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
      TendstoInDistribution (fun N => populationInfiniteGridPath (c N)) atTop
        (xiInfinitePartitionPathFamily Ξ) (fun N => (M N).populationAncestralLaw)
        (xiProcessLaw Ξ) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  exact ⟨Ξ, hfin, tendstoInDistribution_populationInfiniteGridPath_of_generator
    M c Ξ hc hc0 (fun n => hG (Fin n))⟩

end Rhone.MarkovChain.CanningsModel

end
