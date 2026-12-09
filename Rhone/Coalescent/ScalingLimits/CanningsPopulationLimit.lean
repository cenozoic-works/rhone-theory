/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsPopulationProjection
public import Rhone.Probability.WeakConvergence.ProductWeakLimit

/-! # Joint Cannings convergence for all prefixes and positive integer horizons -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology MeasureTheory
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov
open External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
variable [∀ n, MetricSpace (XiPrefixState n)]

/--
Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552; schweinsberg2000, sec. 3, Prop. 12, pp. 11–12.
-/
theorem tendstoInDistribution_populationGridPath_of_generator
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : ∀ n : ℕ, Tendsto (fun N => fun π σ : XiPrefixState n =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q)) :
    let : MeasurableSpace XiPathSpace := borel _
    let : BorelSpace XiPathSpace := ⟨rfl⟩
    TendstoInDistribution (fun N => populationGridPath (c N)) atTop (xiPathFamily Ξ)
      (fun N => (M N).populationAncestralLaw) (xiProcessLaw Ξ) := by
  let A (i : ℕ × ℕ) := D (xiIntegerHorizon i.2) (XiPrefixState i.1)
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let : ∀ i, MeasurableSpace (A i) := fun _ => borel _
  let : ∀ i, BorelSpace (A i) := fun _ => ⟨rfl⟩
  let P (i : ℕ × ℕ) := ↥(finiteMeshPaths (xiIntegerHorizon i.2) (XiPrefixState i.1))
  let : ∀ i, TopologicalSpace.SeparableSpace (P i) :=
    fun i => (isSeparable_finiteMeshPaths (xiIntegerHorizon i.2)).separableSpace
  let : ∀ i, SecondCountableTopology (P i) := fun _ => UniformSpace.secondCountable_of_separable _
  let Q := ∀ i, P i
  let : MeasurableSpace Q := inferInstanceAs (MeasurableSpace (∀ i, P i))
  let : BorelSpace Q := inferInstanceAs (BorelSpace (∀ i, P i))
  let f (q : Q) : XiPathSpace := fun i => (q i).val
  have hf : Continuous f := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let Z (p : ℝ≥0 → EInf) : Q := fun i =>
    ⟨xiPathFamily Ξ p i, xiCompactPath_mem_finiteMeshPaths Ξ i.1 (xiIntegerHorizon_pos i.2) p⟩
  have hZ : Measurable Z :=
    Measurable.of_eval fun i =>
      (measurable_xiCompactPath Ξ i.1 (xiIntegerHorizon_pos i.2)).subtype_mk
  have hPopMeas (N : ℕ) :
      AEMeasurable (populationGridPath (c N)) (M N).populationAncestralLaw :=
    (measurable_populationGridPath (c N)).aemeasurable
  have hXiMeas : AEMeasurable (xiPathFamily Ξ) (xiProcessLaw Ξ) :=
    (measurable_xiPathFamily Ξ).aemeasurable
  refine ⟨hPopMeas, hXiMeas, ?_⟩
  let μ (N : ℕ) : ProbabilityMeasure XiPathSpace :=
    ⟨(M N).populationGridPathLaw (c N), isProbabilityMeasure_populationGridPathLaw (M N) (c N)⟩
  let ν : ProbabilityMeasure Q := ⟨(xiProcessLaw Ξ).map Z, inferInstance⟩
  let η : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
    isProbabilityMeasure_xiJointPathLaw Ξ⟩
  have hη : ν.map f = η := by
    apply Subtype.ext
    change ((xiProcessLaw Ξ).map Z).map f = (xiProcessLaw Ξ).map (xiPathFamily Ξ)
    rw [Measure.map_map hf.measurable hZ]
    rfl
  change Tendsto μ atTop (𝓝 η)
  rw [← hη]
  apply tendsto_probabilityMeasure_of_finite_projections hf ν μ
  intro I
  let Y := ∀ i : I, A i
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  change Tendsto (fun N => (μ N).map (I.restrict : XiPathSpace → Y)) atTop
    (𝓝 ((ν.map f).map I.restrict))
  rw [hη]
  have hproj : Measurable (I.restrict : XiPathSpace → Y) := I.continuous_restrict.measurable
  have hlim := tendstoInDistribution_populationGridPath_restrict_of_generator
    M c Ξ hc hc0 hG I
  have hEnd : η.map I.restrict =
      (⟨(xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)),
        inferInstance⟩ : ProbabilityMeasure Y) :=
    Subtype.ext (Measure.map_map hproj (measurable_xiPathFamily Ξ))
  rw [hEnd]
  apply hlim.tendsto.congr'
  exact Eventually.of_forall fun N => Subtype.ext
    (Measure.map_map hproj (measurable_populationGridPath (c N))).symm

/--
Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552; schweinsberg2000, sec. 3, Prop. 12, pp. 11–12.
-/
theorem exists_xi_tendstoInDistribution_populationGridPath
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      let : MeasurableSpace XiPathSpace := borel _
      let : BorelSpace XiPathSpace := ⟨rfl⟩
      TendstoInDistribution (fun N => populationGridPath (c N)) atTop (xiPathFamily Ξ)
        (fun N => (M N).populationAncestralLaw) (xiProcessLaw Ξ) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  exact ⟨Ξ, hfin, tendstoInDistribution_populationGridPath_of_generator M c Ξ hc hc0
    (fun n => hG (Fin n))⟩

end Rhone.MarkovChain.CanningsModel
