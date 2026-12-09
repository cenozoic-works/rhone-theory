/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsPopulationDiscreteLimit
public import Rhone.Coalescent.ExchangeablePartition.PartitionPrefixMetric

/-! # Weak convergence on literal discrete infinite-partition paths -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory Topology
open Rhone.MarkovChain
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

local instance discreteXiPathPrefixTopology (n : ℕ) : TopologicalSpace (XiPrefixState n) := ⊥
local instance discreteXiPathPrefixDiscrete (n : ℕ) : DiscreteTopology (XiPrefixState n) := ⟨rfl⟩
local instance discreteXiPathPrefixBorel (n : ℕ) : BorelSpace (XiPrefixState n) :=
  ⟨borel_eq_top_of_discrete.symm⟩
local instance discreteXiPathSetoidTopology (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance discreteXiPathSetoidDiscrete (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem continuous_observeDiscretePartitionPath : Continuous observeDiscretePartitionPath := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology :
    Continuous (finitePartitionOfSetoid (n := i.1))).comp
      ((continuous_restrictInf i.1).comp (continuous_apply i.2))

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem isInducing_observeDiscretePartitionPath : IsInducing observeDiscretePartitionPath := by
  apply isInducing_iff_nhds.mpr
  intro p
  apply le_antisymm
  · exact (continuous_observeDiscretePartitionPath.tendsto p).le_comap
  · rw [← Filter.map_id (f := Filter.comap observeDiscretePartitionPath
      (𝓝 (observeDiscretePartitionPath p)))]
    apply tendsto_pi_nhds.mpr
    intro t
    apply tendsto_partitionPrefix_iff.mpr
    intro n
    have h : Tendsto (fun q : DiscreteSamplePathSpace => finpartitionSetoid (q (n, t)))
        (𝓝 (observeDiscretePartitionPath p)) (𝓝 (restrictInf n (p t))) := by
      have hproj : Continuous (fun q : DiscreteSamplePathSpace => q (n, t)) :=
        continuous_apply (n, t)
      have hcont := (continuous_of_discreteTopology :
        Continuous (finpartitionSetoid (n := n))).comp hproj
      simpa only [Function.comp_def, observeDiscretePartitionPath,
        finpartitionSetoid_finitePartitionOfSetoid] using
          hcont.tendsto (observeDiscretePartitionPath p)
    have he : (fun q : DiscreteSamplePathSpace => finpartitionSetoid (q (n, t))) ∘
        observeDiscretePartitionPath = fun w : ℕ → EInf => restrictInf n (w t) := by
      funext w
      exact finpartitionSetoid_finitePartitionOfSetoid _
    change Tendsto (fun w : ℕ → EInf => restrictInf n (w t)) _ _
    rw [← he]
    exact h.comp (tendsto_comap : Tendsto observeDiscretePartitionPath _ _)

private theorem tendsto_discreteSampleProbabilityMeasure_of_eventualProjections
    {μ ν : ℕ → ProbabilityMeasure DiscreteSamplePathSpace}
    {ρ : ProbabilityMeasure DiscreteSamplePathSpace}
    (hν : Tendsto ν atTop (𝓝 ρ))
    (h : ∀ I : Finset (ℕ × ℕ), ∀ᶠ N in atTop, (μ N).map I.restrict = (ν N).map I.restrict) :
    Tendsto μ atTop (𝓝 ρ) := by
  have hc : IsCompact (Set.univ : Set (ProbabilityMeasure DiscreteSamplePathSpace)) :=
    isCompact_univ
  apply hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ => Set.mem_univ _)
  intro η _ hη
  apply ProbabilityMeasure.toMeasure_injective
  apply IsProjectiveLimit.unique
    (P := fun I => (ρ : Measure DiscreteSamplePathSpace).map I.restrict) ?_ (fun _ => rfl)
  intro I
  let f : DiscreteSamplePathSpace → ∀ i : I, XiPrefixState i.1.1 := I.restrict
  have hf : Continuous f := I.continuous_restrict
  have hlim := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hf).congr'
    ((h I).mono fun _ hN => hN.symm)
  have ht : Tendsto (fun p : ProbabilityMeasure DiscreteSamplePathSpace => p.map f)
      (Filter.map μ atTop) (𝓝 (ρ.map f)) := by
    rw [tendsto_map'_iff]
    exact hlim
  exact congrArg ProbabilityMeasure.toMeasure
    (eq_of_nhds_neBot (hη.map (ProbabilityMeasure.continuous_map hf).continuousAt ht))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem tendsto_infiniteDiscretePartitionProbabilityMeasure_of_observe
    {μ : ℕ → ProbabilityMeasure (ℕ → EInf)} {ν : ProbabilityMeasure (ℕ → EInf)}
    (h : Tendsto (fun N => (μ N).map observeDiscretePartitionPath) atTop
      (𝓝 (ν.map observeDiscretePartitionPath))) : Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have hp : IsOpen[(inferInstance : TopologicalSpace DiscreteSamplePathSpace).induced
      observeDiscretePartitionPath] U :=
    isInducing_observeDiscretePartitionPath.eq_induced ▸ hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hp
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV
  simpa only [ProbabilityMeasure.map_apply' _ measurable_observeDiscretePartitionPath.aemeasurable
    hV.measurableSet] using hm

end Rhone.Coalescent.ExchangeablePartition

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

local instance discreteXiPathPrefixTopology (n : ℕ) : TopologicalSpace (XiPrefixState n) := ⊥
local instance discreteXiPathPrefixDiscrete (n : ℕ) : DiscreteTopology (XiPrefixState n) := ⟨rfl⟩
local instance discreteXiPathPrefixBorel (n : ℕ) : BorelSpace (XiPrefixState n) :=
  ⟨borel_eq_top_of_discrete.symm⟩

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
@[instance_reducible]
noncomputable def populationInfiniteDiscretePath {N : ℕ} (w : ℕ → XiPrefixState N) : ℕ → EInf :=
  fun t => extendPartitionPrefix N (finpartitionSetoid (w t))

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem measurable_populationInfiniteDiscretePath (N : ℕ) :
    Measurable (populationInfiniteDiscretePath (N := N)) :=
  Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := extendPartitionPrefix N ∘ finpartitionSetoid)).comp
      (measurable_pi_apply t)

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem observe_populationInfiniteDiscretePath {N : ℕ} (w : ℕ → XiPrefixState N)
    (i : ℕ × ℕ) (hi : i.1 ≤ N) :
    observeDiscretePartitionPath (populationInfiniteDiscretePath w) i =
      populationDiscretePath w i := by
  change finitePartitionOfSetoid (restrictInf i.1
      (extendPartitionPrefix N (finpartitionSetoid (w i.2)))) = _
  rw [← restrictInf_restrictFinite hi, restrictInf_extendPartitionPrefix]
  change finitePartitionOfSetoid (Setoid.comap (Fin.castLEEmb hi) (finpartitionSetoid _)) = _
  rw [← finitePartitionOfSetoid_restrictAlong, finitePartitionOfSetoid_finpartitionSetoid]
  simp only [populationDiscretePath, dite_eq_left hi, Fin.coe_castLEEmb]

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
noncomputable def populationInfiniteDiscretePathProbabilityMeasure
    {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    ProbabilityMeasure (ℕ → EInf) :=
  ⟨M.populationAncestralLaw.map populationInfiniteDiscretePath,
    (Measure.isProbabilityMeasure_map_iff
      (measurable_populationInfiniteDiscretePath N).aemeasurable).mpr inferInstance⟩

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_populationInfiniteDiscretePathProbabilityMeasure
    (M : ∀ N, CanningsModel N (Ω N)) (D : ∀ n, FinChain (XiPrefixState n))
    (hD : ∀ {m n} (h : m ≤ n), (D n).Lumps (restrictAlong (Fin.castLE h)) (D m))
    (hlim : Tendsto (fun N => (M N).populationDiscretePathProbabilityMeasure) atTop
      (𝓝 (⟨discreteSamplePathLaw D hD, inferInstance⟩ :
        ProbabilityMeasure DiscreteSamplePathSpace))) :
    Tendsto (fun N => (M N).populationInfiniteDiscretePathProbabilityMeasure) atTop
      (𝓝 (⟨infiniteDiscretePartitionPathLaw D hD, inferInstance⟩ :
        ProbabilityMeasure (ℕ → EInf))) := by
  let η : ProbabilityMeasure (ℕ → EInf) := ⟨infiniteDiscretePartitionPathLaw D hD, inferInstance⟩
  let ρ : ProbabilityMeasure DiscreteSamplePathSpace := ⟨discreteSamplePathLaw D hD, inferInstance⟩
  have hη : η.map observeDiscretePartitionPath = ρ :=
    Subtype.ext (map_infiniteDiscretePartitionPathLaw_observe D hD)
  apply tendsto_infiniteDiscretePartitionProbabilityMeasure_of_observe
  change Tendsto (fun N => ((M N).populationInfiniteDiscretePathProbabilityMeasure).map
    observeDiscretePartitionPath) atTop (𝓝 (η.map observeDiscretePartitionPath))
  rw [hη]
  apply tendsto_discreteSampleProbabilityMeasure_of_eventualProjections hlim
  intro I
  let f : DiscreteSamplePathSpace → ∀ i : I, XiPrefixState i.1.1 := I.restrict
  have hf : Measurable f := I.measurable_restrict
  filter_upwards [eventually_ge_atTop (I.sup Prod.fst)] with N hN
  apply Subtype.ext
  change (((M N).populationAncestralLaw.map populationInfiniteDiscretePath).map
      observeDiscretePartitionPath).map f =
    ((M N).populationAncestralLaw.map populationDiscretePath).map f
  rw [Measure.map_map measurable_observeDiscretePartitionPath
      (measurable_populationInfiniteDiscretePath N),
    Measure.map_map hf (measurable_observeDiscretePartitionPath.comp
      (measurable_populationInfiniteDiscretePath N)),
    Measure.map_map hf (measurable_populationDiscretePath N)]
  congr 1
  funext w i
  exact observe_populationInfiniteDiscretePath w i.1 ((Finset.le_sup i.2).trans hN)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_populationInfiniteDiscretePathProbabilityMeasure_of_rows
    (M : ∀ N, CanningsModel N (Ω N)) (D : ∀ n, FinChain (XiPrefixState n))
    (hD : ∀ {m n} (h : m ≤ n), (D n).Lumps (restrictAlong (Fin.castLE h)) (D m))
    (hlim : ∀ n, ∀ x : XiPrefixState n,
      Tendsto (fun N => if h : Fintype.card (Fin n) ≤ N then
        ((M N).ancestralChain (Fin n) h).pathProbabilityMeasure x
          else (D n).pathProbabilityMeasure x) atTop (𝓝 ((D n).pathProbabilityMeasure x))) :
    Tendsto (fun N => (M N).populationInfiniteDiscretePathProbabilityMeasure) atTop
      (𝓝 (⟨infiniteDiscretePartitionPathLaw D hD, inferInstance⟩ :
        ProbabilityMeasure (ℕ → EInf))) :=
  tendsto_populationInfiniteDiscretePathProbabilityMeasure M D hD
    (tendsto_populationDiscretePathProbabilityMeasure M D hD hlim)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendsto_populationInfiniteDiscretePathProbabilityMeasure
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ) (D : ∀ n, FinChain (XiPrefixState n))
      (hD : ∀ {m n} (h : m ≤ n), (D n).Lumps (restrictAlong (Fin.castLE h)) (D m)),
      (∀ n, Tendsto (fun N => fun π σ : XiPrefixState n =>
        ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q)) ∧
      (∀ n, (D n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) ∧
      Tendsto (fun N => (M N).populationInfiniteDiscretePathProbabilityMeasure) atTop
        (𝓝 (⟨infiniteDiscretePartitionPathLaw D hD, inferInstance⟩ :
          ProbabilityMeasure (ℕ → EInf))) := by
  obtain ⟨Ξ, hfin, D, hD, hG, hP, hlim⟩ :=
    exists_xi_tendsto_populationDiscretePathProbabilityMeasure M c a hc hca hordered
  exact ⟨Ξ, hfin, D, hD, hG, hP,
    tendsto_populationInfiniteDiscretePathProbabilityMeasure M D hD hlim⟩

end Rhone.MarkovChain.CanningsModel
