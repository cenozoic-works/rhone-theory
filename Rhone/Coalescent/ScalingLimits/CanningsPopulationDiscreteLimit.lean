/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsDiscretePathLimit
public import Rhone.Coalescent.ScalingLimits.CanningsPopulationPathLaw
public import Rhone.Coalescent.ExchangeablePartition.DiscreteSamplePathFamily

/-! # Joint discrete generation limits from one Cannings population trajectory -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

local instance (n : ℕ) : TopologicalSpace (XiPrefixState n) := ⊥
local instance (n : ℕ) : DiscreteTopology (XiPrefixState n) := ⟨rfl⟩
local instance (n : ℕ) : BorelSpace (XiPrefixState n) := ⟨borel_eq_top_of_discrete.symm⟩

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
def populationDiscretePath {N : ℕ} (w : ℕ → XiPrefixState N) : DiscreteSamplePathSpace :=
  fun i => if h : i.1 ≤ N then restrictAlong (Fin.castLE h) (w i.2) else ⊥

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem measurable_populationDiscretePath (N : ℕ) :
    Measurable (populationDiscretePath (N := N)) := by
  apply Measurable.of_eval
  intro i
  unfold populationDiscretePath
  split
  · rename_i h
    exact (Measurable.of_discrete (f := restrictAlong (Fin.castLE h))).comp
      (measurable_pi_apply i.2)
  · exact measurable_const

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem populationDiscretePath_restrict {N : ℕ} (I : Finset (ℕ × ℕ))
    (h : discreteSampleBound I ≤ N) :
    I.restrict ∘ populationDiscretePath = discreteSampleObservation I h := by
  funext w i
  exact dite_eq_left ((Finset.le_sup (f := Prod.fst) i.2).trans h)

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
noncomputable def populationDiscretePathProbabilityMeasure {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) : ProbabilityMeasure DiscreteSamplePathSpace :=
  ⟨M.populationAncestralLaw.map populationDiscretePath,
    (Measure.isProbabilityMeasure_map_iff (measurable_populationDiscretePath N).aemeasurable).mpr
      inferInstance⟩

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xi_affine_transition_lumps (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (a : ℝ)
    (D : ∀ n, FinChain (XiPrefixState n))
    (hD : ∀ n, (D n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q)
    {m n : ℕ} (h : m ≤ n) :
    (D n).Lumps (restrictAlong (Fin.castLE h)) (D m) := by
  classical
  intro x t
  have hQ := xiPartitionChain_lumps_restrictAlong Ξ (Fin.castLEEmb h) x t
  simp only [Fin.coe_castLEEmb] at hQ
  simp only [hD, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, mem_filter, mem_univ,
    true_and]
  exact congrArg (fun z : ℝ => (if restrictAlong (Fin.castLE h) x = t then 1 else 0) + a * z) hQ

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_populationDiscretePathProbabilityMeasure
    (M : ∀ N, CanningsModel N (Ω N)) (D : ∀ n, FinChain (XiPrefixState n))
    (hD : ∀ {m n} (h : m ≤ n), (D n).Lumps (restrictAlong (Fin.castLE h)) (D m))
    (hlim : ∀ n, ∀ x : XiPrefixState n,
      Tendsto (fun N => if h : Fintype.card (Fin n) ≤ N then
        ((M N).ancestralChain (Fin n) h).pathProbabilityMeasure x
          else (D n).pathProbabilityMeasure x) atTop (𝓝 ((D n).pathProbabilityMeasure x))) :
    Tendsto (fun N => (M N).populationDiscretePathProbabilityMeasure) atTop
      (𝓝 (⟨discreteSamplePathLaw D hD, inferInstance⟩ :
        ProbabilityMeasure DiscreteSamplePathSpace)) := by
  let μ (N : ℕ) := (M N).populationDiscretePathProbabilityMeasure
  let ν : ProbabilityMeasure DiscreteSamplePathSpace := ⟨discreteSamplePathLaw D hD, inferInstance⟩
  have hcompact : IsCompact (Set.univ : Set (ProbabilityMeasure DiscreteSamplePathSpace)) :=
    isCompact_univ
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => Set.mem_univ _)
  intro η _ hη
  apply ProbabilityMeasure.toMeasure_injective
  apply IsProjectiveLimit.unique (P := discreteSampleMarginal D) ?_
    (discreteSamplePathLaw_projective D hD)
  intro I
  let K := discreteSampleBound I
  let Y := ∀ i : I, XiPrefixState i.1.1
  let f : DiscreteSamplePathSpace → Y := I.restrict
  let g : (ℕ → XiPrefixState K) → Y := discreteSampleObservation I le_rfl
  have hf : Continuous f := I.continuous_restrict
  have hg : Continuous g := continuous_pi fun i => continuous_of_discreteTopology.comp
    (continuous_apply i.1.2)
  let ρ : ProbabilityMeasure Y := ((D K).pathProbabilityMeasure ⊥).map g
  have hproj : Tendsto (fun N => (μ N).map f) atTop (𝓝 ρ) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hlim K ⊥) hg
    apply h.congr'
    filter_upwards [eventually_ge_atTop K] with N hKN
    have hcard : Fintype.card (Fin K) ≤ N := by simpa only [Fintype.card_fin] using hKN
    simp only [dite_eq_left hcard]
    apply Subtype.ext
    symm
    change ((M N).populationAncestralLaw.map populationDiscretePath).map f =
      (((M N).ancestralChain (Fin K) hcard).pathLaw ⊥).map g
    rw [Measure.map_map hf.measurable (measurable_populationDiscretePath N),
      show f ∘ populationDiscretePath = discreteSampleObservation I hKN from
        populationDiscretePath_restrict I hKN, ← discreteSampleObservation_comp_prefix I le_rfl hKN]
    rw [← Measure.map_map (measurable_discreteSampleObservation I le_rfl)]
    · rw [map_populationAncestralLaw_prefix (M N) hKN]
    · exact Measurable.of_eval fun t =>
        (Measurable.of_discrete (f := restrictAlong (Fin.castLE hKN))).comp (measurable_pi_apply t)
  have hlimit : Tendsto (fun p : ProbabilityMeasure DiscreteSamplePathSpace => p.map f)
      (Filter.map μ atTop) (𝓝 ρ) := by
    rw [tendsto_map'_iff]
    exact hproj
  have he : η.map f = ρ := eq_of_nhds_neBot
    (hη.map (ProbabilityMeasure.continuous_map hf).continuousAt hlimit)
  exact congrArg ProbabilityMeasure.toMeasure he

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendsto_populationDiscretePathProbabilityMeasure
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
      Tendsto (fun N => (M N).populationDiscretePathProbabilityMeasure) atTop
        (𝓝 (⟨discreteSamplePathLaw D hD, inferInstance⟩ :
          ProbabilityMeasure DiscreteSamplePathSpace)) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  choose D hD hlim using fun n =>
    exists_ancestralPathProbabilityMeasure_tendsto_of_generator M c
      (xiPartitionChain (α := Fin n) Ξ) a hc hca (hG (Fin n))
  let hL := fun {m n} h => xi_affine_transition_lumps Ξ a D hD (m := m) (n := n) h
  exact ⟨Ξ, hfin, D, hL, fun n => hG (Fin n), hD,
    tendsto_populationDiscretePathProbabilityMeasure M D hL hlim⟩

end Rhone.MarkovChain.CanningsModel
