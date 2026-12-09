/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.GlobalPartitionPathLimit
public import Rhone.Coalescent.Xi.InfiniteSkorokhodConvergence

/-! # A single Xi for both population path scaling limits -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Filter Finset MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open Rhone.Coalescent.MohleSagitov
open scoped NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
  [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem existsUnique_xi_full_population_limit
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃! Ξ : Measure RankedMass, ∃ _ : IsFiniteMeasure Ξ,
      (∀ (α : Type) [Fintype α] [DecidableEq α],
        Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q)) ∧
      (∀ F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
        (∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) →
        ∀ (r : ℕ) (_ : 0 < r) (g : FiniteCoalescentSimplex r → ℝ), Continuous g →
          (∫ x, g x ∂(F r : Measure _)) = ∫ p, xiWeightedCoordinate r g p ∂Ξ) ∧
      (∃ (D : ∀ n, FinChain (XiPrefixState n))
        (hD : ∀ {m n} (h : m ≤ n), (D n).Lumps (restrictAlong (Fin.castLE h)) (D m)),
        (∀ n, (D n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) ∧
        Tendsto (fun N => (M N).populationInfiniteDiscretePathProbabilityMeasure) atTop
          (𝓝 (⟨infiniteDiscretePartitionPathLaw D hD, inferInstance⟩ :
            ProbabilityMeasure (ℕ → EInf)))) ∧
      (a = 0 →
        let : MeasurableSpace XiInfinitePathSpace := borel _
        let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
        TendstoInDistribution (fun N => populationInfiniteGridPath (c N)) atTop
          (xiInfinitePartitionPathFamily Ξ) (fun N => (M N).populationAncestralLaw)
          (xiProcessLaw Ξ) ∧
        TendstoInDistribution (fun N => populationGlobalGridPath (c N)) atTop
          (xiGlobalPartitionPath Ξ) (fun N => (M N).populationAncestralLaw)
          (xiProcessLaw Ξ)) := by
  classical
  obtain ⟨Ξ, ⟨hfin, hG, hcoord⟩, huniq⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  choose D hP hrows using fun n =>
    exists_ancestralPathProbabilityMeasure_tendsto_of_generator M c
      (xiPartitionChain (α := Fin n) Ξ) a hc hca (hG (Fin n))
  let hD := fun {m n} h => xi_affine_transition_lumps Ξ a D hP (m := m) (n := n) h
  refine ⟨Ξ, ⟨hfin, hG, hcoord, ⟨D, hD, hP,
    tendsto_populationInfiniteDiscretePathProbabilityMeasure_of_rows M D hD hrows⟩, ?_⟩, ?_⟩
  · intro ha
    exact ⟨tendstoInDistribution_populationInfiniteGridPath_of_generator M c Ξ hc
      (ha ▸ hca) (fun n => hG (Fin n)),
      tendstoInDistribution_populationGlobalGridPath_of_generator M c Ξ hc
        (ha ▸ hca) (fun n => hG (Fin n))⟩
  · rintro Ξ' ⟨hfin', hG', hcoord', _⟩
    exact huniq Ξ' ⟨hfin', hG', hcoord'⟩

end Rhone.MarkovChain.CanningsModel
