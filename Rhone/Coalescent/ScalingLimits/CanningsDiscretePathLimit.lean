/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.TransitionLimits
public import Rhone.Coalescent.MohleSagitov.XiGenerator.CoordinateMeasure
public import Rhone.MarkovChain.PathConvergence.DiscretePathWeakLimit

/-! # Discrete generation paths of Cannings ancestral chains -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent.MohleSagitov

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "S" => Finpartition (univ : Finset α)

local instance : TopologicalSpace S := ⊥
local instance : DiscreteTopology S := ⟨rfl⟩
local instance : MeasurableSpace S := ⊤
local instance : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
local instance : BorelSpace S := ⟨borel_eq_top_of_discrete.symm⟩

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_ancestralPathProbabilityMeasure_tendsto_of_generator
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (R : RateChain S) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hG : Tendsto (fun N => fun π σ : S =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q)) :
    ∃ D : FinChain S, D.P = 1 + a • R.Q ∧ ∀ x : S,
      Tendsto (fun N => if h : Fintype.card α ≤ N then
        ((M N).ancestralChain α h).pathProbabilityMeasure x else D.pathProbabilityMeasure x)
        atTop (𝓝 (D.pathProbabilityMeasure x)) := by
  let P (N : ℕ) := (M N).ancestralMatrix α
  have hlim := tendsto_transition_of_generator_limit P c R.Q a hc hca
    (fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG i) j)
  have hrow (i : S) : ∀ᶠ N in atTop, ∑ j, P N i j = 1 := by
    filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
    exact (M N).ancestralMatrix_row_sum hN i
  let D := finChainOfMatrixLimit P (1 + a • R.Q)
    (fun N i j => (M N).ancestralMatrix_nonneg i j) hrow hlim
  let Cs (N : ℕ) : FinChain S := if h : Fintype.card α ≤ N then (M N).ancestralChain α h else D
  refine ⟨D, rfl, fun x => ?_⟩
  have hCs (i j : S) : Tendsto (fun N => (Cs N).P i j) atTop (𝓝 (D.P i j)) := by
    apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j).congr'
    filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
    simp [Cs, hN, P, ancestralChain_P]
  apply (FinChain.tendsto_pathProbabilityMeasure Cs D hCs x).congr
  intro N
  by_cases h : Fintype.card α ≤ N <;> simp [Cs, h]

open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendsto_discreteGenerationPath_allSamples
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ), ∀ n : ℕ,
      ∃ D : FinChain (Finpartition (univ : Finset (Fin n))),
        D.P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q ∧
        ∀ x : Finpartition (univ : Finset (Fin n)),
          Tendsto (fun N => if h : Fintype.card (Fin n) ≤ N then
            ((M N).ancestralChain (Fin n) h).pathProbabilityMeasure x else
              D.pathProbabilityMeasure x) atTop (𝓝 (D.pathProbabilityMeasure x)) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  refine ⟨Ξ, hfin, fun n => ?_⟩
  exact exists_ancestralPathProbabilityMeasure_tendsto_of_generator
    M c (xiPartitionChain (α := Fin n) Ξ) a hc hca (hG (Fin n))

end Rhone.MarkovChain.CanningsModel
