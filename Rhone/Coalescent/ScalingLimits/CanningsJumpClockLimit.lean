/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsDiscretePathLimit
public import Rhone.Coalescent.MohleSagitov.XiGenerator.CoordinateMeasure
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpPathLimit
public import Rhone.MarkovChain.JumpProcesses.Relabel

/-! # Coupled Cannings jump paths under the ordered moment criterion -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

namespace CanningsModel

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
variable {α : Type} [Fintype α] [DecidableEq α]

local notation "S" => Finpartition (univ : Finset α)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def ancestralChainForAll (M : ∀ N, CanningsModel N (Ω N))
    (β : Type) [Fintype β] [DecidableEq β] (N : ℕ) : FinChain (Finpartition (univ : Finset β)) :=
  if h : Fintype.card β ≤ N then (M N).ancestralChain β h
  else (M (Fintype.card β)).ancestralChain β le_rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_ancestral_finiteJumpClockPath_of_generator
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (R : RateChain S)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : Tendsto (fun N => fun π σ : S =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    {n k : ℕ} (e : Fin (n + 1) ≃ S) (x : S) :
    TendstoInDistribution (fun N =>
      ((ancestralChainForAll M α N).relabel e).finiteJumpClockPath (k := k) (c N) hT (e.symm x) e)
      atTop ((R.relabel e).finiteJumpClockPath (k := k) hT (e.symm x) e)
      (fun _ => jumpClockMeasure) jumpClockMeasure := by
  apply tendstoInDistribution_finiteJumpClockPath hT hc hc0 _ (e.symm x) e
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  refine (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG (e i)) (e j)).congr' ?_
  filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
  simp [FinChain.relabel, ancestralChainForAll, hN, ancestralChain_P, e.apply_eq_iff_eq]

open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_ancestral_finiteJumpClockPath_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L))
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    {n k : ℕ} (e : Fin (n + 1) ≃ S) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ), ∀ x : S,
      TendstoInDistribution (fun N =>
        ((ancestralChainForAll M α N).relabel e).finiteJumpClockPath (k := k) (c N) hT (e.symm x) e)
        atTop
        (((xiPartitionChain (α := α) Ξ).relabel e).finiteJumpClockPath (k := k) hT (e.symm x) e)
        (fun _ => jumpClockMeasure) jumpClockMeasure := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  exact ⟨Ξ, hfin, fun x =>
    tendsto_ancestral_finiteJumpClockPath_of_generator M c _ hc hc0 (hG α) hT e x⟩

end CanningsModel

end Rhone.MarkovChain
