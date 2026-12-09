/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Monotone
public import Rhone.Coalescent.TwoTypeAncestry.TypedGridFDD
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridTransfer
public import Rhone.Coalescent.TwoTypeAncestry.StationarySampleSkorokhod
public import Rhone.Coalescent.TwoTypeAncestry.ZeroHereditySkorokhod
public import Rhone.MarkovChain.PathConvergence.SingleChangeGridLimit

/-! # Stationary J1 convergence for samples with at most two labels -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

private theorem smallSample_eq_bot_or_top (hcard : Fintype.card α ≤ 2) (π : Parts) :
    π = ⊥ ∨ π = ⊤ := by
  by_cases h : π.parts.card ≤ 1
  · exact Or.inr (finpartition_eq_top_of_card_parts_le_one π h)
  have htwo : π.parts.card = 2 := by
    have hle : π.parts.card ≤ Fintype.card α := by simpa using π.card_parts_le_card
    omega
  obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp htwo
  have hA : A ∈ π.parts := by rw [hparts]; simp
  have hB : B ∈ π.parts := by rw [hparts]; simp
  have hsum := π.sum_card_parts
  rw [hparts, sum_insert (by simpa using hAB), sum_singleton, card_univ] at hsum
  have hApos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hA))
  have hBpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hB))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
  left
  apply le_antisymm _ bot_le
  intro C hC
  rw [hparts, mem_insert, mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact ⟨{a}, Finpartition.mem_bot_iff.mpr ⟨a, mem_univ _, rfl⟩, ha.le⟩
  · exact ⟨{b}, Finpartition.mem_bot_iff.mpr ⟨b, mem_univ _, rfl⟩, hb.le⟩

private theorem gridChangeIndices_card_le_one_of_smallSample (hcard : Fintype.card α ≤ 2)
    {f : ℕ → Parts} (hf : Monotone f) (m : ℕ) : (gridChangeIndices f m).card ≤ 1 := by
  have hchange (i : ℕ) (hi : i ∈ gridChangeIndices f m) : f i = ⊥ ∧ f (i + 1) = ⊤ := by
    have hn := (mem_gridChangeIndices.mp hi).2
    have hle := hf (Nat.le_succ i)
    exact ⟨(smallSample_eq_bot_or_top hcard (f i)).resolve_right
      (fun he => hn (le_antisymm hle (he ▸ le_top))),
      (smallSample_eq_bot_or_top hcard (f (i + 1))).resolve_left
        (fun he => hn (le_antisymm hle (he ▸ bot_le)))⟩
  have hno (i j : ℕ) (hi : i ∈ gridChangeIndices f m) (hj : j ∈ gridChangeIndices f m)
      (hij : i < j) : False := by
    have hle := hf (Nat.succ_le_of_lt hij)
    rw [(hchange i hi).2, (hchange j hj).1] at hle
    exact (mem_gridChangeIndices.mp hi).2 (by
      rw [(hchange i hi).1, (hchange i hi).2]
      exact le_antisymm bot_le hle)
  exact Finset.card_le_one.mpr fun i hi j hj =>
    le_antisymm (le_of_not_gt (fun h => hno j i hj hi h)) (le_of_not_gt (fun h => hno i j hi hj h))

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "c" => fun N : ℕ => (N : ℝ) * ε N

theorem tendsto_twoTypeStationaryGridProbability_of_card_le_two
    (hcard : Fintype.card α ≤ 2) (hT : 0 < T) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    Tendsto (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT)
      atTop (𝓝 ((lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
        |>.pathProbabilityMeasure ⊥ hT)) := by
  apply tendsto_twoTypeStationaryGridProbability_of_quiet w ρ ε hw hρ hε u hu₀ husum hu
    hT hφ hr hwlim hρlim hc hεpos
  let P := twoTypeQuietPartitionProbability (α := α) w ρ ε hw hρ hε u hu₀ hu
  have hcpos : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [hεpos, eventually_ge_atTop 1] with N he hN
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  have hmono (N : ℕ) : ∀ᵐ p ∂(P N).toMeasure, Monotone p := by
    have hm : Measurable (fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition) :=
      Measurable.of_eval fun i =>
        (Measurable.of_discrete (f := fun s : TwoTypeLineageState N α => s.partition)).comp
          (measurable_pi_apply i)
    let A := twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu N
    rw [show (P N).toMeasure = (A.pathLaw (TwoTypeLineageState.quiet ⊥)).map
        (fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition) from rfl, ae_map_iff
      hm.aemeasurable]
    · exact TwoTypeAugmented.chainForAll_ae_monotone_partition (w N) (ρ N) (ε N)
        (hw N) (hρ N) (hε N) _ (TwoTypeLineageState.quiet ⊥)
    · change MeasurableSet {f : ℕ → Parts | Monotone f}
      rw [show {f : ℕ → Parts | Monotone f} =
        ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≤ j), {f : ℕ → Parts | f i ≤ f j} by ext f; simp [Monotone]]
      have hle : MeasurableSet {z : Parts × Parts | z.1 ≤ z.2} :=
        (Set.toFinite _).measurableSet
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => ?_
      have hm : Measurable (fun f : ℕ → Parts => (f i, f j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hm hle
  refine tendsto_integerGridPath_of_monotone_singleChange hT c hcpos P hmono
    (fun N => (hmono N).mono fun _ hf => gridChangeIndices_card_le_one_of_smallSample hcard hf _)
    _ _ ?_
  intro m t ht z
  exact tendsto_twoTypeQuietGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu husum
    hφ hr hwlim hρlim hc hεpos η hη hT t ht z

local notation "Part3" => Finpartition (univ : Finset (Fin 3))

theorem exists_twoTypeStationaryGrid_weak_limit_iff_small_sample_or_zero_heredity
    [MetricSpace Part3] [SecondCountableTopology Part3] [BorelSpace Part3]
    [MeasurableSpace (D T Part3)] [BorelSpace (D T Part3)]
    (hT : 0 < T) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    (∃ ν : ProbabilityMeasure (D T Parts),
      Tendsto (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT)
        atTop (𝓝 ν)) ↔ Fintype.card α ≤ 2 ∨ r = 0 := by
  constructor
  · rintro ⟨ν, hν⟩
    by_contra! h
    have hp : 0 < r := lt_of_le_of_ne hr h.2.symm
    exact not_tendsto_twoTypeStationaryGridProbability_of_card_ge_three w ρ ε hw hρ hε
      u hu₀ husum hu hφ hp η.property hT (by omega) hwlim hρlim hc hεpos hη ν hν
  · rintro (hsmall | rfl)
    · exact ⟨_, tendsto_twoTypeStationaryGridProbability_of_card_le_two w ρ ε hw hρ hε
        u hu₀ hu hsmall hT hφ hr husum hwlim hρlim hc hεpos η hη⟩
    · exact ⟨_, tendsto_twoTypeStationaryGridProbability_zeroHeredity w ρ ε hw hρ hε
        u hu₀ hu hT hφ husum hwlim hρlim hc hεpos η hη⟩

end Rhone.Coalescent
