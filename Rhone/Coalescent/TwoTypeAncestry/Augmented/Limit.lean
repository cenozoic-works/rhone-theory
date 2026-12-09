/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Quiet
public import Rhone.Coalescent.TwoTypeAncestry.ExcursionAggregation
public import Rhone.Coalescent.TwoTypeAncestry.GenealogyComposition

/-! # The two-type coalescent limit from fixed-word conditional ancestry -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Matrix Rhone.MarkovChain
open Rhone.MarkovChain.DiscreteProcess Rhone.MarkovChain.TwoTypeLineageState
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Partitions" => Finpartition (univ : Finset α)

section Model

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (π₀ : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π₀ N j)
  (hπ : ∀ N, π₀ N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N)
    (hw N) (hρ N) (hε N)).P = π₀ N)

noncomputable def twoTypeAugmentedChain (N : ℕ) : FinChain (TwoTypeLineageState N α) :=
  TwoTypeAugmented.chainForAll (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
    ((twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
      (π₀ N) (hπ₀ N) (hπ N))

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε π₀ hπ₀ hπ

theorem tendsto_twoTypeAugmented_genealogy_fdd_of_fixed_words
    (hπsum : ∀ N, ∑ j, π₀ N j = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ)))
    (hword : ∀ i j : Partitions, i ≠ j → ∀ v,
      0 < (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v} →
      Tendsto (fun N => excursionWordEntry ((A N).pathLaw (quiet i))
        (fun s => s.count.val) (quiet j) v.reverse) atTop (𝓝 (wordMergerEntry φ i j v.reverse)))
    {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t) (ht₀ : ∀ i, 0 ≤ t i)
    (x : Partitions) (y : Fin m → Partitions) :
    Tendsto (fun N => ((A N).pathLaw (quiet x)).real
      {ω | ∀ i, (ω ⌊t i / ((N : ℝ) * ε N)⌋₊).partition = y i})
      atTop (𝓝 ((lambdaPartitionChain α (excursionLambda η
        (founderCaptureLaw φ r hφ hr))).fddMass x t y)) := by
  have hL (N : ℕ) := TwoTypeAugmented.chainForAll_lumps_count (α := α)
    (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
    ((twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
      (π₀ N) (hπ₀ N) (hπ N))
  refine tendsto_twoType_genealogy_fdd_of_offDiagonal_excursions A
    (fun _ => count) (fun _ => partition) (fun _ => quietEquiv) (fun _ _ => rfl)
    w ρ ε hw hρ hε π₀ hπ₀ hπsum hπ hL η (founderCaptureLaw φ r hφ hr)
    (founderCaptureLaw_ae_mem_Icc φ r hφ hr) hr hρlim hc hεpos hη ?_ ?_ t ht ht₀ x y
  · intro i j _
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : 0 < N := by omega
    rw [twoTypeAugmentedChain, TwoTypeAugmented.chainForAll, dite_eq_left hn]
    exact twoTypeAugmented_quiet_step hn (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
      i j (π₀ N) (hπ₀ N) (hπ N)
  · intro i j hij
    exact tendsto_twoType_quietExcursionProb_of_fixed_word
      (fun _ => ⟨quiet i, rfl⟩) (fun _ => ⟨quiet j, rfl⟩) w ρ ε hw hρ hε π₀ hπ₀ hπsum hπ
      hL hφ hr hwlim hρlim hc hεpos i j (hword i j hij)

end Model

end Rhone.Coalescent
