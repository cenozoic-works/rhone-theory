/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Limit
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordAgreement
public import Rhone.MarkovChain.TwoTypeAncestry.CountWordSupport

/-! # Finite-sample two-type ancestral convergence from a quiet start -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Matrix Rhone.MarkovChain
open Rhone.MarkovChain.DiscreteProcess Rhone.MarkovChain.TwoTypeLineageState
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Partitions" => Finpartition (univ : Finset α)

theorem tendsto_twoTypeAugmented_genealogy_fdd
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (π₀ : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π₀ N j)
    (hπ : ∀ N, π₀ N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N)
      (hw N) (hρ N) (hε N)).P = π₀ N)
    (hπsum : ∀ N, ∑ j, π₀ N j = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ)))
    {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t) (ht₀ : ∀ i, 0 ≤ t i)
    (x : Partitions) (y : Fin m → Partitions) :
    Tendsto (fun N => (((twoTypeAugmentedChain w ρ ε hw hρ hε π₀ hπ₀ hπ N)).pathLaw
      (quiet x)).real {ω | ∀ i, (ω ⌊t i / ((N : ℝ) * ε N)⌋₊).partition = y i})
      atTop (𝓝 ((lambdaPartitionChain α (excursionLambda η
        (founderCaptureLaw φ r hφ hr))).fddMass x t y)) := by
  refine tendsto_twoTypeAugmented_genealogy_fdd_of_fixed_words w ρ ε hw hρ hε π₀ hπ₀ hπ
    hπsum hφ hr hwlim hρlim hc hεpos η hη ?_ t ht ht₀ x y
  intro i j hij v hv
  have hret : 0 < r ∨ v.reverse.1 = 0 := by
    rcases hr.lt_or_eq with hpos | he
    · exact Or.inl hpos
    · right
      subst r
      rw [twoTypePoisson_founderWordLaw_zero_real_singleton] at hv
      split_ifs at hv with hvlen
      · have h : v.length = 1 := hvlen.1
        change v.1 + 1 = 1 at h
        change v.1 = 0
        omega
      · exact (lt_irrefl 0 hv).elim
  have hword := tendsto_twoType_partitionWordEntry w ρ ε hw hρ hε hφ hwlim hρlim hc
    i j hij.symm v.reverse (founderWord_reverse_last_eq_one φ r hφ hr v hv) hret
  refine hword.congr' ?_
  have hva := (tendsto_twoType_departureWordLaw_singleton w ρ ε hw hρ hε hφ hr hwlim hρlim
    hc hεpos v).eventually (Ioi_mem_nhds hv)
  have hπlim := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε π₀ hπ₀ hπ
    hr hπsum hρlim hc
  have hπpos : ∀ᶠ N : ℕ in atTop, π₀ N 0 ≠ 0 := by
    filter_upwards [hπlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with N hN
    have hN' : 1 - π₀ N 0 < 1 := hN
    exact ne_of_gt (by linarith)
  let B := ∑ k : Fin v.reverse.length, (v.reverse.2 k).val
  have hint : ∀ᶠ N : ℕ in atTop, ∀ k : Fin v.reverse.length, (v.reverse.2 k).val < N := by
    filter_upwards [eventually_ge_atTop (B + 1)] with N hN k
    exact lt_of_le_of_lt
      (single_le_sum (f := fun h : Fin v.reverse.length => (v.reverse.2 h).val)
        (fun _ _ => Nat.zero_le _) (mem_univ k)) (lt_of_lt_of_le (Nat.lt_succ_self B) hN)
  filter_upwards [hva, hπpos, hint, v.reverse.eventually_journey_le,
    eventually_ge_atTop i.parts.card, eventually_ge_atTop 1] with N hvN hπN hiN hjN hb hN
  have hn : 0 < N := by omega
  let C := ((twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
    (π₀ N) (hπ₀ N) (hπ N))
  have hp := twoType_count_reverse_word_mass_ne_zero (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
    (π₀ N) (hπ₀ N) (hπ N) hπN
    (TwoTypeAugmented.chain_lumps_count (α := α) hn (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) C)
    (quiet i) rfl v hvN
  rw [twoTypeAugmentedChain, TwoTypeAugmented.chainForAll, dite_eq_left hn]
  exact (TwoTypeAugmented.excursionWordEntry_eq_twoTypePartitionWordEntry hn
    (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) C i j v.reverse hb hiN hjN hp).symm

end Rhone.Coalescent
