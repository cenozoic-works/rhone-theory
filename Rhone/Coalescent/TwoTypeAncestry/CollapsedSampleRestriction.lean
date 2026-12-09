/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryCollapsedGrid
public import Rhone.Coalescent.TwoTypeAncestry.StationarySampleRestriction
public import Rhone.MarkovChain.PathConvergence.SkorokhodStateMap

/-! # Sample restriction of excursion-collapsed two-type paths -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

theorem collapseQuietExcursions_map
    {S S' T O O' : Type*} [Top O] [Top O']
    (count : S → T) (count' : S' → T) (q : T) (obs : S → O) (obs' : S' → O')
    (g : S → S') (h : O → O') (hcount : ∀ x, count' (g x) = count x)
    (hobs : ∀ x, obs' (g x) = h (obs x)) (htop : h ⊤ = ⊤)
    (w : ℕ → S) (i : ℕ) :
    collapseQuietExcursions count' q obs' (g ∘ w) i =
      h (collapseQuietExcursions count q obs w i) := by
  classical
  by_cases hhit : ∃ j, i ≤ j ∧ count (w j) = q
  · obtain ⟨hj, hq⟩ := Nat.find_spec hhit
    have hf k hk hlt : count (w k) ≠ q :=
      fun hqk => Nat.find_min hhit hlt ⟨hk, hqk⟩
    rw [collapseQuietExcursions_eq_first count q obs w hj hq hf,
      collapseQuietExcursions_eq_first count' q obs' (g ∘ w) hj
        (by simpa only [Function.comp_apply, hcount] using hq)
        (fun k hk hlt => by simpa only [Function.comp_apply, hcount] using hf k hk hlt)]
    exact hobs _
  · have hn k hk : count (w k) ≠ q := fun he => hhit ⟨k, hk, he⟩
    rw [collapseQuietExcursions_eq_top count q obs w hn, htop,
      collapseQuietExcursions_eq_top count' q obs' (g ∘ w)
        (fun k hk => by simpa only [Function.comp_apply, hcount] using hn k hk)]

end Rhone.MarkovChain.FinChain

namespace Rhone.Coalescent

open Finset MeasureTheory Matrix Rhone.MarkovChain
  TwoTypeAugmented TwoTypeLineageState External.RandomTrees.Skorokhod
open scoped Topology

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
local notation "Parts" A => Finpartition (univ : Finset A)

private theorem part_top_eq_univ {A : Type*} [Fintype A] [DecidableEq A] (x : A) :
    (⊤ : Parts A).part x = univ :=
  mem_singleton.1 (Finpartition.parts_top_subset _ ((⊤ : Parts A).part_mem.2 (mem_univ x)))

theorem restrictAlong_top (e : α → β) : restrictAlong e (⊤ : Parts β) = (⊤ : Parts α) := by
  refine eq_of_part_eq fun x => ?_
  rw [part_restrictAlong, part_top_eq_univ, part_top_eq_univ]
  ext y
  simp [mem_pullBlock]

theorem collapseQuietExcursions_restrictPhysicalState {N : ℕ} (e : α → β)
    (ω : ℕ → PhysicalState N β) (i : ℕ) :
    FinChain.collapseQuietExcursions
        (fun x : PhysicalState N α => (projectPhysicalLineages x.1 x.2).count) 0
        (fun x : PhysicalState N α => (projectPhysicalLineages x.1 x.2).partition)
        (restrictPhysicalState e ∘ ω) i =
      restrictAlong e (FinChain.collapseQuietExcursions
        (fun x : PhysicalState N β => (projectPhysicalLineages x.1 x.2).count) 0
        (fun x : PhysicalState N β => (projectPhysicalLineages x.1 x.2).partition) ω i) :=
  FinChain.collapseQuietExcursions_map _ _ _ _ _ _ _ (fun _ => rfl)
    (restrictPhysicalState_partition e) (restrictAlong_top e) ω i

noncomputable def collapsePhysicalQuiet {A : Type*} [Fintype A] [DecidableEq A]
    {N : ℕ} (ω : ℕ → PhysicalState N A) : ℕ → Parts A :=
  FinChain.collapseQuietExcursions
    (fun x : PhysicalState N A => (projectPhysicalLineages x.1 x.2).count) 0
    (fun x : PhysicalState N A => (projectPhysicalLineages x.1 x.2).partition) ω

theorem measurable_collapsePhysicalQuiet {A : Type*} [Fintype A] [DecidableEq A]
    {N : ℕ} [MeasurableSpace (Parts A)] :
    Measurable (collapsePhysicalQuiet : (ℕ → PhysicalState N A) → (ℕ → Parts A)) :=
  FinChain.measurable_collapseQuietExcursions _ _ _ MeasurableSet.of_discrete Measurable.of_discrete

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "Π" A =>
  twoTypeStationaryCollapsedGridProbability (α := A) w ρ ε hw hρ hε u hu₀ husum hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

variable {T : ℝ}
  [MetricSpace (Parts α)] [SecondCountableTopology (Parts α)] [BorelSpace (Parts α)]
  [MeasurableSpace (D T (Parts α))] [BorelSpace (D T (Parts α))]
  [MetricSpace (Parts β)] [SecondCountableTopology (Parts β)] [BorelSpace (Parts β)]
  [MeasurableSpace (D T (Parts β))] [BorelSpace (D T (Parts β))]

theorem twoTypeStationaryCollapsedGridProbability_map_restrict (e : α ↪ β) (hT : 0 < T) (N : ℕ)
    (hβ : 0 < N ∧ Fintype.card β ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1) :
    ((Π β) hT N).map (skorokhodStateMap (T := T)
      (continuous_of_discreteTopology : Continuous (restrictAlong e))) = (Π α) hT N := by
  have hαcard := (Fintype.card_le_of_injective e e.injective).trans hβ.2.1
  have hα : 0 < N ∧ Fintype.card α ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1 :=
    ⟨hβ.1, hαcard, hβ.2.2⟩
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  let R := (twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
    (twoTypeStationaryRosterWeight N (u N))
    (twoTypeStationaryRosterWeight_nonneg N (u N) (hu₀ N))
    (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN (u N) (hu N))
  let C := physicalBackwardChain (α := β) hβ.1 (w N) (hw N) ρN εN R
  let D' := physicalBackwardChain (α := α) hβ.1 (w N) (hw N) ρN εN R
  let mβ := stationaryPhysicalInitialLaw hβ.2.1 (u N) (hu₀ N) (husum N)
  let mα := stationaryPhysicalInitialLaw hαcard (u N) (hu₀ N) (husum N)
  let F (ω : ℕ → PhysicalState N β) (i : ℕ) := restrictPhysicalState e (ω i)
  let g : (Parts β) → Parts α := restrictAlong e
  let H := skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)
  have hH : Continuous H := continuous_skorokhodStateMap_finite hT.le g
  have hF : Measurable F := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := restrictPhysicalState e)).comp (measurable_pi_apply i)
  have hc : 0 < c N := mul_pos (by exact_mod_cast hβ.1) hβ.2.2.2.1
  have hcomm : H ∘ (integerGridPath (c N) hT ∘ (collapsePhysicalQuiet (A := β) (N := N))) =
      (integerGridPath (c N) hT ∘ (collapsePhysicalQuiet (A := α) (N := N))) ∘ F := by
    funext ω
    apply External.RandomTrees.Skorokhod.ext
    intro t
    simp only [H, Function.comp_apply, skorokhodStateMap_apply, integerGridPath_apply hc hT]
    exact (collapseQuietExcursions_restrictPhysicalState e ω _).symm
  rw [twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_left hβ,
      twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_left hα]
  apply Subtype.ext
  change (((C.toProcess.law mβ).map
    (integerGridPath (c N) hT ∘ (collapsePhysicalQuiet (A := β) (N := N)))).map H) =
    (D'.toProcess.law mα).map (integerGridPath (c N) hT ∘ (collapsePhysicalQuiet (A := α) (N := N)))
  have hGβ := (measurable_integerGridPath (S := Parts β) (c N) hT).comp
    (measurable_collapsePhysicalQuiet (N := N))
  have hGα := (measurable_integerGridPath (S := Parts α) (c N) hT).comp
    (measurable_collapsePhysicalQuiet (N := N))
  rw [Measure.map_map hH.measurable hGβ, hcomm, ← Measure.map_map hGα hF]
  have hL : C.Lumps (restrictPhysicalState e) D' :=
    physicalBackwardChain_lumps_restrict hβ.1 (w N) (hw N) ρN εN e R
  have hm : mβ.map (restrictPhysicalState e) = mα :=
    stationaryPhysicalInitialLaw_map_restrict e hαcard hβ.2.1 (u N) (hu₀ N) (husum N)
  rw [map_law_of_finChain_lumps C D' (restrictPhysicalState e) hL mβ, hm]

end Rhone.Coalescent
