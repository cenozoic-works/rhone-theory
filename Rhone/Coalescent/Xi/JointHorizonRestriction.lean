/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.SkorokhodRestriction
public import Rhone.MarkovChain.PathConvergence.HorizonPathConsistency
public import Rhone.MarkovChain.PathConvergence.JointHorizonLawDetermination

/-! # Sample restriction of joint Xi path laws on compact horizons -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MeasureTheory
open Rhone.MarkovChain Rhone.MarkovChain.External.RandomTrees.Skorokhod
open Rhone.Coalescent.ExchangeablePartition

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable [MetricSpace (Finpartition (univ : Finset α))]
variable [MetricSpace (Finpartition (univ : Finset β))]

local notation "A" => Finpartition (univ : Finset α)
local notation "B" => Finpartition (univ : Finset β)

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem map_xiPartitionChain_finiteJumpHoldPath_family_restrictAlong
    (T : ℕ → ℝ) (hT : ∀ h, 0 < T h) (hmono : Monotone T)
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (f : α → β) (π : B) {k l : ℕ}
    (hk : Fintype.card B ≤ k + 1) (hl : Fintype.card A ≤ l + 1) :
    let : MeasurableSpace (∀ h, D (T h) B) := borel _
    let : MeasurableSpace (∀ h, D (T h) A) := borel _
    (((xiPartitionChain (α := β) Ξ).jumpHoldLaw π).map
      (fun p h => (xiPartitionChain (α := β) Ξ).finiteJumpHoldPath (k := k) (hT h) id p)).map
      (fun q h => skorokhodStateMap
        (continuous_of_discreteTopology : Continuous (restrictAlong f)) (q h)) =
      ((xiPartitionChain (α := α) Ξ).jumpHoldLaw (restrictAlong f π)).map
        (fun p h => (xiPartitionChain (α := α) Ξ).finiteJumpHoldPath (k := l) (hT h) id p) := by
  let : MeasurableSpace (∀ h, D (T h) B) := borel _
  let : MeasurableSpace (∀ h, D (T h) A) := borel _
  let : BorelSpace (∀ h, D (T h) B) := ⟨rfl⟩
  let : BorelSpace (∀ h, D (T h) A) := ⟨rfl⟩
  let : ∀ h, MeasurableSpace (D (T h) B) := fun _ => borel _
  let : ∀ h, MeasurableSpace (D (T h) A) := fun _ => borel _
  let : ∀ h, BorelSpace (D (T h) B) := fun _ => ⟨rfl⟩
  let : ∀ h, BorelSpace (D (T h) A) := fun _ => ⟨rfl⟩
  let R := xiPartitionChain (α := β) Ξ
  let R' := xiPartitionChain (α := α) Ξ
  let g : B → A := restrictAlong f
  have hcg : Continuous g := continuous_of_discreteTopology
  let F (p : (ℕ → B) × (ℕ → ℝ)) (h : ℕ) := R.finiteJumpHoldPath (k := k) (hT h) id p
  let G (p : ∀ h, D (T h) B) (h : ℕ) := skorokhodStateMap hcg (p h)
  let X (p : (ℕ → B) × (ℕ → ℝ)) (h : ℕ) := R.finiteJumpHoldPath (k := k) (hT h) g p
  let Y (p : (ℕ → A) × (ℕ → ℝ)) (h : ℕ) := R'.finiteJumpHoldPath (k := l) (hT h) id p
  let μ := R.jumpHoldLaw π
  let ν := R'.jumpHoldLaw (g π)
  have hF : Measurable F := measurable_pi_of_mem_finiteMeshPaths T
    (fun h => R.measurable_finiteJumpHoldPath (hT h) id)
    (fun _ h => finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _)
  have hG : Measurable G := (continuous_pi fun h =>
    (continuous_skorokhodStateMap_finite (hT h).le g).comp (continuous_apply h)).measurable
  have hGX : G ∘ F = X := by
    funext p h
    exact R.skorokhodStateMap_finiteJumpHoldPath hcg (hT h) id p
  change (μ.map F).map G = ν.map Y
  rw [Measure.map_map hG hF, hGX]
  refine map_eq_of_horizonOverlap T (fun h => (hT h).le) hmono
    (fun h => R.measurable_finiteJumpHoldPath (hT h) g)
    (fun h => R'.measurable_finiteJumpHoldPath (hT h) id)
    (fun _ h => finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _)
    (fun _ h => finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _) ?_ ?_ ?_
  · exact (R.ae_finiteJumpHoldPath_apply_eq_on_overlap π g).mono fun _ hp i j t u he =>
      hp k (hT i) (hT j) t u he
  · exact (R'.ae_finiteJumpHoldPath_apply_eq_on_overlap (g π) id).mono fun _ hp i j t u he =>
      hp l (hT i) (hT j) t u he
  · intro h
    have hCompact := map_xiPartitionChain_finiteJumpHoldPath_restrictAlong (hT h) Ξ f π hk hl
    rw [Measure.map_map (continuous_skorokhodStateMap_finite (hT h).le g).measurable
      (R.measurable_finiteJumpHoldPath (hT h) id)] at hCompact
    have he : skorokhodStateMap (T := T h) hcg ∘ R.finiteJumpHoldPath (k := k) (hT h) id =
        fun p => X p h := funext fun p =>
      R.skorokhodStateMap_finiteJumpHoldPath hcg (hT h) id p
    rw [he] at hCompact
    exact hCompact

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem map_xiPartitionChain_finiteJumpHoldPath_integerHorizons_restrictAlong
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (f : α → β) (π : B) :
    let T (h : ℕ) : ℝ := ↑(h + 1 : ℕ)
    let hT (h : ℕ) : 0 < T h := Nat.cast_pos.mpr (Nat.succ_pos h)
    let : MeasurableSpace (∀ h, D (T h) B) := borel _
    let : MeasurableSpace (∀ h, D (T h) A) := borel _
    (((xiPartitionChain (α := β) Ξ).jumpHoldLaw π).map (fun p h =>
      (xiPartitionChain (α := β) Ξ).finiteJumpHoldPath
        (k := Fintype.card B - 1) (hT h) id p)).map
        (fun q h => skorokhodStateMap
          (continuous_of_discreteTopology : Continuous (restrictAlong f)) (q h)) =
      ((xiPartitionChain (α := α) Ξ).jumpHoldLaw (restrictAlong f π)).map (fun p h =>
        (xiPartitionChain (α := α) Ξ).finiteJumpHoldPath
          (k := Fintype.card A - 1) (hT h) id p) := by
  exact map_xiPartitionChain_finiteJumpHoldPath_family_restrictAlong
    (fun h : ℕ => ((h + 1 : ℕ) : ℝ)) (fun h => Nat.cast_pos.mpr (Nat.succ_pos h))
    (fun _ _ h => Nat.cast_le.mpr (Nat.succ_le_succ h)) Ξ f π (by omega) (by omega)

end Rhone.Coalescent
