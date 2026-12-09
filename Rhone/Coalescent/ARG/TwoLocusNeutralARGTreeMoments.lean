/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.KingmanRewardMoments

/-! # Height and length of the two marginal trees and the whole neutral ARG -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.TwoLocusNeutralARGTreeMoments

open MeasureTheory MarkovChain.PhaseType
open ArgLumping
open TwoLocusCalendarTreeMoments TwoLocusKingmanRewardMoments
open scoped NNReal ENNReal Matrix

local instance (n : ℕ) : MeasurableSpace (Sts n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Sts n) := ⟨fun _ => trivial⟩

/-- The two local MRCAs and the whole ARG with completed loci retired. -/
inductive RewardScope
  | locusA | locusB | whole

def RewardScope.height : RewardScope → TreeReward
  | .locusA => .heightA
  | .locusB => .heightB
  | .whole => .heightAny

def RewardScope.length : RewardScope → TreeReward
  | .locusA => .lengthA
  | .locusB => .lengthB
  | .whole => .lengthAny

/-- Mean marginal or whole-ARG height from a labelled sample with both loci. -/
theorem mean_height {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : RewardScope) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let x := sampleStart n hn
    let r := rew A (reward i.height)
    lintegral (R.jumpHoldLaw x.val) (treeCost ρ hρ i.height) =
      ENNReal.ofReal ((occ R A *ᵥ r) x) :=
  mean_treeReward hn ρ hρ i.height

/-- Second height moments, including cross-moments between local and whole heights. -/
theorem cross_height {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (i j : RewardScope) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let x := sampleStart n hn
    let ri := rew A (reward i.height)
    let rj := rew A (reward j.height)
    let U := occ R A
    lintegral (R.jumpHoldLaw x.val) (fun p => treeCost ρ hρ i.height p * treeCost ρ hρ j.height p) =
      ENNReal.ofReal ((U *ᵥ (Matrix.diagonal ri *ᵥ (U *ᵥ rj))) x +
        (U *ᵥ (Matrix.diagonal rj *ᵥ (U *ᵥ ri))) x) :=
  cross_treeReward hn ρ hρ i.height j.height

/-- Mean marginal or whole-ARG length, counting physical carriers. -/
theorem mean_length {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : RewardScope) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let x := sampleStart n hn
    let r := rew A (reward i.length)
    lintegral (R.jumpHoldLaw x.val) (treeCost ρ hρ i.length) =
      ENNReal.ofReal ((occ R A *ᵥ r) x) :=
  mean_treeReward hn ρ hρ i.length

/-- Second length moments and mixed height–length moments on one holding path. -/
theorem cross_length {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : RewardScope)
    (other : TreeReward) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let x := sampleStart n hn
    let ri := rew A (reward i.length)
    let rj := rew A (reward other)
    let U := occ R A
    lintegral (R.jumpHoldLaw x.val) (fun p => treeCost ρ hρ i.length p * treeCost ρ hρ other p) =
      ENNReal.ofReal ((U *ᵥ (Matrix.diagonal ri *ᵥ (U *ᵥ rj))) x +
        (U *ᵥ (Matrix.diagonal rj *ᵥ (U *ᵥ ri))) x) :=
  cross_treeReward hn ρ hρ i.length other

/-- The mean and all joint height moments under a normalized initial row. -/
theorem mixed_initial_height_moments {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (α : Tr (jointEnd n) → ℝ≥0) (hα : ∑ x, α x = 1) (i j : RewardScope) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let U := occ R A
    let v := rew A (reward i.height)
    let w := rew A (reward j.height)
    let a := fun x => (α x : ℝ)
    let law := initialMixture R A α
    IsProbabilityMeasure law ∧
    (∫⁻ p, treeCost ρ hρ i.height p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, treeCost ρ hρ i.height p * treeCost ρ hρ j.height p ∂law) =
      ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (Matrix.diagonal v *ᵥ (U *ᵥ w))) +
                      a ⬝ᵥ (U *ᵥ (Matrix.diagonal w *ᵥ (U *ᵥ v)))) :=
  mixed_initial_tree_moments ρ hρ α hα i.height j.height

/-- The mean and all joint length moments under a normalized initial row. -/
theorem mixed_initial_length_moments {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (α : Tr (jointEnd n) → ℝ≥0) (hα : ∑ x, α x = 1) (i j : RewardScope) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let U := occ R A
    let v := rew A (reward i.length)
    let w := rew A (reward j.length)
    let a := fun x => (α x : ℝ)
    let law := initialMixture R A α
    IsProbabilityMeasure law ∧
    (∫⁻ p, treeCost ρ hρ i.length p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, treeCost ρ hρ i.length p * treeCost ρ hρ j.length p ∂law) =
      ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (Matrix.diagonal v *ᵥ (U *ᵥ w))) +
                      a ⬝ᵥ (U *ᵥ (Matrix.diagonal w *ᵥ (U *ᵥ v)))) :=
  mixed_initial_tree_moments ρ hρ α hα i.length j.length

end Rhone.Coalescent.TwoLocusNeutralARGTreeMoments
