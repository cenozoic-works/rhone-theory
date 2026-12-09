/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.BackwardChain
public import Rhone.Coalescent.MohleSagitov.Shape
public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound

/-! # Coarsening of observable partitions in the typed ancestral path -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory Rhone.Coalescent

variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}

theorem chainForAll_partition_le_of_ne_zero (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (C : FinChain (Fin (N + 1))) {x y : TwoTypeLineageState N α}
    (hxy : (chainForAll w ρ ε hw hρ hε C).P x y ≠ 0) : x.partition ≤ y.partition := by
  classical
  by_cases hN : 0 < N
  · rw [chainForAll, dite_eq_left hN] at hxy
    by_contra h
    have hpre : assignmentOutput y.count x ⁻¹' {y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro a ha
      have hle := Rhone.Coalescent.MohleSagitov.le_kerPartition_blockOf x.partition a
      have he : assignmentOutput y.count x a = y := ha
      rw [← assignmentOutput_partition, he] at hle
      exact h hle
    apply hxy
    change C.P x.count y.count * (conditionalRow hN w ρ ε hw hρ hε y.count x).real {y} = 0
    rw [conditionalRow, map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
      hpre, measureReal_empty, mul_zero]
  · rw [chainForAll, dite_eq_right hN] at hxy
    by_cases h : x = y
    · exact h ▸ le_rfl
    · exact (hxy (by simp [stayChain, h])).elim

theorem chainForAll_ae_monotone_partition (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (C : FinChain (Fin (N + 1))) (x : TwoTypeLineageState N α) :
    ∀ᵐ ω ∂(chainForAll w ρ ε hw hρ hε C).pathLaw x, Monotone (fun n => (ω n).partition) := by
  filter_upwards [(chainForAll w ρ ε hw hρ hε C).ae_pathLaw_step_ne_zero x] with ω hω
  exact monotone_nat_of_le_succ fun n => chainForAll_partition_le_of_ne_zero w ρ ε hw hρ hε C (hω n)

end Rhone.MarkovChain.TwoTypeAugmented
