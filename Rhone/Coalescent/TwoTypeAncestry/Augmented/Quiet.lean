/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.BackwardChain
public import Rhone.MarkovChain.TwoTypeAncestry.CountStationary
public import Rhone.Coalescent.WrightFisherMoran.WrightFisherIndependentParents

/-! # The exact quiet-to-quiet transition of the finite typed candidate -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset Matrix Rhone.MarkovChain TwoTypeAugmented TwoTypeLineageState

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

theorem parentAssignments_zero (x : TwoTypeLineageState N α) :
    parentAssignments hN w ρ ε hw hρ hε (0 : Fin (N + 1)) x =
      (Measure.pi (fun _ : {B // B ∈ x.partition.parts} => TwoTypeCapture.uniformParent N hN)).map
        (fun (f : {B // B ∈ x.partition.parts} → Fin N) b => (Sum.inl (f b) :
          ParentId (0 : Fin (N + 1)))) := by
  have hblock (b : Bool) :
      blockParentMeasure hN (0 : Fin (N + 1)) w ρ ε hw hρ hε b =
        (TwoTypeCapture.uniformParent N hN).map (Sum.inl : Fin N → ParentId (0 : Fin (N + 1))) := by
    unfold blockParentMeasure
    rw [dite_eq_left (show (0 : Fin (N + 1)).val = 0 from rfl)]
    rfl
  unfold parentAssignments
  simp_rw [hblock]
  exact (Measure.pi_map_pi (fun _ => measurable_inl.aemeasurable)).symm

theorem conditionalRow_quiet_quiet (π σ : Finpartition (univ : Finset α)) :
    (conditionalRow hN w ρ ε hw hρ hε 0 (quiet π)).real
      {quiet σ} = wfIndependentParentEntry N π σ := by
  let x : TwoTypeLineageState N α := quiet π
  let I := {B // B ∈ x.partition.parts}
  let F (f : I → Fin N) (b : I) : ParentId (0 : Fin (N + 1)) := Sum.inl (f b)
  have hF : Measurable F := measurable_pi_iff.2 fun b =>
    measurable_inl.comp (measurable_pi_apply b)
  have hG : Measurable (assignmentOutput 0 x) := measurable_of_countable _
  change (conditionalRow hN w ρ ε hw hρ hε 0 x).real {quiet σ} = _
  unfold conditionalRow
  rw [parentAssignments_zero hN w ρ ε hw hρ hε x]
  let μ := Measure.pi (fun _ : I => TwoTypeCapture.uniformParent N hN)
  change ((μ.map F).map (assignmentOutput 0 x)).real {quiet σ} = _
  have hmap : (μ.map F).map (assignmentOutput 0 x) =
      μ.map (assignmentOutput 0 x ∘ F) := Measure.map_map hG hF
  rw [hmap, map_measureReal_apply (hG.comp hF) (measurableSet_singleton _),
    wfIndependentParentEntry, dite_eq_left hN]
  change μ.real (((assignmentOutput 0 x) ∘ F) ⁻¹' {quiet σ}) = μ.real _
  congr 1
  ext f
  change assignmentOutput 0 x (F f) = quiet σ ↔
    kerPartition (fun i => f (blockOf π i)) = σ
  have hs : (assignmentOutput 0 x (F f)).partition = kerPartition (fun i => f (blockOf π i)) := by
    rw [assignmentOutput_partition]
    apply finpartition_eq_of_mem_part_iff
    intro a b
    rw [mem_part_kerPartition, mem_part_kerPartition]
    change (Sum.inl (f (blockOf π a)) : ParentId (0 : Fin (N + 1))) =
        Sum.inl (f (blockOf π b)) ↔ f (blockOf π a) = f (blockOf π b)
    exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
  have he := eq_quiet_of_count_eq_zero (assignmentOutput 0 x (F f)) rfl
  constructor
  · intro h
    have hp := congrArg TwoTypeLineageState.partition h
    rwa [hs, quiet_partition] at hp
  · intro h
    rw [he, hs, h]

theorem twoTypeAugmented_quiet_step (π σ : Finpartition (univ : Finset α))
    (u : Fin (N + 1) → ℝ) (hu₀ : ∀ j, 0 ≤ u j)
    (hu : u ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = u) :
    (chain hN w ρ ε hw hρ hε
      ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse u hu₀ hu)).P
      (quiet π) (quiet σ) = (1 - ε) ^ N * wfIndependentParentEntry N π σ := by
  change ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse u hu₀ hu).P 0 0 *
    (conditionalRow hN w ρ ε hw hρ hε 0 (quiet π)).real {quiet σ} = _
  rw [FinChain.stationaryReverse_diag, twoTypeCountChain_quiet_entry,
    conditionalRow_quiet_quiet hN w ρ ε hw hρ hε]

end Rhone.Coalescent
