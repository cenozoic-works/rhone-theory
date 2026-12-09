/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.FixedWordRow

/-! # Agreement of the fixed-word tables with the augmented state update -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory Rhone.Coalescent TwoTypeCapture TwoTypeLineageState

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  {b : ℕ} (x₀ : TwoTypeLineageState N α) (e : {B // B ∈ x₀.partition.parts} ≃ Fin b)

noncomputable def stateOfRetained (k : Fin (N + 1)) (u : Fin b → ParentId k) :
    TwoTypeLineageState N α :=
  assignmentOutput k x₀ (fun B => u (e B))

private theorem stateOfRetained_same_block_iff (k : Fin (N + 1)) (u : Fin b → ParentId k)
    (a c : α) :
    blockOf (stateOfRetained x₀ e k u).partition a =
        blockOf (stateOfRetained x₀ e k u).partition c ↔
      u (e (blockOf x₀.partition a)) = u (e (blockOf x₀.partition c)) := by
  let x := stateOfRetained x₀ e k u
  have hv : (blockOf x.partition a = blockOf x.partition c) ↔
      c ∈ x.partition.part a := by
    rw [mem_part_iff_part_eq]
    exact ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩
  change blockOf x.partition a = blockOf x.partition c ↔ _
  rw [hv]
  have hp : x.partition = kerPartition (fun i => u (e (blockOf x₀.partition i))) := rfl
  rw [hp]
  exact mem_part_kerPartition _

noncomputable def retainedBlockRepresentative (k : Fin (N + 1)) (u : Fin b → ParentId k)
    (B : {C // C ∈ (stateOfRetained x₀ e k u).partition.parts}) : Fin b :=
  let a := (exists_blockOf_eq B).choose
  representative u (e (blockOf x₀.partition a))

theorem retainedBlockRepresentative_spec (k : Fin (N + 1)) (u : Fin b → ParentId k) (a : α) :
    retainedBlockRepresentative x₀ e k u (blockOf (stateOfRetained x₀ e k u).partition a) =
      representative u (e (blockOf x₀.partition a)) := by
  unfold retainedBlockRepresentative
  have hc := (exists_blockOf_eq (blockOf (stateOfRetained x₀ e k u).partition a)).choose_spec.2
  apply representative_eq_of_eq u
  exact (stateOfRetained_same_block_iff x₀ e k u _ a).1 hc

theorem retainedBlockRepresentative_injective (k : Fin (N + 1)) (u : Fin b → ParentId k) :
    Function.Injective (retainedBlockRepresentative x₀ e k u) := by
  intro B C h
  obtain ⟨a, _, ha⟩ := exists_blockOf_eq B
  obtain ⟨c, _, hc⟩ := exists_blockOf_eq C
  rw [← ha, ← hc] at h ⊢
  rw [retainedBlockRepresentative_spec, retainedBlockRepresentative_spec] at h
  apply (stateOfRetained_same_block_iff x₀ e k u a c).2
  have hu := congrArg u h
  rwa [representative_spec u _, representative_spec u _] at hu

theorem assignmentOutput_congr_labels (j : Fin (N + 1))
    (x y : TwoTypeLineageState N α)
    (a : {B // B ∈ x.partition.parts} → ParentId j)
    (c : {B // B ∈ y.partition.parts} → ParentId j)
    (h : (fun i => a (blockOf x.partition i)) = fun i => c (blockOf y.partition i)) :
    assignmentOutput j x a = assignmentOutput j y c := by
  let P (g : α → ParentId j) : TwoTypeLineageState N α :=
    ⟨j, ⟨kerPartition g,
      ⟨if j = 0 then ∅ else {C ∈ (kerPartition g).parts | ∃ i ∈ C, Sum.isRight (g i) = true},
        by
          split_ifs with hj
          · exact ⟨empty_subset _, fun _ => rfl⟩
          · exact ⟨filter_subset _ _, fun hj' => (hj hj').elim⟩⟩⟩⟩
  exact congrArg P h

noncomputable def retainedAdvance (k j : Fin (N + 1)) (u : Fin b → ParentId k)
    (d : Fin b → Draw (N - j.val) j.val × Draw (N - j.val) j.val) (i : Fin b) : ParentId j :=
  chooseRowParent (d (representative u i)) (u i).isRight

theorem stateOfRetained_advance (k j : Fin (N + 1)) (u : Fin b → ParentId k)
    (d : Fin b → Draw (N - j.val) j.val × Draw (N - j.val) j.val) :
    stateOfRetained x₀ e j (retainedAdvance k j u d) =
      assignmentOutput j (stateOfRetained x₀ e k u)
        (fun B => chooseRowParent (d (retainedBlockRepresentative x₀ e k u B))
          (decide (B.val ∈ (stateOfRetained x₀ e k u).highBlocks))) := by
  change assignmentOutput j x₀ (fun B => retainedAdvance k j u d (e B)) = _
  apply assignmentOutput_congr_labels
  funext i
  change chooseRowParent (d (representative u (e (blockOf x₀.partition i))))
      (u (e (blockOf x₀.partition i))).isRight =
    chooseRowParent (d (retainedBlockRepresentative x₀ e k u
      (blockOf (stateOfRetained x₀ e k u).partition i))) _
  rw [retainedBlockRepresentative_spec]
  congr 1
  have ht := assignmentOutput_highBlock_iff k x₀ (fun B => u (e B)) i
  change (blockOf (stateOfRetained x₀ e k u).partition i).val ∈
      (stateOfRetained x₀ e k u).highBlocks ↔ (u (e (blockOf x₀.partition i))).isRight = true at ht
  cases hb : (u (e (blockOf x₀.partition i))).isRight with
  | false =>
    have hn : (blockOf (stateOfRetained x₀ e k u).partition i).val ∉
        (stateOfRetained x₀ e k u).highBlocks :=
      fun h => Bool.false_ne_true (hb.symm.trans (ht.1 h))
    exact (decide_eq_false hn).symm
  | true => exact (decide_eq_true (ht.2 hb)).symm

theorem retainedAdvance_map_conditionalRow
    (hN : 0 < N) (k j : Fin (N + 1)) (hj₀ : 0 < j.val) (hjN : j.val < N)
    (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin b → ParentId k) :
    (oneRowTableLaw (I := Fin b) (Nat.sub_pos_of_lt hjN) hj₀
      (posteriorHigh j hw hρ hε false) (posteriorHigh j hw hρ hε true)).map
      (fun d => stateOfRetained x₀ e j (retainedAdvance k j u d)) =
      conditionalRow hN w ρ ε hw hρ hε j (stateOfRetained x₀ e k u) := by
  let x := stateOfRetained x₀ e k u
  let rep : {B // B ∈ x.partition.parts} ↪ Fin b :=
    ⟨retainedBlockRepresentative x₀ e k u, retainedBlockRepresentative_injective x₀ e k u⟩
  let G (d : Fin b → Draw (N - j.val) j.val × Draw (N - j.val) j.val)
      (B : {B // B ∈ x.partition.parts}) : ParentId j :=
    chooseRowParent (d (rep B)) (decide (B.val ∈ x.highBlocks))
  have he : (fun d => stateOfRetained x₀ e j (retainedAdvance k j u d)) =
      assignmentOutput j x ∘ G := by
    funext d
    exact stateOfRetained_advance x₀ e k j u d
  rw [he, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hm := oneRowTableLaw_map_assignments hN j hj₀ hjN w ρ ε hw hρ hε x rep
  change _ = (parentAssignments hN w ρ ε hw hρ hε j x).map (assignmentOutput j x)
  exact congrArg (fun μ => μ.map (assignmentOutput j x)) hm

end Rhone.MarkovChain.TwoTypeAugmented
