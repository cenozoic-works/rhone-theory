/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.RetainedParentAssignment
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.BackwardChain

/-! # Physical retained lineage labels realize the interior augmented transition -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory
open Rhone.Coalescent

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

theorem conditional_physicalStep_interior (hN : 0 < N) (j : Fin (N + 1))
    (hj₀ : 0 < j.val) (hjN : j.val < N) (x : TwoTypeLineageState N α)
    (r c : Fin N → Bool) (hr : twoTypeRosterCount r = j.val)
    (e : {B // B ∈ x.partition.parts} ↪ Fin N)
    (he : ∀ B, c (e B) = decide (B.val ∈ x.highBlocks))
    {w : ℝ} (hw : 0 ≤ w) (ρ ε : unitInterval)
    (hobs : ∀ i, 0 < if c i then highChildProb N w ρ ε j else 1 - highChildProb N w ρ ε j) :
    let a : unitInterval := ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩
    let μ := twoTypeRosterParentChildPair hj₀ hjN r hr a ρ ε
    (ProbabilityTheory.cond (independentParentChildArrays (fun _ : Fin N => μ))
      (Prod.snd ⁻¹' {c})).map (fun z => assignmentOutput j x
        (fun B => (rosterEnumeration r hr).symm (z.1 (e B)))) =
      conditionalRow hN w ρ ε hw ρ.property ε.property j x := by
  dsimp
  let a : unitInterval := ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩
  have hpos : ∀ i, 0 < twoTypeChildLikelihood a ρ ε (c i) := by
    intro i
    rw [show a = ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩ from rfl,
      twoTypeChildLikelihood_eq_model hjN.le hw]
    exact hobs i
  let g := fun (z : (Fin N → Fin N) × (Fin N → Bool)) (B : {B // B ∈ x.partition.parts}) =>
    (rosterEnumeration r hr).symm (z.1 (e B))
  have hg : Measurable g := measurable_of_countable _
  rw [show (fun z => assignmentOutput j x
      (fun B => (rosterEnumeration r hr).symm (z.1 (e B)))) = assignmentOutput j x ∘ g from rfl]
  rw [← Measure.map_map (measurable_of_countable _) hg,
    conditional_twoTypeRosterRetainedAssignment hj₀ hjN r hr c a ρ ε hpos e,
    conditionalRow]
  congr 1
  unfold parentAssignments
  congr 1
  funext B
  rw [he]
  unfold twoTypeParentPosterior
  rw [twoTypeHighParentPosterior_eq_model hjN.le hw]
  simp only [blockParentMeasure, dite_eq_right hj₀.ne', dite_eq_right hjN.ne]
  by_cases hb : B.val ∈ x.highBlocks <;> simp [posteriorHigh, hb]

theorem physical_assignmentOutput_partition (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j.val)
    (p : {B // B ∈ x.partition.parts} → Fin N) :
    (assignmentOutput j x (fun B => (rosterEnumeration r hr).symm (p B))).partition =
      kerPartition (fun i => p (blockOf x.partition i)) := by
  rw [assignmentOutput_partition]
  apply finpartition_eq_of_mem_part_iff
  intro i k
  rw [mem_part_kerPartition, mem_part_kerPartition, (rosterEnumeration r hr).symm.injective.eq_iff]

theorem physical_assignmentOutput_highBlock_iff (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j.val)
    (p : {B // B ∈ x.partition.parts} → Fin N) (i : α) :
    let y := assignmentOutput j x (fun B => (rosterEnumeration r hr).symm (p B))
    y.partition.part i ∈ y.highBlocks ↔ r (p (blockOf x.partition i)) = true := by
  dsimp
  rw [assignmentOutput_highBlock_iff]
  have h := rosterEnumeration_preserves_retained_types r hr p (blockOf x.partition i)
  cases he : (rosterEnumeration r hr).symm (p (blockOf x.partition i)) <;> simp_all

theorem physical_retainedEmbedding (f : α → Fin N) :
    ∃ e : {B // B ∈ (kerPartition f).parts} ↪ Fin N,
      ∀ i, e (blockOf (kerPartition f) i) = f i := by
  let π := kerPartition f
  have hmem (B : {B // B ∈ π.parts}) : ∃ i, i ∈ B.val := π.nonempty_of_mem_parts B.property
  let pick (B : {B // B ∈ π.parts}) := (hmem B).choose
  have hp (B : {B // B ∈ π.parts}) : pick B ∈ B.val := (hmem B).choose_spec
  have hpart (B : {B // B ∈ π.parts}) : π.part (pick B) = B.val :=
    π.part_eq_of_mem B.property (hp B)
  refine ⟨⟨fun B => f (pick B), ?_⟩, ?_⟩
  · intro B C he
    apply Subtype.ext
    have hm : pick C ∈ π.part (pick B) := (mem_part_kerPartition f).2 he
    rw [← hpart B, ← hpart C, (π.part_eq_of_mem (π.part_mem.mpr (mem_univ _)) hm)]
  · intro i
    change f (pick (blockOf π i)) = f i
    exact ((mem_part_kerPartition f).1 (hp (blockOf π i))).symm

theorem blockParentMeasure_constant_endpoints (hN : 0 < N) (j : Fin (N + 1))
    (hj : j.val = 0 ∨ j.val = N) {w : ℝ} (hw : 0 ≤ w) (ρ ε : unitInterval) (b : Bool) :
    blockParentMeasure hN j w ρ ε hw ρ.property ε.property b =
      blockParentMeasure hN j w ρ ε hw ρ.property ε.property false := by
  rcases hj with h0 | h1
  · simp only [blockParentMeasure, dite_eq_left h0]
  · by_cases h0 : j.val = 0
    · simp only [blockParentMeasure, dite_eq_left h0]
    · simp only [blockParentMeasure, dite_eq_right h0, dite_eq_left h1]

theorem conditional_physicalStep_endpoint (hN : 0 < N) (j : Fin (N + 1))
    (hj : j.val = 0 ∨ j.val = N) (x : TwoTypeLineageState N α)
    (r c : Fin N → Bool) (hr : twoTypeRosterCount r = j.val)
    (e : {B // B ∈ x.partition.parts} ↪ Fin N)
    {w : ℝ} (hw : 0 ≤ w) (ρ ε p : unitInterval)
    (hpos : ∀ i, bernoulliMeasure true false p {c i} ≠ 0) :
    let q := (blockParentMeasure hN j w ρ ε hw ρ.property ε.property false).map
      (rosterEnumeration r hr)
    (ProbabilityTheory.cond (independentParentChildArrays (fun _ : Fin N =>
      q.prod (bernoulliMeasure true false p))) (Prod.snd ⁻¹' {c})).map
        (fun z => assignmentOutput j x (fun B => (rosterEnumeration r hr).symm (z.1 (e B)))) =
      conditionalRow hN w ρ ε hw ρ.property ε.property j x := by
  dsimp
  let τ := rosterEnumeration r hr
  let μ := blockParentMeasure hN j w ρ ε hw ρ.property ε.property false
  let _ : IsProbabilityMeasure μ := blockParentMeasure_probability hN j w ρ ε hw
    ρ.property ε.property false
  let q := μ.map τ
  let ν := bernoulliMeasure true false p
  let A := ProbabilityTheory.cond (independentParentChildArrays (fun _ : Fin N => q.prod ν))
    (Prod.snd ⁻¹' {c})
  let g := fun z : (Fin N → Fin N) × (Fin N → Bool) => fun B => z.1 (e B)
  let f := fun (v : {B // B ∈ x.partition.parts} → Fin N) B => τ.symm (v B)
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := measurable_of_countable _
  have hA : A.map g = Measure.pi (fun _ : {B // B ∈ x.partition.parts} => q) :=
    conditional_independentPairArrays_retain q ν c hpos e
  change A.map (assignmentOutput j x ∘ f ∘ g) = conditionalRow hN w ρ ε hw _ _ j x
  rw [← Measure.map_map (measurable_of_countable _) (hf.comp hg),
    ← Measure.map_map hf hg, hA]
  have hτ : Measurable τ := by
    intro s _
    exact measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
  have hτs : Measurable τ.symm := Measurable.of_discrete
  rw [Measure.pi_map_pi (f := fun _ => τ.symm) (fun _ => hτs.aemeasurable)]
  have hmap : q.map τ.symm = μ := by
    change (μ.map τ).map τ.symm = μ
    rw [Measure.map_map hτs hτ, show τ.symm ∘ τ = id from funext τ.symm_apply_apply,
      Measure.map_id]
  simp_rw [hmap]
  unfold conditionalRow parentAssignments
  congr 2
  funext B
  exact (blockParentMeasure_constant_endpoints hN j hj hw ρ ε _).symm

end Rhone.MarkovChain.TwoTypeAugmented
