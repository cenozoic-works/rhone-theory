/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Monotone
public import Rhone.MarkovChain.ClosedSet

/-! # Absorbing a sample in a low-to-one-founder backward transition -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory Rhone.Coalescent
open scoped ENNReal

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

def twoTypeAbsorbedStates : Finset (TwoTypeLineageState N α) :=
  univ.filter (fun x => x.partition = (⊤ : Parts))

private theorem kerPartition_const_top {E : Type*} [DecidableEq E] (c : E) :
    kerPartition (fun _ : α => c) = (⊤ : Parts) := by
  apply finpartition_eq_of_mem_part_iff
  intro i j
  have htop : (⊤ : Parts).part i = univ :=
    mem_singleton.mp (Finpartition.parts_top_subset _
      ((⊤ : Parts).part_mem.mpr (mem_univ i)))
  rw [mem_part_kerPartition, htop]
  simp

theorem twoTypeAbsorbedStates_closed (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (C : FinChain (Fin (N + 1))) :
    (chain (α := α) hN w ρ ε hw hρ hε C).IsClosedSet twoTypeAbsorbedStates := by
  intro x hx y hy
  by_contra hxy
  have he : chainForAll w ρ ε hw hρ hε C = chain (α := α) hN w ρ ε hw hρ hε C := by
    simp [chainForAll, hN]
  have hp := chainForAll_partition_le_of_ne_zero w ρ ε hw hρ hε C (he.symm ▸ hxy)
  have hx' : x.partition = ⊤ := (mem_filter.mp hx).2
  apply hy
  exact mem_filter.mpr ⟨mem_univ _, top_le_iff.mp (hx' ▸ hp)⟩

private theorem blockParentMeasure_singleton_high_of_one (hN : 0 < N) (j : Fin (N + 1))
    (hj : j.val = 1) (hjN : 1 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin j.val) :
    blockParentMeasure hN j w ρ ε hw hρ hε false {Sum.inr u} =
      ENNReal.ofReal (highParentGivenLow N w ρ ε 1) := by
  have h0 : j.val ≠ 0 := by omega
  have h1 : j.val ≠ N := by omega
  unfold blockParentMeasure
  simp only [dite_eq_right h0, dite_eq_right h1]
  have hp :
      (posteriorHigh j hw hρ hε false : ℝ) = highParentGivenLow N w ρ ε 1 := by
    simp [posteriorHigh, hj]
  have hhi : Sum.inr ⁻¹' ({Sum.inr u} : Set (ParentId j)) = Set.univ := by
    ext k
    have hk : k = u := Fin.ext (by have := k.isLt; have := u.isLt; omega)
    simp [hk]
  have hlo : Sum.inl ⁻¹' ({Sum.inr u} : Set (ParentId j)) = ∅ := by
    ext k
    simp
  rw [Measure.add_apply]
  simp only [Measure.smul_apply, smul_eq_mul, highParentIdentity, lowParentIdentity,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hhi, hlo,
    measure_univ, measure_empty, mul_zero, mul_one, add_zero, hp]

theorem conditionalRow_absorbed_ge_singleFounder (hN : 0 < N) (j : Fin (N + 1))
    (hj : j.val = 1) (hjN : 1 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (x : TwoTypeLineageState N α) (hx : x.count = 0) :
    (highParentGivenLow N w ρ ε 1) ^ Fintype.card α ≤
      (conditionalRow hN w ρ ε hw hρ hε j x).real {y | y.partition = ⊤} := by
  let b := highParentGivenLow N w ρ ε 1
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := highParentGivenLow_mem_unitInterval hjN.le hw hρ hε
  let u : Fin j.val := ⟨0, by omega⟩
  let a : {B // B ∈ x.partition.parts} → ParentId j := fun _ => Sum.inr u
  have htop : (assignmentOutput j x a).partition = ⊤ := by
    rw [assignmentOutput_partition]
    exact kerPartition_const_top (Sum.inr u)
  have hsub : ({a} : Set ({B // B ∈ x.partition.parts} → ParentId j)) ⊆
      (assignmentOutput j x) ⁻¹' {y | y.partition = ⊤} := by
    rintro f hf
    have he := Set.mem_singleton_iff.mp hf
    subst f
    exact htop
  have hx' : x.highBlocks = ∅ := x.2.2.property.2 hx
  have hmass : (parentAssignments hN w ρ ε hw hρ hε j x).real {a} =
      b ^ x.partition.parts.card := by
    let (B : {B // B ∈ x.partition.parts}) := blockParentMeasure_probability hN j w ρ ε
      hw hρ hε (decide (B.val ∈ x.highBlocks))
    unfold parentAssignments
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [hx', notMem_empty, decide_false, a,
      blockParentMeasure_singleton_high_of_one hN j hj hjN w ρ ε hw hρ hε u,
      prod_const, card_univ, Fintype.card_coe]
    rw [ENNReal.toReal_ofReal (show 0 ≤ highParentGivenLow N w ρ ε 1 from hb.1)]
  have hcard : x.partition.parts.card ≤ Fintype.card α :=
    x.partition.card_parts_le_card.trans_eq card_univ
  rw [conditionalRow, map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have hm := measureReal_mono
    (μ := parentAssignments hN w ρ ε hw hρ hε j x) hsub
  rw [hmass] at hm
  exact (pow_le_pow_of_le_one hb.1 hb.2 hcard).trans hm

end Rhone.MarkovChain.TwoTypeAugmented
