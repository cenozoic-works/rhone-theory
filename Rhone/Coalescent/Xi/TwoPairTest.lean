/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Generator

/-! # The four-label two-pair test for single-family Xi sources -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.Coalescent Finset Filter Function
open scoped ENNReal

def xiTwoPairGroup (a : Fin 4) : Bool := decide (a.val < 2)

def xiTwoPairPartition : Finpartition (univ : Finset (Fin 4)) :=
  kerPartition xiTwoPairGroup

private theorem leftPair_mem : ({0, 1} : Finset (Fin 4)) ∈ xiTwoPairPartition.parts := by
  have he : xiTwoPairPartition.part 0 = {0, 1} := by
    ext a
    rw [xiTwoPairPartition, mem_part_kerPartition]
    fin_cases a <;> decide
  rw [← he]
  exact xiTwoPairPartition.part_mem.2 (mem_univ _)

private theorem rightPair_mem : ({2, 3} : Finset (Fin 4)) ∈ xiTwoPairPartition.parts := by
  have he : xiTwoPairPartition.part 2 = {2, 3} := by
    ext a
    rw [xiTwoPairPartition, mem_part_kerPartition]
    fin_cases a <;> decide
  rw [← he]
  exact xiTwoPairPartition.part_mem.2 (mem_univ _)

private theorem leftPair_notMem_bot :
    ({0, 1} : Finset (Fin 4)) ∉ (⊥ : Finpartition (univ : Finset (Fin 4))).parts := by
  intro h
  rw [Finpartition.parts_bot] at h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
  have hc := congrArg Finset.card ha
  simp at hc

private theorem rightPair_notMem_bot :
    ({2, 3} : Finset (Fin 4)) ∉ (⊥ : Finpartition (univ : Finset (Fin 4))).parts := by
  intro h
  rw [Finpartition.parts_bot] at h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
  have hc := congrArg Finset.card ha
  simp at hc

theorem xiTwoPairPartition_ne_bot : xiTwoPairPartition ≠ ⊥ :=
  fun h => leftPair_notMem_bot (h ▸ leftPair_mem)

theorem mergeBlocks_bot_ne_xiTwoPairPartition {s : Finset (Finset (Fin 4))}
    (hs : s ∈ mergeSets (⊥ : Finpartition (univ : Finset (Fin 4)))) :
    mergeBlocks ⊥ s ≠ xiTwoPairPartition := by
  intro he
  have hparts := parts_mergeBlocks (mem_mergeSets.1 hs).1
    (card_pos.1 (by have := (mem_mergeSets.1 hs).2; omega))
  rw [he] at hparts
  have hL := leftPair_mem
  have hR := rightPair_mem
  simp only [hparts, mem_insert] at hL hR
  obtain hl | hl := hL
  · obtain hr | hr := hR
    · exact (show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide) (hl.trans hr.symm)
    · exact rightPair_notMem_bot (sdiff_subset hr)
  · exact leftPair_notMem_bot (sdiff_subset hl)

private noncomputable def probeIndex (a : Fin 4) : ℕ :=
  (xiBlockIndex (⊥ : Finpartition (univ : Finset (Fin 4))) a).val

private theorem probeIndex_injective : Injective probeIndex := by
  intro a b hab
  have he := (xiBlockIndex_eq_iff (⊥ : Finpartition (univ : Finset (Fin 4))) a b).mp
    (Fin.ext hab)
  simpa only [part_bot, Finset.singleton_inj] using he

private def probeWord (a : Fin 4) : ℕ := if xiTwoPairGroup a then 1 else 2

private theorem xiCoagulate_eq_twoPair_of_probeWord (z : ℕ → ℕ)
    (hz : ∀ a, z (probeIndex a) = probeWord a) :
    xiCoagulate (⊥ : Finpartition (univ : Finset (Fin 4))) z = xiTwoPairPartition := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [xiCoagulate_mem_part_iff, xiColourTag_eq_iff, xiTwoPairPartition, mem_part_kerPartition]
  change xiBlockIndex _ a = xiBlockIndex _ b ∨
      (z (probeIndex a) = z (probeIndex b) ∧ 1 ≤ z (probeIndex a)) ↔
    xiTwoPairGroup a = xiTwoPairGroup b
  rw [hz, hz]
  constructor
  · rintro (he | ⟨he, _⟩)
    · have hab := probeIndex_injective (congrArg Fin.val he)
      exact congrArg xiTwoPairGroup hab
    · cases ha : xiTwoPairGroup a <;> cases hb : xiTwoPairGroup b <;> simp_all [probeWord]
  · intro he
    exact Or.inr ⟨by simp [probeWord, he], by unfold probeWord; split <;> decide⟩

theorem xiPaintboxLaw_twoPair_pos (p : RankedMass) (hp : p.1 2 ≠ 0) :
    0 < xiPaintboxLaw p (⊥ : Finpartition (univ : Finset (Fin 4))) {xiTwoPairPartition} := by
  let A : Set (ℕ → ℕ) := {z | ∀ a, z (probeIndex a) = probeWord a}
  have hA : iidColourMeasure p.1 A = ∏ a, p.1 (probeWord a) :=
    Rhone.Coalescent.MohleSagitov.XiExpansion.iidColourMeasure_cylinder p.1
      probeIndex probeIndex_injective probeWord
  have hp₁ : 0 < p.1 1 := (pos_iff_ne_zero.mpr hp).trans_le (p.2 (by decide : 0 ≤ 1))
  have hpos : 0 < iidColourMeasure p.1 A := by
    rw [hA]
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by
      unfold probeWord
      split
      · exact hp₁.ne'
      · exact hp
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate _) MeasurableSet.of_discrete]
  exact hpos.trans_le (measure_mono fun z hz => xiCoagulate_eq_twoPair_of_probeWord z hz)

theorem xiPaintboxQ_twoPair_pos (p : RankedMass) (hp : p.1 2 ≠ 0) :
    0 < xiPaintboxQ p (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition := by
  have hC : paintboxCollisionMass p ≠ 0 :=
    fun h => hp ((paintboxCollisionMass_eq_zero_iff p).1 h 1)
  simp only [xiPaintboxQ, ite_eq_right hC, ite_eq_right xiTwoPairPartition_ne_bot, sub_zero]
  exact div_pos (ENNReal.toReal_pos (xiPaintboxLaw_twoPair_pos p hp).ne'
    (measure_ne_top _ _)) (ENNReal.toReal_pos hC
      (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)))

theorem xiPaintboxQ_twoPair_singleFamily (x : unitInterval) :
    xiPaintboxQ (singleFamilyRankedMass x)
      (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition = 0 := by
  rw [xiPaintboxQ_singleFamilyRankedMass_offdiag _ _ _ xiTwoPairPartition_ne_bot]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right (mergeBlocks_bot_ne_xiTwoPairPartition hs)

end Rhone.Coalescent.ExchangeablePartition
