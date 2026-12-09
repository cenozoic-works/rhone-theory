/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Rhone.Coalescent.CanningsAncestral

/-! # Finite paintbox laws with a marked colliding pair -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.Combinatorics
open scoped ENNReal

noncomputable section

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private abbrev Part (α : Type*) [Fintype α] [DecidableEq α] := Finpartition (univ : Finset α)

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev Marked := Fin 2 ⊕ α

private def firstMark : Marked (α := α) := Sum.inl 0
private def secondMark : Marked (α := α) := Sum.inl 1

omit [Fintype α] [DecidableEq α] in
private theorem firstMark_ne_secondMark :
    (firstMark : Marked (α := α)) ≠ secondMark := by simp [firstMark, secondMark]

private theorem blockIndex_bot_injective {β : Type*} [Fintype β] [DecidableEq β] :
    Function.Injective (xiBlockIndex (⊥ : Part β)) := by
  intro a b h
  have he := (xiBlockIndex_eq_iff (⊥ : Part β) a b).mp h
  simpa only [part_bot, singleton_inj] using he

private def markedPairFiber (q : Part α) : Finset (Part (Marked (α := α))) :=
  univ.filter fun σ => secondMark ∈ σ.part firstMark ∧ restrictAlong Sum.inr σ = q

private theorem markedPairFiber_ne_bot (q : Part α) {σ : Part (Marked (α := α))}
    (h : σ ∈ markedPairFiber q) : σ ≠ ⊥ := by
  intro he
  have hm := (mem_filter.mp h).2.1
  rw [he, part_bot, mem_singleton] at hm
  exact firstMark_ne_secondMark hm.symm

private theorem restrictAlong_xiCoagulate_bot {β : Type*} [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (z : ℕ → ℕ) :
    restrictAlong f (xiCoagulate (⊥ : Part β) z) =
      kerPartition
        (fun a => let c := z (xiBlockIndex (⊥ : Part β) (f a)).val
                  if c = 0 then Sum.inl a else Sum.inr c) := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [part_restrictAlong, mem_pullBlock, xiCoagulate_mem_part_iff,
    xiColourTag_eq_iff, mem_part_kerPartition]
  have h : xiBlockIndex (⊥ : Part β) (f a) = xiBlockIndex (⊥ : Part β) (f b) ↔ a = b :=
    (blockIndex_bot_injective.comp hf).eq_iff
  rw [h]
  let x := z (xiBlockIndex (⊥ : Part β) (f a)).val
  let y := z (xiBlockIndex (⊥ : Part β) (f b)).val
  change a = b ∨ (x = y ∧ 1 ≤ x) ↔
    (if x = 0 then Sum.inl a else Sum.inr x) =
      (if y = 0 then Sum.inl b else Sum.inr y)
  by_cases hxy : a = b
  · subst b
    simp [x, y]
  · by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp [hx, hy, hxy]
    · simp [hx, hy, hxy, Ne.symm hy]
    · simp [hy, hxy, hx]
    · have hpos : 1 ≤ x := by omega
      simp [hx, hy, hxy, hpos]

omit [Fintype α] [DecidableEq α] in
private theorem iidMarkedPair_factor [Finite α] (p : RankedMass) (i j : ℕ) (hij : i ≠ j)
    (r : α → ℕ) (hi : ∀ a, r a ≠ i) (hj : ∀ a, r a ≠ j)
    (S : Set (α → ℕ)) (hS : MeasurableSet S) :
    iidColourMeasure p.1
        ({z | z i = z j ∧ 1 ≤ z i} ∩ {z | (fun a => z (r a)) ∈ S}) =
      paintboxCollisionMass p * iidColourMeasure p.1 {z | (fun a => z (r a)) ∈ S} := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let A : Finset ℕ := {i, j}
  let B : Finset ℕ := univ.image r
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx'
    rcases mem_insert.mp hx with h | h
    · exact hi a h
    · exact hj a (mem_singleton.mp h)
  let iA : A := ⟨i, by simp [A]⟩
  let jA : A := ⟨j, by simp [A]⟩
  let rB (a : α) : B := ⟨r a, mem_image_of_mem r (mem_univ a)⟩
  let P : Set (A → ℕ) := {v | v iA = v jA ∧ 1 ≤ v iA}
  let T : Set (B → ℕ) := (fun v a => v (rB a)) ⁻¹' S
  have hP : MeasurableSet P :=
    (measurableSet_eq_fun (measurable_pi_apply iA) (measurable_pi_apply jA)).inter
      ((measurable_pi_apply iA) (MeasurableSet.of_discrete : MeasurableSet (Set.Ici 1)))
  have hT : MeasurableSet T := (measurable_pi_iff.mpr fun a => measurable_pi_apply (rB a)) hS
  have hInd := (iidColourMeasure_iIndepFun p.1).indepFun_finset A B hAB
    (fun a => measurable_pi_apply a)
  have h := hInd.measure_inter_preimage_eq_mul P T hP hT
  change iidColourMeasure p.1
      ({z | z i = z j ∧ 1 ≤ z i} ∩ {z | (fun a => z (r a)) ∈ S}) =
    iidColourMeasure p.1 {z | z i = z j ∧ 1 ≤ z i} *
      iidColourMeasure p.1 {z | (fun a => z (r a)) ∈ S} at h
  rw [iidColourMeasure_pair_collision p i j hij] at h
  exact h

/-- Source: schweinsberg2000, Prop. 4, Prop. 6, pp. 20--22. -/
theorem xiPaintboxLaw_markedPair_factor (p : RankedMass)
    (q : Finpartition (univ : Finset α)) :
    xiPaintboxLaw p (⊥ : Finpartition (univ : Finset (Fin 2 ⊕ α)))
        {σ | (Sum.inl (1 : Fin 2)) ∈ σ.part (Sum.inl (0 : Fin 2)) ∧
          restrictAlong Sum.inr σ = q} =
      paintboxCollisionMass p * xiPaintboxLaw p (⊥ : Finpartition (univ : Finset α)) {q} := by
  classical
  let π : Part (Marked (α := α)) := ⊥
  let i := (xiBlockIndex π firstMark).val
  let j := (xiBlockIndex π secondMark).val
  let r (a : α) := (xiBlockIndex π (Sum.inr a)).val
  have hij : i ≠ j := fun h => firstMark_ne_secondMark
    (blockIndex_bot_injective (Fin.ext h))
  have hi (a : α) : r a ≠ i := by
    intro h
    have he : (Sum.inr a : Marked (α := α)) = firstMark :=
      blockIndex_bot_injective (Fin.ext h)
    simp [firstMark] at he
  have hj (a : α) : r a ≠ j := by
    intro h
    have he : (Sum.inr a : Marked (α := α)) = secondMark :=
      blockIndex_bot_injective (Fin.ext h)
    simp [secondMark] at he
  let S : Set (α → ℕ) := {v | kerPartition
    (fun a => if v a = 0 then Sum.inl a else Sum.inr (v a)) = q}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hrest (z : ℕ → ℕ) : restrictAlong Sum.inr (xiCoagulate π z) = q ↔
      (fun a => z (r a)) ∈ S := by
    rw [show restrictAlong Sum.inr (xiCoagulate π z) = _ from
      restrictAlong_xiCoagulate_bot (f := Sum.inr) Sum.inr_injective z]
    rfl
  have hpair (z : ℕ → ℕ) :
      secondMark ∈ (xiCoagulate π z).part firstMark ↔ z i = z j ∧ 1 ≤ z i := by
    rw [xiCoagulate_mem_part_iff, xiColourTag_eq_iff, or_iff_right]
    · exact fun h => hij (congrArg Fin.val h)
  have hrestLaw : iidColourMeasure p.1 {z | (fun a => z (r a)) ∈ S} =
      xiPaintboxLaw p (⊥ : Part α) {q} := by
    have h := xiPaintboxLaw_restrictAlong p (Sum.inr : α → Fin 2 ⊕ α) π
    rw [show restrictAlong Sum.inr π = ⊥ from restrictAlong_bot Sum.inr_injective] at h
    rw [← h, xiPaintboxLaw, Measure.map_map Measurable.of_discrete (measurable_xiCoagulate π),
      Measure.map_apply (Measurable.of_discrete.comp (measurable_xiCoagulate π))
        (measurableSet_singleton q)]
    congr 1
    ext z
    exact (hrest z).symm
  change xiPaintboxLaw p π {σ | secondMark ∈ σ.part firstMark ∧ restrictAlong Sum.inr σ = q} = _
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) MeasurableSet.of_discrete]
  have he : xiCoagulate π ⁻¹' {σ | secondMark ∈ σ.part firstMark ∧ restrictAlong Sum.inr σ = q} =
      {z | z i = z j ∧ 1 ≤ z i} ∩ {z | (fun a => z (r a)) ∈ S} := by
    ext z
    exact and_congr (hpair z) (hrest z)
  rw [he, iidMarkedPair_factor p i j hij r hi hj S hS, hrestLaw]

private theorem kingmanQ_markedPair_sum (q : Part α) :
    (∑ σ ∈ markedPairFiber q, (partitionChain (Marked (α := α))).Q ⊥ σ) =
      if q = (⊥ : Part α) then 1 else 0 := by
  classical
  let π : Part (Marked (α := α)) := ⊥
  let x := blockOf π firstMark
  let y := blockOf π secondMark
  have hxy : x ≠ y := by
    intro h
    apply (firstMark_ne_secondMark (α := α))
    have he := congrArg Subtype.val h
    simpa only [x, y, blockOf, π, part_bot, singleton_inj] using he
  let s : Finset (Finset (Marked (α := α))) := {x.1, y.1}
  let τ := mergeBlocks π s
  have hs : s ⊆ π.parts := pair_subset_parts x y
  have hs2 : s.card = 2 := card_pair (fun h => hxy (Subtype.ext h))
  have ht : τ ∈ merges π := mergeBlocks_pair_mem_merges hxy
  have htmark : secondMark ∈ τ.part firstMark := by
    rw [show τ = mergeBlocks π s from rfl, mem_part_mergeBlocks hs (by simp [s])]
    exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
  have hvisible : ¬ s ⊆ visibleParts (Sum.inr : α → Marked (α := α)) π := by
    intro h
    obtain ⟨a, ha⟩ := (mem_filter.mp (h (mem_insert_self _ _))).2
    have hm := mem_pullBlock.mp ha
    change (Sum.inr a : Marked (α := α)) ∈ π.part firstMark at hm
    simp [π, part_bot, firstMark] at hm
  have htr : restrictAlong Sum.inr τ = (⊥ : Part α) := by
    rw [show τ = mergeBlocks π s from rfl,
      restrictAlong_mergeBlocks_of_not_subset hs hs2 hvisible,
      show restrictAlong Sum.inr π = (⊥ : Part α) from restrictAlong_bot Sum.inr_injective]
  have hτmem : τ ∈ markedPairFiber q ↔ (⊥ : Part α) = q := by
    simp [markedPairFiber, htmark, htr]
  have hu (σ : Part (Marked (α := α))) (hσ : σ ∈ markedPairFiber q) :
      σ ∈ merges π ↔ σ = τ := by
    constructor
    · intro hm
      obtain ⟨a, b, hab, he⟩ := exists_pair_of_mem_merges hm
      have hh := (mem_filter.mp hσ).2.1
      rw [he, mem_part_mergeBlocks (pair_subset_parts a b) (by simp)] at hh
      rcases hh with hh | hh
      · have hsub : s ⊆ {a.1, b.1} := by
          change ({x.1, y.1} : Finset (Finset (Marked (α := α)))) ⊆ {a.1, b.1}
          rw [insert_subset_iff, singleton_subset_iff]
          exact hh
        have heq : s = {a.1, b.1} :=
          eq_of_subset_of_card_le hsub
            ((card_pair (fun h => hab (Subtype.ext h))).le.trans_eq hs2.symm)
        rw [he, ← heq]
      · change (⊥ : Part (Marked (α := α))).part secondMark =
          (⊥ : Part (Marked (α := α))).part firstMark at hh
        rw [part_bot, part_bot, singleton_inj] at hh
        exact (firstMark_ne_secondMark hh.symm).elim
    · rintro rfl
      exact ht
  change (∑ σ ∈ markedPairFiber q, (partitionChain (Marked (α := α))).Q π σ) = _
  calc
    _ = ∑ σ ∈ markedPairFiber q, if σ = τ then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro σ hσ
      have hne : σ ≠ π := markedPairFiber_ne_bot q hσ
      simp only [partitionChain_Q, partitionQ, hu σ hσ, ite_eq_right hne, sub_zero]
    _ = _ := by
      rw [sum_ite_eq']
      simp only [hτmem, eq_comm]

/-- Source: schweinsberg2000, Prop. 4, Prop. 6, pp. 20--22. -/
theorem xiPaintboxQ_markedPair_sum (p : RankedMass)
    (q : Finpartition (univ : Finset α)) :
    (∑ σ with (Sum.inl (1 : Fin 2)) ∈ σ.part (Sum.inl (0 : Fin 2)) ∧
        restrictAlong Sum.inr σ = q,
      xiPaintboxQ (α := Fin 2 ⊕ α) p ⊥ σ) =
        (xiPaintboxLaw p (⊥ : Finpartition (univ : Finset α)) {q}).toReal := by
  classical
  let π : Part (Marked (α := α)) := ⊥
  change (∑ σ ∈ markedPairFiber q, xiPaintboxQ p π σ) = _
  by_cases hp : paintboxCollisionMass p = 0
  · simp only [xiPaintboxQ, ite_eq_left hp]
    rw [show π = ⊥ from rfl, kingmanQ_markedPair_sum, xiPaintboxLaw_of_zero p hp]
    rw [Measure.dirac_apply' _ (measurableSet_singleton q)]
    by_cases hq : q = (⊥ : Part α)
    · subst q
      simp
    · simp [hq, Ne.symm hq]
  · have hp' : (paintboxCollisionMass p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr
        ⟨hp, ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)⟩
    calc
      _ = ∑ σ ∈ markedPairFiber q,
          (xiPaintboxLaw p π {σ}).toReal / (paintboxCollisionMass p).toReal := by
        apply sum_congr rfl
        intro σ hσ
        rw [xiPaintboxQ, ite_eq_right hp, ite_eq_right (markedPairFiber_ne_bot q hσ), sub_zero]
      _ = _ := by
        rw [← sum_div]
        change (∑ σ ∈ markedPairFiber q, (xiPaintboxLaw p π).real {σ}) /
          (paintboxCollisionMass p).toReal = _
        rw [sum_measureReal_singleton, measureReal_def]
        have hset : (↑(markedPairFiber q) : Set (Part (Marked (α := α)))) =
            {σ | secondMark ∈ σ.part firstMark ∧ restrictAlong Sum.inr σ = q} := by
          ext σ
          simp [markedPairFiber]
        have hFactor := xiPaintboxLaw_markedPair_factor p q
        change xiPaintboxLaw p π
          {σ | secondMark ∈ σ.part firstMark ∧ restrictAlong Sum.inr σ = q} = _ at hFactor
        rw [hset, hFactor, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hp']

/-- Source: schweinsberg2000, Prop. 4, Prop. 6, pp. 20--22. -/
theorem xiPartitionChain_markedPair_sum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (q : Finpartition (univ : Finset α)) :
    (∑ σ with (Sum.inl (1 : Fin 2)) ∈ σ.part (Sum.inl (0 : Fin 2)) ∧
        restrictAlong Sum.inr σ = q,
      (xiPartitionChain (α := Fin 2 ⊕ α) Ξ).Q ⊥ σ) =
        ∫ p, (xiPaintboxLaw p (⊥ : Finpartition (univ : Finset α)) {q}).toReal ∂Ξ := by
  classical
  change (∑ σ ∈ markedPairFiber q, ∫ p, xiPaintboxQ (α := Fin 2 ⊕ α) p ⊥ σ ∂Ξ) = _
  rw [← integral_finsetSum _ (fun σ _ => integrable_xiPaintboxQ Ξ ⊥ σ)]
  exact integral_congr_ae (ae_of_all _ fun p => xiPaintboxQ_markedPair_sum p q)

end

end Rhone.Coalescent.ExchangeablePartition
