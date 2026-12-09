/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Uniform palette coarsening and finite partition inversion -/

@[expose] public section

namespace Rhone.Coalescent

open Finset

noncomputable def coloringsWithKernelEquiv {α β κ : Type*} (block : α → β)
    (surj : Function.Surjective block) :
    {color : α → κ // ∀ a b, color a = color b ↔ block a = block b} ≃ (β ↪ κ) := by
  classical
  let sectionOf : β → α := fun b => Classical.choose (surj b)
  have rightInv (b : β) : block (sectionOf b) = b := Classical.choose_spec (surj b)
  refine
    { toFun := fun c => ⟨c.val ∘ sectionOf, ?_⟩
      invFun := fun e => ⟨e ∘ block, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro b₁ b₂ h
    have hblock := (c.property (sectionOf b₁) (sectionOf b₂)).mp h
    simpa only [rightInv] using hblock
  · intro a b
    exact e.injective.eq_iff
  · intro c
    apply Subtype.ext
    funext a
    exact (c.property _ _).mpr (rightInv (block a))
  · intro e
    apply Function.Embedding.ext
    intro b
    change e (block (sectionOf b)) = e b
    rw [rightInv]

noncomputable def partitionBlock {n : ℕ}
    (π : Finpartition (univ : Finset (Fin n))) (a : Fin n) : π.parts :=
  ⟨π.part a, π.part_mem.mpr (mem_univ a)⟩

theorem partitionBlock_surjective {n : ℕ} (π : Finpartition (univ : Finset (Fin n))) :
    Function.Surjective (partitionBlock π) := by
  intro p
  obtain ⟨a, _, ha⟩ := π.part_surjOn p.property
  exact ⟨a, Subtype.ext ha⟩

theorem card_exactPaletteColorings {n q : ℕ} (π : Finpartition (univ : Finset (Fin n))) :
    Nat.card {color : Fin n → Fin q //
      ∀ a b, color a = color b ↔ π.part a = π.part b} =
        q.descFactorial π.parts.card := by
  let partitionColors := {color : Fin n → Fin q //
    ∀ a b, color a = color b ↔ π.part a = π.part b}
  let blockColors := {color : Fin n → Fin q //
    ∀ a b, color a = color b ↔ partitionBlock π a = partitionBlock π b}
  let e : partitionColors ≃ blockColors := Equiv.subtypeEquivRight
    (fun _ => forall_congr' fun _ => forall_congr' fun _ => by
      rw [Subtype.ext_iff]; rfl)
  rw [Nat.card_congr (e.trans (coloringsWithKernelEquiv _ (partitionBlock_surjective π))),
    Nat.card_eq_fintype_card]
  simp

theorem palette_refines_iff_part {n : ℕ}
    (π ξ : Finpartition (univ : Finset (Fin n))) :
    π ≤ ξ ↔ ∀ a b, π.part a = π.part b → ξ.part a = ξ.part b := by
  constructor
  · intro href a b hab
    obtain ⟨c, hc, hsub⟩ := href (π.part_mem.mpr (mem_univ a))
    have ha := ξ.part_eq_of_mem hc (hsub (π.mem_part (mem_univ a)))
    have hb := ξ.part_eq_of_mem hc (hsub (hab ▸ π.mem_part (mem_univ b)))
    exact ha.trans hb.symm
  · intro href p hp
    obtain ⟨a, _, ha⟩ := π.part_surjOn hp
    refine ⟨ξ.part a, ξ.part_mem.mpr (mem_univ a), ?_⟩
    intro b hb
    have heq : π.part b = π.part a := (π.part_eq_of_mem hp hb).trans ha.symm
    rw [← href b a heq]
    exact ξ.mem_part (mem_univ b)

noncomputable def paletteRefinementMap {n : ℕ}
    {π ξ : Finpartition (univ : Finset (Fin n))} (_href : π ≤ ξ) :
    π.parts → ξ.parts :=
  fun a => partitionBlock ξ (Classical.choose (partitionBlock_surjective π a))

theorem paletteRefinementMap_partitionBlock {n : ℕ}
    {π ξ : Finpartition (univ : Finset (Fin n))} (href : π ≤ ξ) (a : Fin n) :
    paletteRefinementMap href (partitionBlock π a) = partitionBlock ξ a := by
  apply Subtype.ext
  have ha := Classical.choose_spec (partitionBlock_surjective π (partitionBlock π a))
  exact (palette_refines_iff_part π ξ).mp href _ _ (congrArg Subtype.val ha)

theorem paletteRefinementMap_surjective {n : ℕ}
    {π ξ : Finpartition (univ : Finset (Fin n))} (href : π ≤ ξ) :
    Function.Surjective (paletteRefinementMap href) := by
  intro c
  obtain ⟨a, rfl⟩ := partitionBlock_surjective ξ c
  exact ⟨partitionBlock π a, paletteRefinementMap_partitionBlock href a⟩

theorem card_paletteCoarsening {n q : ℕ}
    (π ξ : Finpartition (univ : Finset (Fin n))) :
    Nat.card {color : π.parts → Fin q //
      ∀ a b, color (partitionBlock π a) = color (partitionBlock π b) ↔
        ξ.part a = ξ.part b} =
      @ite ℕ (π ≤ ξ) (Classical.propDecidable _) (q.descFactorial ξ.parts.card) 0 := by
  by_cases href : π ≤ ξ
  · rw [ite_eq_left href]
    let siteColors := {color : π.parts → Fin q //
      ∀ a b, color (partitionBlock π a) = color (partitionBlock π b) ↔
        ξ.part a = ξ.part b}
    let blocks := paletteRefinementMap href
    let blockColors := {color : π.parts → Fin q //
      ∀ a b, color a = color b ↔ blocks a = blocks b}
    let e : siteColors ≃ blockColors := Equiv.subtypeEquivRight (fun color => by
      constructor
      · intro h a b
        obtain ⟨i, rfl⟩ := partitionBlock_surjective π a
        obtain ⟨j, rfl⟩ := partitionBlock_surjective π b
        change color (partitionBlock π i) = color (partitionBlock π j) ↔
          paletteRefinementMap href (partitionBlock π i) =
            paletteRefinementMap href (partitionBlock π j)
        rw [paletteRefinementMap_partitionBlock, paletteRefinementMap_partitionBlock,
          Subtype.ext_iff]
        exact h i j
      · intro h i j
        have h' := h (partitionBlock π i) (partitionBlock π j)
        change color (partitionBlock π i) = color (partitionBlock π j) ↔
          paletteRefinementMap href (partitionBlock π i) =
            paletteRefinementMap href (partitionBlock π j) at h'
        rw [paletteRefinementMap_partitionBlock, paletteRefinementMap_partitionBlock,
          Subtype.ext_iff] at h'
        exact h')
    let embeddingColors :=
      coloringsWithKernelEquiv (κ := Fin q) _ (paletteRefinementMap_surjective href)
    rw [Nat.card_congr (e.trans embeddingColors), Nat.card_eq_fintype_card]
    simp
  · rw [ite_eq_right href]
    have hEmpty : IsEmpty {color : π.parts → Fin q //
        ∀ a b, color (partitionBlock π a) = color (partitionBlock π b) ↔
          ξ.part a = ξ.part b} := ⟨fun c => by
      apply href
      rw [palette_refines_iff_part]
      intro a b h
      exact (c.property a b).mp (congrArg c.val (Subtype.ext h))⟩
    exact Nat.card_of_isEmpty

theorem recover_weightedPaletteObservations {α : Type*} [PartialOrder α] [OrderBot α]
    [LocallyFiniteOrder α] [DecidableEq α] (truth observed preWeight postWeight : α → ℝ)
    (hpre : ∀ p, preWeight p ≠ 0) (hpost : ∀ p, postWeight p ≠ 0)
    (h : ∀ p, observed p = postWeight p * ∑ ξ ∈ Iic p, preWeight ξ * truth ξ)
    (p : α) :
    truth p = (∑ ξ ∈ Iic p,
      IncidenceAlgebra.mu ℝ ξ p * (observed ξ / postWeight ξ)) / preWeight p := by
  have relation p : observed p / postWeight p = ∑ ξ ∈ Iic p, preWeight ξ * truth ξ := by
    apply (div_eq_iff (hpost p)).mpr
    rw [h p, mul_comm]
  have inv := IncidenceAlgebra.moebius_inversion_bot
    (fun ξ => preWeight ξ * truth ξ) (fun ξ => observed ξ / postWeight ξ) relation p
  exact (eq_div_iff (hpre p)).mpr (by simpa only [mul_comm (truth p)] using inv)

theorem recover_palettePartitionObservations {n q : ℕ} (hnq : n ≤ q) (hq : 0 < q)
    (truth observed : Finpartition (univ : Finset (Fin n)) → ℝ)
    [LocallyFiniteOrder (Finpartition (univ : Finset (Fin n)))]
    (h : ∀ p, observed p = (q.descFactorial p.parts.card : ℝ) *
      ∑ ξ ∈ Iic p, (q : ℝ)⁻¹ ^ ξ.parts.card * truth ξ)
    (p : Finpartition (univ : Finset (Fin n))) :
    truth p = (∑ ξ ∈ Iic p,
      IncidenceAlgebra.mu ℝ ξ p * (observed ξ / (q.descFactorial ξ.parts.card : ℝ))) /
        ((q : ℝ)⁻¹ ^ p.parts.card) := by
  apply recover_weightedPaletteObservations truth observed
  · intro ξ
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    exact pow_ne_zero _ (inv_ne_zero hqR)
  · intro ξ
    apply Nat.cast_ne_zero.mpr
    apply (Nat.descFactorial_pos.mpr ?_).ne'
    exact ξ.card_parts_le_card.trans (by simpa using hnq)
  · exact h

end Rhone.Coalescent
