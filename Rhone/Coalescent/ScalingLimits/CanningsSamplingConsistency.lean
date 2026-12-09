/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsAncestral
public import Rhone.Coalescent.KingmanRestriction

/-! # Cannings ancestral transition matrices are consistent under sampling -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Rhone.Coalescent Rhone.Combinatorics

variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)

theorem restrictAlong_kerPartition {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) :
    restrictAlong f (kerPartition g) = kerPartition (g ∘ f) := by
  refine eq_of_part_eq fun a => ?_
  ext b
  rw [part_restrictAlong, mem_pullBlock, mem_part_kerPartition, mem_part_kerPartition]
  exact Iff.rfl

theorem exists_visible_block {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α → β) (π : Finpartition (univ : Finset β))
    (B' : {B // B ∈ (restrictAlong f π).parts}) :
    ∃ B ∈ visibleParts f π, pullBlock f B = B'.1 := by
  have h : B'.1 ∈ (visibleParts f π).image (pullBlock f) := by
    rw [← parts_restrictAlong]; exact B'.2
  obtain ⟨B, hB, hB'⟩ := mem_image.mp h
  exact ⟨B, hB, hB'⟩

noncomputable def visibleBlockEmb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α → β) (π : Finpartition (univ : Finset β)) :
    {B // B ∈ (restrictAlong f π).parts} ↪ {B // B ∈ π.parts} where
  toFun B' := ⟨Classical.choose (exists_visible_block f π B'),
    visibleParts_subset f π (Classical.choose_spec (exists_visible_block f π B')).1⟩
  inj' := by
    intro B1 B2 h
    have h1 := (Classical.choose_spec (exists_visible_block f π B1)).2
    have h2 := (Classical.choose_spec (exists_visible_block f π B2)).2
    have h3 : Classical.choose (exists_visible_block f π B1) =
        Classical.choose (exists_visible_block f π B2) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← h1, ← h2, h3]

theorem visibleBlockEmb_blockOf {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α → β) (π : Finpartition (univ : Finset β)) (a : α) :
    visibleBlockEmb f π (blockOf (restrictAlong f π) a) = blockOf π (f a) := by
  apply Subtype.ext
  have hs := Classical.choose_spec (exists_visible_block f π (blockOf (restrictAlong f π) a))
  have hp : pullBlock f (π.part (f a)) = (blockOf (restrictAlong f π) a).1 := by
    rw [blockOf]; exact (part_restrictAlong f π a).symm
  exact pullBlock_injOn f π hs.1 (part_mem_visibleParts f π a) (hs.2.trans hp.symm)

theorem restrictAlong_parentPartition {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (ω : Ω) (f : α → β) (π : Finpartition (univ : Finset β))
    (ε : {B // B ∈ π.parts} ↪ M.Child ω) :
    restrictAlong f (M.parentPartition ω π ε) =
      M.parentPartition ω (restrictAlong f π) ((visibleBlockEmb f π).trans ε) := by
  unfold parentPartition
  rw [restrictAlong_kerPartition]
  congr 1
  funext a
  simp only [Function.comp_apply, Function.Embedding.trans_apply, visibleBlockEmb_blockOf]

theorem card_filter_restrict {m n : ℕ} (ω : Ω) (f : Fin m ↪ Fin n)
    (π : Finpartition (univ : Finset (Fin n))) (t : Finpartition (univ : Finset (Fin m))) :
    (univ.filter fun ε : {B // B ∈ π.parts} ↪ M.Child ω =>
        restrictAlong f (M.parentPartition ω π ε) = t).card =
      (univ.filter fun ε' : {B // B ∈ (restrictAlong f π).parts} ↪ M.Child ω =>
        M.parentPartition ω (restrictAlong f π) ε' = t).card *
        (N - (restrictAlong f π).parts.card).descFactorial
          (π.parts.card - (restrictAlong f π).parts.card) := by
  have h := card_filter_trans_embedding (C := M.Child ω) (visibleBlockEmb f π)
    (fun ε' => M.parentPartition ω (restrictAlong f π) ε' = t)
  simp only [Fintype.card_coe, M.card_child] at h
  simp only [restrictAlong_parentPartition]
  exact h

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem ancestralMatrix_lumps_restrictAlong {m n : ℕ} (hn : n ≤ N) (f : Fin m ↪ Fin n)
    (x : Finpartition (univ : Finset (Fin n))) (t : Finpartition (univ : Finset (Fin m))) :
    ∑ y with restrictAlong f y = t, M.ancestralMatrix (Fin n) x y =
      M.ancestralMatrix (Fin m) (restrictAlong f x) t := by
  have hk : x.parts.card ≤ N := card_parts_le_of_card_le (N := N) (by simpa using hn) x
  have hk' : (restrictAlong f x).parts.card ≤ x.parts.card := by
    have hinj := (visibleBlockEmb f x).injective
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hD := Nat.descFactorial_mul_descFactorial (n := N) hk'
  have hne : ((N - (restrictAlong f x).parts.card).descFactorial
      (x.parts.card - (restrictAlong f x).parts.card) : ℝ) ≠ 0 := by
    have h2 := cast_descFactorial_ne_zero (N := N) hk
    rw [← hD] at h2
    push_cast at h2
    exact left_ne_zero_of_mul h2
  unfold ancestralMatrix
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hfib : ∑ y ∈ univ.filter (fun y => restrictAlong f y = t),
      ((univ.filter fun e : {B // B ∈ x.parts} ↪ M.Child ω =>
        M.parentPartition ω x e = y).card : ℝ) =
      ((univ.filter fun e : {B // B ∈ x.parts} ↪ M.Child ω =>
        restrictAlong f (M.parentPartition ω x e) = t).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := M.parentPartition ω x)
      (s := univ.filter fun e : {B // B ∈ x.parts} ↪ M.Child ω =>
        restrictAlong f (M.parentPartition ω x e) = t)
      (t := univ.filter (fun y => restrictAlong f y = t))]
    · apply sum_congr rfl
      intro y hy
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      constructor
      · intro h; exact ⟨by rw [h]; exact hy, h⟩
      · exact fun h => h.2
    · intro e he
      simpa using he
  rw [hfib, card_filter_restrict, ← hD]
  push_cast
  have hne2 := cast_descFactorial_ne_zero (N := N) (hk'.trans hk)
  field_simp

end Rhone.MarkovChain.CanningsModel
