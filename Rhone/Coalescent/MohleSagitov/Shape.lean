/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.Counting
public import Mathlib.Logic.Equiv.Fintype

/-! # Exact Cannings ancestral shape coefficients -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset

noncomputable def parentMapKernelEquiv {β γ ι : Type*} (q : β → γ)
    (hq : Function.Surjective q) :
    {h : β → ι // ∀ i j, h i = h j ↔ q i = q j} ≃ (γ ↪ ι) := by
  classical
  let r : γ → β := fun a => Classical.choose (hq a)
  have hr (a : γ) : q (r a) = a := Classical.choose_spec (hq a)
  refine {
    toFun := fun h => ⟨fun a => h.val (r a), ?_⟩
    invFun := fun j => ⟨fun i => j (q i), fun i k => j.injective.eq_iff⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro a b hab
    have hh := (h.property (r a) (r b)).mp hab
    simpa only [hr] using hh
  · intro h
    apply Subtype.ext
    funext i
    exact (h.property (r (q i)) i).mpr (hr (q i))
  · intro j
    apply Function.Embedding.ext
    intro a
    exact congrArg j (hr a)

theorem parentMapKernelEquiv_comp {β γ ι : Type*} (q : β → γ)
    (hq : Function.Surjective q)
    (h : {h : β → ι // ∀ i j, h i = h j ↔ q i = q j}) :
    (fun i => parentMapKernelEquiv q hq h (q i)) = h.val := by
  exact congrArg Subtype.val ((parentMapKernelEquiv q hq).left_inv h)

theorem parentMultiplicity_perm {β ι : Type*} (h : β → ι) (τ : Equiv.Perm ι) (p : ι) :
    parentMultiplicity (fun i => τ (h i)) p = parentMultiplicity h (τ.symm p) := by
  unfold parentMultiplicity
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => (τ.eq_symm_apply).symm))

theorem card_parentMaps_sameKernel {β γ ι : Type*} [Finite γ] [Finite ι]
    (q : β → γ) (hq : Function.Surjective q) :
    Nat.card {h : β → ι // ∀ i j, h i = h j ↔ q i = q j} =
      (Nat.card ι).descFactorial (Nat.card γ) := by
  let : Fintype γ := Fintype.ofFinite γ
  let : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_congr (parentMapKernelEquiv q hq), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem parentMultiplicity_pos_iff {β ι : Type*} [Fintype β] [DecidableEq ι]
    (h : β → ι) (p : ι) :
    0 < parentMultiplicity h p ↔ p ∈ univ.image h := by
  classical
  simp only [parentMultiplicity, Nat.card_pos_iff, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨⟨i, hi⟩⟩, inferInstance⟩

theorem kerPartition_blockOf_eq_iff {α ι : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq ι] (π : Finpartition (univ : Finset α))
    (h g : {B // B ∈ π.parts} → ι) :
    kerPartition (fun a => h (blockOf π a)) =
      kerPartition (fun a => g (blockOf π a)) ↔
        ∀ B C, h B = h C ↔ g B = g C := by
  constructor
  · intro he B C
    obtain ⟨a, _, ha⟩ := exists_blockOf_eq B
    obtain ⟨b, _, hb⟩ := exists_blockOf_eq C
    have hm := congrArg (fun P : Finpartition (univ : Finset α) => b ∈ P.part a) he
    simpa only [mem_part_kerPartition, ha, hb, eq_iff_iff] using hm
  · intro he
    apply finpartition_eq_of_mem_part_iff
    intro a b
    simpa only [mem_part_kerPartition] using he (blockOf π a) (blockOf π b)

theorem card_parentMaps_sameKernel_fin {β : Type*} [Fintype β] [DecidableEq β]
    {N : ℕ} (g : β → Fin N) :
    (univ.filter (fun h : β → Fin N => ∀ i j, h i = h j ↔ g i = g j)).card =
      N.descFactorial (univ.image g).card := by
  classical
  let s := univ.image g
  let q : β → s := fun i => ⟨g i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hq : Function.Surjective q := by
    rintro ⟨p, hp⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    exact ⟨i, Subtype.ext hi⟩
  have he : (fun h : β → Fin N => ∀ i j, h i = h j ↔ g i = g j) =
      (fun h : β → Fin N => ∀ i j, h i = h j ↔ q i = q j) := by
    funext h
    apply propext
    constructor <;> intro hh i j
    · exact (hh i j).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · exact (hh i j).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hc := Nat.card_congr (Equiv.subtypeEquivRight (fun h =>
    Iff.of_eq (congrFun he h)))
  rw [hc, card_parentMaps_sameKernel q hq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe, s]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def refinementBlockMap {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) :
    {B // B ∈ π.parts} → {C // C ∈ σ.parts} := fun B =>
  ⟨Classical.choose (hπσ B.property), (Classical.choose_spec (hπσ B.property)).1⟩

theorem subset_refinementBlockMap {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (B : {B // B ∈ π.parts}) :
    B.val ⊆ (refinementBlockMap hπσ B).val :=
  (Classical.choose_spec (hπσ B.property)).2

theorem refinementBlockMap_blockOf {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (a : α) :
    refinementBlockMap hπσ (blockOf π a) = blockOf σ a := by
  apply Subtype.ext
  exact (σ.part_eq_of_mem (refinementBlockMap hπσ (blockOf π a)).property
    (subset_refinementBlockMap hπσ (blockOf π a) (π.mem_part (mem_univ a)))).symm

theorem refinementBlockMap_surjective {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) :
    Function.Surjective (refinementBlockMap hπσ) := by
  intro C
  obtain ⟨a, _, ha⟩ := exists_blockOf_eq C
  exact ⟨blockOf π a, (refinementBlockMap_blockOf hπσ a).trans ha⟩

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem kerPartition_refinementBlockMap {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (j : {C // C ∈ σ.parts} ↪ ι) :
    kerPartition (fun a => j (refinementBlockMap hπσ (blockOf π a))) = σ := by
  simp_rw [refinementBlockMap_blockOf]
  exact kerPartition_blockOf_of_injective j j.injective

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem le_kerPartition_blockOf {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (π : Finpartition (univ : Finset α))
    (h : {B // B ∈ π.parts} → ι) :
    π ≤ kerPartition (fun a => h (blockOf π a)) := by
  intro B hB
  obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hB
  refine ⟨(kerPartition (fun a => h (blockOf π a))).part a,
    (kerPartition (fun a => h (blockOf π a))).part_mem.mpr (mem_univ a), ?_⟩
  intro b hb
  rw [mem_part_kerPartition]
  apply congrArg h
  apply Subtype.ext
  exact (π.part_eq_of_mem hB ha).trans (π.part_eq_of_mem hB hb).symm

theorem refinementBlockMap_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (B : {B // B ∈ π.parts}) (C : {C // C ∈ σ.parts}) :
    refinementBlockMap hπσ B = C ↔ B.val ⊆ C.val := by
  constructor
  · intro he
    exact he ▸ subset_refinementBlockMap hπσ B
  · intro hs
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts B.property
    apply Subtype.ext
    exact (σ.part_eq_of_mem (refinementBlockMap hπσ B).property
      (subset_refinementBlockMap hπσ B ha)).symm.trans
      (σ.part_eq_of_mem C.property (hs ha))

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem parentMultiplicity_refinementBlockMap {α ι : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (j : {C // C ∈ σ.parts} ↪ ι) (C : {C // C ∈ σ.parts}) :
    parentMultiplicity (fun B => j (refinementBlockMap hπσ B)) (j C) =
      Nat.card {B : {B // B ∈ π.parts} // B.val ⊆ C.val} := by
  unfold parentMultiplicity
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun B =>
    j.injective.eq_iff.trans (refinementBlockMap_eq_iff hπσ B C))

theorem card_image_refinementBlockMap {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (j : {C // C ∈ σ.parts} ↪ ι) :
    (univ.image (fun B => j (refinementBlockMap hπσ B))).card = σ.parts.card := by
  have he : univ.image (fun B => j (refinementBlockMap hπσ B)) = univ.image j := by
    ext p
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨B, hB⟩
      exact ⟨refinementBlockMap hπσ B, hB⟩
    · rintro ⟨C, hC⟩
      obtain ⟨B, hB⟩ := refinementBlockMap_surjective hπσ C
      exact ⟨B, (congrArg j hB).trans hC⟩
  rw [he, Finset.card_image_of_injective _ j.injective, card_univ, Fintype.card_coe]

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Rhone.Coalescent.MohleSagitov

variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem labelledSamplingWeight_sameKernel {β : Type*} (h g : β → Fin N)
    (hg : ∀ i j, h i = h j ↔ g i = g j) :
    M.labelledSamplingWeight (parentMultiplicity h) =
      M.labelledSamplingWeight (parentMultiplicity g) := by
  classical
  let q : β → Set.range g := fun i => ⟨g i, Set.mem_range_self i⟩
  have hq : Function.Surjective q := by
    rintro ⟨p, i, rfl⟩
    exact ⟨i, rfl⟩
  have hk : ∀ i j, h i = h j ↔ q i = q j := by
    intro i j
    constructor
    · intro hh
      exact Subtype.ext ((hg i j).mp hh)
    · intro hh
      exact (hg i j).mpr (congrArg Subtype.val hh)
  let e : Set.range g ↪ Fin N := parentMapKernelEquiv q hq ⟨h, hk⟩
  let τ : Equiv.Perm (Fin N) := Equiv.extendSubtype (Equiv.ofInjective e e.injective)
  have he (i : β) : τ (g i) = h i := by
    have ht := Equiv.extendSubtype_apply_of_mem
      (Equiv.ofInjective e e.injective) (g i) (Set.mem_range_self i)
    exact ht.trans (congrFun (parentMapKernelEquiv_comp q hq ⟨h, hk⟩) i)
  have hh : h = fun i => τ (g i) := by funext i; exact (he i).symm
  rw [hh]
  have hp : parentMultiplicity (fun i => τ (g i)) =
      fun p => parentMultiplicity g (τ.symm p) := by
    funext p
    exact parentMultiplicity_perm g τ p
  rw [hp, M.labelledSamplingWeight_perm]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_shapeSamplingWeight {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) (g : {B // B ∈ π.parts} → Fin N) :
    M.ancestralMatrix α π (Coalescent.kerPartition (fun a => g (Coalescent.blockOf π a))) =
      M.shapeSamplingWeight (univ.image g) (parentMultiplicity g) := by
  classical
  rw [M.ancestralMatrix_eq_labelledSamplingWeight]
  simp_rw [kerPartition_blockOf_eq_iff]
  have hh : ∀ h ∈ univ.filter (fun h : {B // B ∈ π.parts} → Fin N =>
      ∀ i j, h i = h j ↔ g i = g j),
      M.labelledSamplingWeight (parentMultiplicity h) =
        M.labelledSamplingWeight (parentMultiplicity g) := by
    intro h hmem
    exact M.labelledSamplingWeight_sameKernel h g (mem_filter.mp hmem).2
  rw [Finset.sum_congr rfl hh, sum_const, nsmul_eq_mul, card_parentMaps_sameKernel_fin]
  rfl

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_shapeSamplingWeight_of_refines
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (j : {C // C ∈ σ.parts} ↪ Fin N) :
    M.ancestralMatrix α π σ =
      M.shapeSamplingWeight (univ.image (fun B => j (refinementBlockMap hπσ B)))
        (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))) := by
  simpa only [kerPartition_refinementBlockMap hπσ j] using
    M.ancestralMatrix_eq_shapeSamplingWeight π (fun B => j (refinementBlockMap hπσ B))

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_zero_of_not_refines
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : ¬π ≤ σ) :
    M.ancestralMatrix α π σ = 0 := by
  classical
  rw [M.ancestralMatrix_eq_labelledSamplingWeight]
  apply sum_eq_zero
  intro h hh
  have he := (mem_filter.mp hh).2
  exact False.elim (hπσ (he ▸ le_kerPartition_blockOf π h))

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def ancestralParentEmbedding {α : Type*} [Fintype α] [DecidableEq α]
    (hN : Fintype.card α ≤ N) (σ : Finpartition (univ : Finset α)) :
    {C // C ∈ σ.parts} ↪ Fin N :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using card_parts_le_of_card_le hN σ))

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralChain_eq_shapeSamplingWeight_of_refines
    {α : Type*} [Fintype α] [DecidableEq α] (hN : Fintype.card α ≤ N)
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) :
    (M.ancestralChain α hN).P π σ =
      M.shapeSamplingWeight
        (univ.image (fun B => ancestralParentEmbedding hN σ (refinementBlockMap hπσ B)))
        (parentMultiplicity (fun B =>
          ancestralParentEmbedding hN σ (refinementBlockMap hπσ B))) := by
  exact M.ancestralMatrix_eq_shapeSamplingWeight_of_refines hπσ
    (ancestralParentEmbedding hN σ)

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_factorialMoment_of_refines
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (j : {C // C ∈ σ.parts} ↪ Fin N) :
    M.ancestralMatrix α π σ =
      (N.descFactorial σ.parts.card : ℝ) *
        M.labelledSamplingWeight (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))) := by
  rw [M.ancestralMatrix_eq_shapeSamplingWeight_of_refines hπσ j]
  unfold shapeSamplingWeight
  rw [card_image_refinementBlockMap]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_normalizedFactorialMoment_of_refines
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (j : {C // C ∈ σ.parts} ↪ Fin N) :
    M.ancestralMatrix α π σ =
      (N.descFactorial σ.parts.card : ℝ) *
        M.labelledFactorialMoment
          (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))) /
            (N.descFactorial π.parts.card : ℝ) := by
  rw [M.ancestralMatrix_eq_factorialMoment_of_refines hπσ j]
  unfold labelledSamplingWeight
  rw [sum_parentMultiplicity, Nat.card_eq_fintype_card, Fintype.card_coe, mul_div_assoc]

end Rhone.MarkovChain.CanningsModel
