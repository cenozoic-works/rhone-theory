/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.Moments
public import Mathlib.Logic.Embedding.Set

/-! # Exact Cannings offspring assignment counts -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset

noncomputable def childEmbeddingFiberEquiv {β ι : Type*} (ν : ι → ℕ) (h : β → ι) :
    {e : β ↪ Σ p, Fin (ν p) // ∀ i, (e i).1 = h i} ≃
      ∀ p, {i : β // h i = p} ↪ Fin (ν p) where
  toFun e p :=
    (Function.Embedding.codRestrict {x : Σ p, Fin (ν p) | x.1 = p}
      ((Function.Embedding.subtype (fun i : β => h i = p)).trans e.val)
      (fun i => (e.property i.val).trans i.property)).trans (Equiv.sigmaSubtype p).toEmbedding
  invFun g := ⟨(Equiv.sigmaFiberEquiv h).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl ι) g), fun i => rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val
      ((Equiv.sigmaSubtype (h i)).symm_apply_apply ⟨e.val i, e.property i⟩)
  right_inv g := by
    funext p
    apply Function.Embedding.ext
    rintro ⟨i, hi⟩
    subst p
    rfl

theorem card_child_embeddings_parentMap {β ι : Type*} [Finite β] [Fintype ι]
    (ν : ι → ℕ) (h : β → ι) :
    Nat.card {e : β ↪ Σ p, Fin (ν p) // ∀ i, (e i).1 = h i} =
      ∏ p, (ν p).descFactorial (Nat.card {i : β // h i = p}) := by
  classical
  let : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (childEmbeddingFiberEquiv ν h),
    Fintype.card_pi]
  apply prod_congr rfl
  intro p _
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def parentMultiplicity {β ι : Type*} (h : β → ι) (p : ι) : ℕ :=
  Nat.card {i : β // h i = p}

theorem sum_parentMultiplicity {β ι : Type*} [Finite β] [Fintype ι] (h : β → ι) :
    ∑ p, parentMultiplicity h p = Nat.card β := by
  classical
  let : Fintype β := Fintype.ofFinite β
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv h)
  simpa only [Fintype.card_sigma, parentMultiplicity, Nat.card_eq_fintype_card] using hh

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Coalescent Coalescent.MohleSagitov

variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_labelledSamplingWeight
    (π σ : Finpartition (univ : Finset α)) :
    M.ancestralMatrix α π σ =
      ∑ h ∈ univ.filter (fun h : {B // B ∈ π.parts} → Fin N =>
        kerPartition (fun a => h (blockOf π a)) = σ),
        M.labelledSamplingWeight (parentMultiplicity h) := by
  let β := {B // B ∈ π.parts}
  let P (h : β → Fin N) := kerPartition (fun a => h (blockOf π a)) = σ
  have hc (ω : Ω) :
      (univ.filter (fun e : β ↪ M.Child ω => M.parentPartition ω π e = σ)).card =
        ∑ h ∈ univ.filter P, ∏ p, (M.ν ω p).descFactorial (parentMultiplicity h p) := by
    let f (e : β ↪ M.Child ω) : β → Fin N := fun B => (e B).1
    have hfiber :
        (univ.filter (fun e : β ↪ M.Child ω => M.parentPartition ω π e = σ)).card =
          ∑ h ∈ univ.filter P,
            ((univ.filter (fun e : β ↪ M.Child ω => M.parentPartition ω π e = σ)).filter
              (fun e => f e = h)).card := by
      apply card_eq_sum_card_fiberwise (f := f)
      intro e he
      simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
      change M.parentPartition ω π e = σ
      exact he
    rw [hfiber]
    apply sum_congr rfl
    intro h hh
    have hP : P h := (mem_filter.mp hh).2
    have heq :
        (univ.filter (fun e : β ↪ M.Child ω => M.parentPartition ω π e = σ)).filter
          (fun e => f e = h) =
            univ.filter (fun e : β ↪ M.Child ω => ∀ B, (e B).1 = h B) := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, he⟩ B
        exact congrFun he B
      · intro he
        have hfe : f e = h := funext he
        refine ⟨?_, hfe⟩
        change P (f e)
        rw [hfe]
        exact hP
    rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_child_embeddings_parentMap]
    rfl
  dsimp only [β] at hc
  unfold ancestralMatrix
  simp_rw [hc]
  simp only [Nat.cast_sum, Nat.cast_prod, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [labelledSamplingWeight, sum_parentMultiplicity, Nat.card_eq_fintype_card,
    Fintype.card_coe, labelledFactorialMoment, Finset.sum_div]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralChain_eq_labelledSamplingWeight (hN : Fintype.card α ≤ N)
    (π σ : Finpartition (univ : Finset α)) :
    (M.ancestralChain α hN).P π σ =
      ∑ h ∈ univ.filter (fun h : {B // B ∈ π.parts} → Fin N =>
        kerPartition (fun a => h (blockOf π a)) = σ),
        M.labelledSamplingWeight (parentMultiplicity h) :=
  M.ancestralMatrix_eq_labelledSamplingWeight π σ

end Rhone.MarkovChain.CanningsModel
