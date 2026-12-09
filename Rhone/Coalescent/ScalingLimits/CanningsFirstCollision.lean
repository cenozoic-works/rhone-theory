/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.FirstCollisionPrefix
public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency
public import Rhone.Coalescent.MohleSagitov.CanonicalProfile

/-! # First-collision prefixes of the finite Cannings ancestral matrix -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Rhone.Combinatorics

noncomputable section

/-- Source: mohle_sagitov2001, p. 1556. -/
def lastPairParentMap {n : ℕ} (i : Fin n) : Fin (n + 1) → Fin n := Fin.snoc id i

/-- Source: mohle_sagitov2001, p. 1556. -/
def lastPairPartition {n : ℕ} (i : Fin n) : Finpartition (univ : Finset (Fin (n + 1))) :=
  kerPartition (lastPairParentMap i)

private theorem kerPartition_part {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Finpartition (univ : Finset α)) : kerPartition σ.part = σ := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [mem_part_kerPartition, mem_part_iff_part_eq, eq_comm]

private theorem kerPartition_part_eq_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (f : α → β) (a b : α) :
    (kerPartition f).part a = (kerPartition f).part b ↔ f a = f b := by
  rw [← mem_part_iff_part_eq, mem_part_kerPartition, eq_comm]

private theorem kerPartition_bot_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (f : α → β) : kerPartition f = ⊥ ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    have hh := (kerPartition_part_eq_iff f a b).mpr hab
    simpa only [h, part_bot, singleton_inj] using hh
  · intro h
    apply finpartition_eq_of_mem_part_iff
    intro a b
    rw [mem_part_kerPartition, part_bot, mem_singleton, h.eq_iff, eq_comm]

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem lastPairPartition_ne_bot {n : ℕ} (i : Fin n) : lastPairPartition i ≠ ⊥ := by
  intro h
  have hI := (kerPartition_bot_iff (lastPairParentMap i)).mp h
  exact Fin.castSucc_ne_last i (hI (by simp [lastPairParentMap]))

private theorem part_eq_lastPairPartition_iff {n : ℕ} (i : Fin n)
    (σ : Finpartition (univ : Finset (Fin (n + 1)))) :
    Function.Injective (σ.part ∘ Fin.castSucc) ∧
      σ.part i.castSucc = σ.part (Fin.last n) ↔ σ = lastPairPartition i := by
  constructor
  · rintro ⟨hI, hS⟩
    have hrel (a b : Fin (n + 1)) :
        σ.part a = σ.part b ↔ lastPairParentMap i a = lastPairParentMap i b := by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => simp
        | cast b =>
          rw [← hS]
          simp only [lastPairParentMap, Fin.snoc_last, Fin.snoc_castSucc, id_eq]
          exact hI.eq_iff
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          rw [← hS]
          simp only [lastPairParentMap, Fin.snoc_last, Fin.snoc_castSucc, id_eq]
          exact hI.eq_iff
        | cast b =>
          simp only [lastPairParentMap, Fin.snoc_castSucc, id_eq]
          exact hI.eq_iff
    apply finpartition_eq_of_mem_part_iff
    intro a b
    rw [lastPairPartition, mem_part_kerPartition, mem_part_iff_part_eq, hrel, eq_comm]
  · rintro rfl
    constructor
    · intro a b hab
      have h := (kerPartition_part_eq_iff (lastPairParentMap i) _ _).mp hab
      simpa only [lastPairParentMap, Fin.snoc_castSucc, id_eq] using h
    · apply (kerPartition_part_eq_iff (lastPairParentMap i) _ _).mpr
      simp only [lastPairParentMap, Fin.snoc_castSucc, id_eq, Fin.snoc_last]

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem restrictAlong_prefix_indicator {n : ℕ}
    (σ : Finpartition (univ : Finset (Fin (n + 1)))) :
    (if restrictAlong Fin.castSucc σ = ⊥ then (1 : ℝ) else 0) =
      (if σ = ⊥ then 1 else 0) + ∑ i : Fin n, if σ = lastPairPartition i then 1 else 0 := by
  classical
  have hI : Function.Injective σ.part ↔ σ = ⊥ := by
    rw [← kerPartition_bot_iff, kerPartition_part]
  have hP : Function.Injective (σ.part ∘ Fin.castSucc) ↔ restrictAlong Fin.castSucc σ = ⊥ := by
    rw [← kerPartition_bot_iff, ← Rhone.MarkovChain.CanningsModel.restrictAlong_kerPartition,
      kerPartition_part]
  have hpair (i : Fin n) : restrictAlong Fin.castSucc σ = ⊥ ∧
      σ.part i.castSucc = σ.part (Fin.last n) ↔ σ = lastPairPartition i := by
    rw [← hP, part_eq_lastPairPartition_iff]
  simpa only [hI, hP, hpair] using injective_prefix_indicator_eq σ.part

private theorem restrictAlong_swap_lastPairPartition {n : ℕ} (i j : Fin n) :
    restrictAlong (Equiv.swap i.castSucc j.castSucc) (lastPairPartition i) =
      lastPairPartition j := by
  have hcomp : lastPairParentMap i ∘ Equiv.swap i.castSucc j.castSucc =
      Equiv.swap i j ∘ lastPairParentMap j := by
    funext k
    induction k using Fin.lastCases with
    | last =>
      have hi : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      have hj : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj, lastPairParentMap]
    | cast k =>
      have hτ : Equiv.swap i.castSucc j.castSucc k.castSucc =
          ((Equiv.swap i j) k).castSucc := by
        simp only [Equiv.swap_apply_def, Fin.castSucc_inj]
        split_ifs <;> rfl
      simp [Function.comp_apply, hτ, lastPairParentMap]
  rw [lastPairPartition, Rhone.MarkovChain.CanningsModel.restrictAlong_kerPartition, hcomp]
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [lastPairPartition, mem_part_kerPartition, mem_part_kerPartition]
  exact (Equiv.swap i j).injective.eq_iff

end

end Rhone.Coalescent

namespace Rhone.MarkovChain.CanningsModel

open Finset Rhone.Coalescent Rhone.Combinatorics Rhone.Coalescent.MohleSagitov

noncomputable section

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem ancestralMatrix_prefix_recurrence {N n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hn : n + 1 ≤ N) :
    M.ancestralMatrix (Fin n) ⊥ ⊥ =
      M.ancestralMatrix (Fin (n + 1)) ⊥ ⊥ +
        ∑ i : Fin n, M.ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition i) := by
  classical
  let P := M.ancestralMatrix (Fin (n + 1)) ⊥
  have hl := M.ancestralMatrix_lumps_restrictAlong hn Fin.castSuccEmb ⊥ ⊥
  rw [restrictAlong_bot Fin.castSuccEmb.injective] at hl
  calc
    _ = ∑ σ, P σ * (if restrictAlong Fin.castSucc σ = ⊥ then (1 : ℝ) else 0) := by
      rw [← hl, sum_filter]
      simp only [Fin.coe_castSuccEmb, mul_ite, mul_one, mul_zero, P]
      rfl
    _ = (∑ σ, P σ * (if σ = ⊥ then (1 : ℝ) else 0)) +
        ∑ i : Fin n, ∑ σ, P σ * (if σ = lastPairPartition i then (1 : ℝ) else 0) := by
      simp_rw [restrictAlong_prefix_indicator, mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm]
    _ = _ := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rfl

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem ancestralMatrix_lastPair_eq {N n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hn : n + 1 ≤ N) (i j : Fin n) :
    M.ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition i) =
      M.ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition j) := by
  classical
  let τ := Equiv.swap i.castSucc j.castSucc
  have hl := M.ancestralMatrix_lumps_restrictAlong hn τ.toEmbedding ⊥ (lastPairPartition j)
  rw [restrictAlong_bot τ.toEmbedding.injective] at hl
  have hτ := restrictAlong_swap_lastPairPartition i j
  have hS : (univ.filter (fun y : Finpartition (univ : Finset (Fin (n + 1))) =>
      restrictAlong τ y = lastPairPartition j)) = {lastPairPartition i} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [← hτ]
    exact (restrictAlong_equiv_injective τ).eq_iff
  change (∑ y with restrictAlong τ y = lastPairPartition j,
    M.ancestralMatrix (Fin (n + 1)) ⊥ y) = _ at hl
  rwa [hS, sum_singleton] at hl

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem ancestralMatrix_prefix_recurrence_pair {N n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hn : n + 1 ≤ N) (i : Fin n) :
    M.ancestralMatrix (Fin n) ⊥ ⊥ =
      M.ancestralMatrix (Fin (n + 1)) ⊥ ⊥ +
        (n : ℝ) * M.ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition i) := by
  rw [M.ancestralMatrix_prefix_recurrence hn]
  congr 1
  calc
    _ = ∑ _j : Fin n, M.ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition i) :=
      sum_congr rfl fun j _ => M.ancestralMatrix_lastPair_eq hn j i
    _ = _ := by simp [nsmul_eq_mul]

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem ancestralMatrix_empty_diag {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) : M.ancestralMatrix (Fin 0) ⊥ ⊥ = 1 := by
  classical
  have h := M.ancestralMatrix_row_sum (α := Fin 0) (by simp) ⊥
  have hS : (univ : Finset (Finpartition (univ : Finset (Fin 0)))) = {⊥} := by
    ext σ
    simp only [mem_univ, mem_singleton, true_iff]
    apply finpartition_eq_of_mem_part_iff
    intro a
    exact Fin.elim0 a
  rwa [hS, sum_singleton] at h

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem ancestralMatrix_prefix_escape {N n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hn : n ≤ N) :
    1 - M.ancestralMatrix (Fin n) ⊥ ⊥ =
      ∑ j ∈ range n, ∑ i : Fin j, M.ancestralMatrix (Fin (j + 1)) ⊥ (lastPairPartition i) := by
  induction n with
  | zero => simp [M.ancestralMatrix_empty_diag]
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega)]
    linarith only [M.ancestralMatrix_prefix_recurrence hn]

private theorem parentPartition_self_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) {α : Type*} [Fintype α] [DecidableEq α]
    (ω : Ω) (π : Finpartition (univ : Finset α)) (u : {B // B ∈ π.parts} ↪ M.Child ω) :
    M.parentPartition ω π u = π ↔ Function.Injective (fun B => (u B).1) := by
  constructor
  · intro h a b hab
    obtain ⟨a', _, ha⟩ := exists_blockOf_eq a
    obtain ⟨b', _, hb⟩ := exists_blockOf_eq b
    have hm : b' ∈ (M.parentPartition ω π u).part a' := by
      rw [parentPartition, mem_part_kerPartition, ha, hb]
      exact hab
    rw [h, mem_part_iff_part_eq] at hm
    rw [← ha, ← hb]
    exact Subtype.ext hm.symm
  · exact kerPartition_blockOf_of_injective (fun B => (u B).1)

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem ancestralMatrix_diag_eq_discrete {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) :
    M.ancestralMatrix α π π = M.ancestralMatrix (Fin π.parts.card) ⊥ ⊥ := by
  classical
  let d : Finpartition (univ : Finset (Fin π.parts.card)) := ⊥
  let e : {B // B ∈ d.parts} ≃ {B // B ∈ π.parts} :=
    (discreteBlockEquiv (Fin π.parts.card)).symm.trans π.parts.equivFin.symm
  have hd : d.parts.card = π.parts.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  change M.ancestralMatrix α π π = M.ancestralMatrix (Fin π.parts.card) d d
  unfold ancestralMatrix
  rw [hd]
  apply sum_congr rfl
  intro ω _
  simp_rw [parentPartition_self_iff]
  have heq :
      (univ.filter fun u : {B // B ∈ π.parts} ↪ M.Child ω =>
        Function.Injective (fun B => (u B).1)).card =
      (univ.filter fun u : {B // B ∈ d.parts} ↪ M.Child ω =>
        Function.Injective (fun B => (u B).1)).card := by
    let E := Equiv.embeddingCongr e.symm (Equiv.refl (M.Child ω))
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    apply Fintype.card_congr (E.subtypeEquiv ?_)
    intro u
    change Function.Injective (fun B => (u B).1) ↔
      Function.Injective ((fun B => (u B).1) ∘ e)
    exact (e.injective_comp (fun B => (u B).1)).symm
  rw [heq]

end

end Rhone.MarkovChain.CanningsModel
