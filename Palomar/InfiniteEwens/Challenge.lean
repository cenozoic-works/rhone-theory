/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # The infinite exchangeable Ewens partition law -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

clear_aux_proof_cache
set_main_module Rhone.Combinatorics.StirlingSetPartitions

namespace Rhone.Combinatorics

open Finset

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

def IsSetPartition (s : Finset α) (ζ : Finset (Finset α)) : Prop :=
  ∅ ∉ ζ ∧ (∀ B ∈ ζ, B ⊆ s) ∧ (∀ B ∈ ζ, ∀ C ∈ ζ, B ≠ C → Disjoint B C) ∧
    ∀ x ∈ s, ∃ B ∈ ζ, x ∈ B

open scoped Classical in
noncomputable def allSetPartitions (s : Finset α) : Finset (Finset (Finset α)) :=
  s.powerset.powerset.filter (IsSetPartition s)

theorem mem_allSetPartitions {s : Finset α} {ζ : Finset (Finset α)} :
    ζ ∈ allSetPartitions s ↔ IsSetPartition s ζ := by
  classical
  unfold allSetPartitions
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun B hB => ?_, h⟩⟩
  rw [mem_powerset]
  exact h.2.1 B hB

def addElem (a : α) (ζ : Finset (Finset α)) : Option (Finset α) → Finset (Finset α)
  | none => insert {a} ζ
  | some B => insert (insert a B) (ζ.erase B)

theorem image_erase_of_forall {t : Finset (Finset α)} {a : α} (h : ∀ B ∈ t, a ∉ B) :
    t.image (fun B => B.erase a) = t := by
  ext C
  simp only [mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [erase_eq_of_notMem (h B hB)]
    exact hB
  · intro hC
    exact ⟨C, hC, erase_eq_of_notMem (h C hC)⟩

def dropElem (a : α) (η : Finset (Finset α)) : Finset (Finset α) :=
  (η.image (fun B => B.erase a)).erase ∅

section Basic

variable {s : Finset α} {ζ : Finset (Finset α)} {a : α}

theorem IsSetPartition.notMem_of_mem (hζ : IsSetPartition s ζ) (ha : a ∉ s) {B : Finset α}
    (hB : B ∈ ζ) : a ∉ B := fun h => ha (hζ.2.1 B hB h)

theorem IsSetPartition.nonempty_of_mem (hζ : IsSetPartition s ζ) {B : Finset α}
    (hB : B ∈ ζ) : B.Nonempty := by
  rcases B.eq_empty_or_nonempty with h | h
  · exact absurd (h ▸ hB) hζ.1
  · exact h

theorem isSetPartition_addElem (hζ : IsSetPartition s ζ) (ha : a ∉ s) {o : Option (Finset α)}
    (ho : o ∈ insertNone ζ) : IsSetPartition (insert a s) (addElem a ζ o) := by
  obtain ⟨h0, hsub, hdis, hcov⟩ := hζ
  have hnot : ∀ B ∈ ζ, a ∉ B := fun B hB h => ha (hsub B hB h)
  cases o with
  | none =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [addElem, mem_insert, not_or]
      exact ⟨fun h => by simpa using congrArg (a ∈ ·) h, h0⟩
    · intro B hB
      simp only [addElem, mem_insert] at hB
      rcases hB with rfl | hB
      · simp
      · exact (hsub B hB).trans (subset_insert _ _)
    · intro B hB C hC hne
      simp only [addElem, mem_insert] at hB hC
      rcases hB with rfl | hB <;> rcases hC with rfl | hC
      · exact absurd rfl hne
      · exact disjoint_singleton_left.2 (hnot C hC)
      · exact disjoint_singleton_right.2 (hnot B hB)
      · exact hdis B hB C hC hne
    · intro x hx
      by_cases hxa : x = a
      · exact ⟨{a}, by simp [addElem], by simp [hxa]⟩
      · have hxs : x ∈ s := by simpa [hxa] using hx
        obtain ⟨B, hB, hxB⟩ := hcov x hxs
        exact ⟨B, by simp [addElem, hB], hxB⟩
  | some B =>
    have hB : B ∈ ζ := by simpa using ho
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [addElem, mem_insert, not_or]
      refine ⟨fun h => by simpa using congrArg (a ∈ ·) h, fun h => h0 (mem_of_mem_erase h)⟩
    · intro C hC
      simp only [addElem, mem_insert] at hC
      rcases hC with rfl | hC
      · exact insert_subset_insert a (hsub B hB)
      · exact (hsub C (mem_of_mem_erase hC)).trans (subset_insert _ _)
    · intro C hC D hD hne
      simp only [addElem, mem_insert] at hC hD
      rcases hC with rfl | hC <;> rcases hD with rfl | hD
      · exact absurd rfl hne
      · exact disjoint_insert_left.2 ⟨hnot D (mem_of_mem_erase hD),
          hdis B hB D (mem_of_mem_erase hD) (Ne.symm (ne_of_mem_erase hD))⟩
      · exact (disjoint_insert_left.2 ⟨hnot C (mem_of_mem_erase hC),
          hdis B hB C (mem_of_mem_erase hC) (Ne.symm (ne_of_mem_erase hC))⟩).symm
      · exact hdis C (mem_of_mem_erase hC) D (mem_of_mem_erase hD) hne
    · intro x hx
      by_cases hxa : x = a
      · exact ⟨insert a B, by simp [addElem], by simp [hxa]⟩
      · have hxs : x ∈ s := by simpa [hxa] using hx
        obtain ⟨C, hC, hxC⟩ := hcov x hxs
        by_cases hCB : C = B
        · exact ⟨insert a B, by simp [addElem], by simp [← hCB, hxC]⟩
        · exact ⟨C, by simp [addElem, hC, hCB], hxC⟩

theorem dropElem_addElem (hζ : IsSetPartition s ζ) (ha : a ∉ s) {o : Option (Finset α)}
    (ho : o ∈ insertNone ζ) : dropElem a (addElem a ζ o) = ζ := by
  have hid : ζ.image (fun B => B.erase a) = ζ :=
    image_erase_of_forall (fun B hB => hζ.notMem_of_mem ha hB)
  cases o with
  | none =>
    unfold dropElem addElem
    rw [image_insert, hid]
    simp only [erase_singleton]
    rw [erase_insert hζ.1]
  | some B =>
    have hB : B ∈ ζ := by simpa using ho
    have hBa : a ∉ B := hζ.notMem_of_mem ha hB
    unfold dropElem addElem
    rw [image_insert, erase_insert_of_ne, erase_insert hBa]
    · have : (ζ.erase B).image (fun B => B.erase a) = ζ.erase B :=
        image_erase_of_forall (fun C hC => hζ.notMem_of_mem ha (mem_of_mem_erase hC))
      rw [this, erase_eq_of_notMem (fun h => hζ.1 (mem_of_mem_erase h)), insert_erase hB]
    · intro h
      have := (hζ.nonempty_of_mem hB)
      rw [erase_insert hBa] at h
      exact this.ne_empty h

theorem addElem_inj {ζ' : Finset (Finset α)} (hζ : IsSetPartition s ζ)
    (hζ' : IsSetPartition s ζ') (ha : a ∉ s) {o o' : Option (Finset α)}
    (ho : o ∈ insertNone ζ) (ho' : o' ∈ insertNone ζ')
    (h : addElem a ζ o = addElem a ζ' o') : ζ = ζ' ∧ o = o' := by
  have hz : ζ = ζ' := by
    rw [← dropElem_addElem hζ ha ho, ← dropElem_addElem hζ' ha ho', h]
  subst hz
  refine ⟨rfl, ?_⟩
  have hne : ∀ {B : Finset α}, B ∈ ζ → ¬ (insert a B = {a}) := by
    intro B hB hh
    have hBa : B ⊆ {a} := fun x hx => hh ▸ mem_insert_of_mem hx
    obtain ⟨x, hx⟩ := hζ.nonempty_of_mem hB
    have : x = a := mem_singleton.1 (hBa hx)
    exact ha (this ▸ hζ.2.1 B hB hx)
  have hsing : {a} ∉ ζ := fun hh => ha (hζ.2.1 _ hh (mem_singleton_self a))
  have hins : ∀ {B : Finset α}, B ∈ ζ → insert a B ∉ ζ := fun {B} hB hh =>
    ha (hζ.2.1 _ hh (mem_insert_self a B))
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some B' =>
      have hB' : B' ∈ ζ := by simpa using ho'
      have : {a} ∈ addElem a ζ (some B') := h ▸ (by simp [addElem])
      simp only [addElem, mem_insert] at this
      rcases this with h1 | h1
      · exact absurd h1.symm (hne hB')
      · exact absurd (mem_of_mem_erase h1) hsing
  | some B =>
    have hB : B ∈ ζ := by simpa using ho
    cases o' with
    | none =>
      have : {a} ∈ addElem a ζ (some B) := h ▸ (by simp [addElem])
      simp only [addElem, mem_insert] at this
      rcases this with h1 | h1
      · exact absurd h1.symm (hne hB)
      · exact absurd (mem_of_mem_erase h1) hsing
    | some B' =>
      have hB' : B' ∈ ζ := by simpa using ho'
      have : insert a B ∈ addElem a ζ (some B') := h ▸ (by simp [addElem])
      simp only [addElem, mem_insert] at this
      rcases this with h1 | h1
      · have hBa := hζ.notMem_of_mem ha hB
        have hBa' := hζ.notMem_of_mem ha hB'
        have := congrArg (fun C => C.erase a) h1
        simp only [erase_insert hBa, erase_insert hBa'] at this
        rw [this]
      · exact absurd (mem_of_mem_erase h1) (hins hB)

theorem exists_addElem {η : Finset (Finset α)} (hη : IsSetPartition (insert a s) η)
    (ha : a ∉ s) :
    ∃ ζ, IsSetPartition s ζ ∧ ∃ o ∈ insertNone ζ, addElem a ζ o = η := by
  obtain ⟨h0, hsub, hdis, hcov⟩ := hη
  obtain ⟨C, hC, haC⟩ := hcov a (mem_insert_self a s)
  have huniq : ∀ D ∈ η, a ∈ D → D = C := by
    intro D hD haD
    by_contra hne
    exact (disjoint_left.1 (hdis D hD C hC hne)) haD haC
  have hCne : C.Nonempty := ⟨a, haC⟩
  by_cases hCa : C = {a}
  · subst hCa
    refine ⟨η.erase {a}, ⟨?_, ?_, ?_, ?_⟩, none, by simp, ?_⟩
    · exact fun h => h0 (mem_of_mem_erase h)
    · intro D hD
      have hDa : a ∉ D := fun h => (ne_of_mem_erase hD) (huniq D (mem_of_mem_erase hD) h)
      intro x hx
      have := hsub D (mem_of_mem_erase hD) hx
      rcases mem_insert.1 this with rfl | h
      · exact absurd hx hDa
      · exact h
    · intro D hD E hE hne
      exact hdis D (mem_of_mem_erase hD) E (mem_of_mem_erase hE) hne
    · intro x hx
      obtain ⟨D, hD, hxD⟩ := hcov x (mem_insert_of_mem hx)
      refine ⟨D, mem_erase.2 ⟨?_, hD⟩, hxD⟩
      rintro rfl
      exact ha ((mem_singleton.1 hxD) ▸ hx)
    · simp [addElem, insert_erase hC]
  · set B := C.erase a with hB
    have hBne : B.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty, hB, erase_eq_empty_iff] at hh
      rcases hh with h | h
      · exact hCne.ne_empty h
      · exact hCa h
    have haB : a ∉ B := notMem_erase a C
    have hCB : insert a B = C := insert_erase haC
    have hBC : B ⊆ C := erase_subset a C
    have hBs : B ⊆ s := by
      intro x hx
      have := hsub C hC (hBC hx)
      rcases mem_insert.1 this with rfl | h
      · exact absurd hx haB
      · exact h
    have hBnot : B ∉ η.erase C := by
      intro h
      have hBη := mem_of_mem_erase h
      obtain ⟨x, hx⟩ := hBne
      by_cases hBeq : B = C
      · exact haB (hBeq ▸ haC)
      · exact (disjoint_left.1 (hdis B hBη C hC hBeq)) hx (hBC hx)
    refine ⟨insert B (η.erase C), ⟨?_, ?_, ?_, ?_⟩, some B, by simp, ?_⟩
    · simp only [mem_insert, not_or]
      exact ⟨hBne.ne_empty.symm, fun h => h0 (mem_of_mem_erase h)⟩
    · intro D hD
      rcases mem_insert.1 hD with rfl | hD
      · exact hBs
      · have hDa : a ∉ D := fun h => (ne_of_mem_erase hD) (huniq D (mem_of_mem_erase hD) h)
        intro x hx
        have := hsub D (mem_of_mem_erase hD) hx
        rcases mem_insert.1 this with rfl | h
        · exact absurd hx hDa
        · exact h
    · intro D hD E hE hne
      have hD' : ∀ D', D' ∈ η.erase C → Disjoint B D' := fun D' hD' =>
        (hdis C hC D' (mem_of_mem_erase hD') (Ne.symm (ne_of_mem_erase hD'))).mono_left hBC
      rcases mem_insert.1 hD with rfl | hD <;> rcases mem_insert.1 hE with rfl | hE
      · exact absurd rfl hne
      · exact hD' E hE
      · exact (hD' D hD).symm
      · exact hdis D (mem_of_mem_erase hD) E (mem_of_mem_erase hE) hne
    · intro x hx
      obtain ⟨D, hD, hxD⟩ := hcov x (mem_insert_of_mem hx)
      by_cases hDC : D = C
      · subst hDC
        refine ⟨B, mem_insert_self _ _, mem_erase.2 ⟨?_, hxD⟩⟩
        rintro rfl
        exact ha hx
      · exact ⟨D, mem_insert_of_mem (mem_erase.2 ⟨hDC, hD⟩), hxD⟩
    · simp only [addElem, hCB]
      rw [erase_insert hBnot]
      exact insert_erase hC

end Basic

theorem isSetPartition_parts {s : Finset α} (P : Finpartition s) : IsSetPartition s P.parts := by
  refine ⟨fun h => P.bot_notMem (by simp at h), fun B hB => P.le hB, ?_, ?_⟩
  · intro B hB C hC hne
    exact P.disjoint hB hC hne
  · intro x hx
    rw [← P.sup_parts, mem_sup] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    exact ⟨B, hB, hxB⟩

def finpartitionOfSetPartition {s : Finset α} {ζ : Finset (Finset α)} (h : IsSetPartition s ζ) :
    Finpartition s where
  parts := ζ
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B hB C hC hne
    exact h.2.2.1 B hB C hC hne
  sup_parts := by
    apply le_antisymm
    · exact Finset.sup_le (fun B hB => h.2.1 B hB)
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := h.2.2.2 x hx
      exact mem_sup.2 ⟨B, hB, hxB⟩
  bot_notMem := by simpa using h.1

end Rhone.Combinatorics

clear_aux_proof_cache
set_main_module Rhone.Probability.ChineseRestaurant

namespace Rhone.Probability
set_option linter.style.openClassical false

open Finset
open scoped ENNReal Classical

def initSeg (N m : ℕ) : Finset (Fin N) := univ.filter (fun i => i.val < m)

theorem mem_initSeg {N m : ℕ} {i : Fin N} : i ∈ initSeg N m ↔ i.val < m := by
  simp [initSeg]

theorem initSeg_self (N : ℕ) : initSeg N N = univ := by
  ext i
  simp [mem_initSeg]

theorem initSeg_zero (N : ℕ) : initSeg N 0 = ∅ := by
  ext i
  simp [mem_initSeg]

theorem insert_initSeg {N m : ℕ} (h : m < N) :
    insert (⟨m, h⟩ : Fin N) (initSeg N m) = initSeg N (m + 1) := by
  ext i
  simp only [mem_insert, mem_initSeg, Fin.ext_iff]
  omega

theorem notMem_initSeg {N m : ℕ} (h : m < N) : (⟨m, h⟩ : Fin N) ∉ initSeg N m := by
  simp [mem_initSeg]

theorem card_initSeg {N m : ℕ} (h : m ≤ N) : (initSeg N m).card = m := by
  have : (initSeg N m).map Fin.valEmbedding = range m := by
    ext x
    simp only [mem_map, mem_initSeg, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, lt_of_lt_of_le hx h⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, this, card_range]

theorem sum_card_of_isSetPartition {α : Type*} [DecidableEq α] {s : Finset α}
    {ζ : Finset (Finset α)} (hζ : Combinatorics.IsSetPartition s ζ) : ∑ B ∈ ζ, B.card = s.card := by
  have hbi : ζ.biUnion id = s := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.1 hx
      exact hζ.2.1 B hB hxB
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := hζ.2.2.2 x hx
      exact mem_biUnion.2 ⟨B, hB, hxB⟩
  rw [← hbi, card_biUnion]
  · rfl
  · intro B hB C hC hne
    exact hζ.2.2.1 B hB C hC hne

noncomputable def ewensSetWeight {α : Type*} (θ : ℝ) (m : ℕ) (ζ : Finset (Finset α)) : ℝ :=
  θ ^ ζ.card * (∏ B ∈ ζ, (((B.card - 1).factorial : ℕ) : ℝ)) / (ascPochhammer ℝ m).eval θ

theorem rising_pos {θ : ℝ} (hθ : 0 < θ) (m : ℕ) : 0 < (ascPochhammer ℝ m).eval θ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity

theorem ewensSetWeight_nonneg {α : Type*} {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (ζ : Finset (Finset α)) : 0 ≤ ewensSetWeight θ m ζ := by
  have := rising_pos hθ m
  unfold ewensSetWeight
  positivity

section Weights

variable {α : Type*} [DecidableEq α] {s : Finset α} {ζ : Finset (Finset α)} {a : α}

theorem ewensSetWeight_addElem_none {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (hζ : Combinatorics.IsSetPartition s ζ)
    (ha : a ∉ s) :
    ewensSetWeight θ (m + 1) (Combinatorics.addElem a ζ none) = ewensSetWeight θ m ζ *
        (θ / (θ + m)) := by
  have hsing : {a} ∉ ζ := fun h => ha (hζ.2.1 _ h (mem_singleton_self a))
  have hr := rising_pos hθ m
  have hm : (θ + m) ≠ 0 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity
  unfold ewensSetWeight Combinatorics.addElem
  rw [card_insert_of_notMem hsing, prod_insert hsing, ascPochhammer_succ_eval]
  simp only [card_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_succ]
  field_simp

theorem ewensSetWeight_addElem_some {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (hζ : Combinatorics.IsSetPartition s ζ)
    (ha : a ∉ s) {B : Finset α} (hB : B ∈ ζ) :
    ewensSetWeight θ (m + 1) (Combinatorics.addElem a ζ (some B)) =
      ewensSetWeight θ m ζ * ((B.card : ℝ) / (θ + m)) := by
  have hr := rising_pos hθ m
  have hm : (θ + m) ≠ 0 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity
  have hBa : a ∉ B := hζ.notMem_of_mem ha hB
  have hnot : insert a B ∉ ζ.erase B := fun h =>
    ha (hζ.2.1 _ (mem_of_mem_erase h) (mem_insert_self a B))
  obtain ⟨c, hc⟩ : ∃ c, B.card = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero (card_pos.2 (hζ.nonempty_of_mem hB)).ne'
  have hprod := mul_prod_erase ζ (fun C => (((C.card - 1).factorial : ℕ) : ℝ)) hB
  unfold ewensSetWeight Combinatorics.addElem
  rw [card_insert_of_notMem hnot, card_erase_of_mem hB, prod_insert hnot,
    card_insert_of_notMem hBa, ascPochhammer_succ_eval]
  obtain ⟨j, hj⟩ : ∃ j, ζ.card = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (card_pos.2 ⟨B, hB⟩).ne'
  rw [← hprod, hc]
  simp only [hj, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp

end Weights

noncomputable def crpWeight {α : Type*} (θ : ℝ) (m : ℕ) (ζ : Finset (Finset α)) :
    Option (Finset α) → ℝ≥0∞
  | none => ENNReal.ofReal (θ / (θ + m))
  | some B => if B ∈ ζ then ENNReal.ofReal ((B.card : ℝ) / (θ + m)) else 0

theorem sum_crpWeight {α : Type*} [DecidableEq α] {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (ζ : Finset (Finset α)) (hζ : ∑ B ∈ ζ, B.card = m) :
    ∑ o ∈ insertNone ζ, crpWeight θ m ζ o = 1 := by
  have hm : 0 < θ + m := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity
  have hs : ∀ B ∈ ζ, crpWeight θ m ζ (some B) = ENNReal.ofReal ((B.card : ℝ) / (θ + m)) :=
    fun B hB => by simp [crpWeight, hB]
  rw [sum_insertNone, sum_congr rfl hs]
  change ENNReal.ofReal (θ / (θ + m)) + _ = 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ => by positivity),
    ← ENNReal.ofReal_add (by positivity) (sum_nonneg (fun B _ => by positivity)),
    ← sum_div]
  have : ((∑ B ∈ ζ, (B.card : ℝ))) = m := by exact_mod_cast hζ
  rw [this, ← add_div, div_self hm.ne', ENNReal.ofReal_one]

noncomputable def crpStep (θ : ℝ) (N m : ℕ) (ζ : Finset (Finset (Fin N))) :
    PMF (Finset (Finset (Fin N))) :=
  if h : 0 < θ ∧ m < N ∧ ∑ B ∈ ζ, B.card = m then
    (PMF.ofFinset (crpWeight θ m ζ) (insertNone ζ) (sum_crpWeight h.1 ζ h.2.2)
      (by
        intro o ho
        cases o with
        | none => simp at ho
        | some B =>
          have : B ∉ ζ := fun hB => ho (by simpa using hB)
          simp [crpWeight, this])).map (Combinatorics.addElem ⟨m, h.2.1⟩ ζ)
  else PMF.pure ζ

noncomputable def crp (θ : ℝ) (N : ℕ) : ℕ → PMF (Finset (Finset (Fin N)))
  | 0 => PMF.pure ∅
  | m + 1 => (crp θ N m).bind (crpStep θ N m)

theorem crpStep_apply {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} (hm : m < N)
    {ζ : Finset (Finset (Fin N))} (hζ : Combinatorics.IsSetPartition (initSeg N m) ζ)
    (η : Finset (Finset (Fin N))) :
    crpStep θ N m ζ η = ∑ o ∈ insertNone ζ,
      if η = Combinatorics.addElem ⟨m, hm⟩ ζ o then crpWeight θ m ζ o else 0 := by
  have hsum : ∑ B ∈ ζ, B.card = m := by
    rw [sum_card_of_isSetPartition hζ, card_initSeg hm.le]
  unfold crpStep
  rw [dite_eq_left ⟨hθ, hm, hsum⟩, PMF.map_apply]
  rw [tsum_eq_sum (s := insertNone ζ)]
  · exact sum_congr rfl (fun o _ => by
    rw [PMF.ofFinset_apply]
    congr)
  · intro o ho
    rw [PMF.ofFinset_apply]
    cases o with
    | none => simp at ho
    | some B =>
      have : B ∉ ζ := fun hB => ho (by simpa using hB)
      simp [crpWeight, this]

theorem crp_apply {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∀ {m : ℕ}, m ≤ N → ∀ ζ : Finset (Finset (Fin N)),
      crp θ N m ζ =
        if Combinatorics.IsSetPartition (initSeg N m) ζ then ENNReal.ofReal (ewensSetWeight θ m ζ)
            else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ ζ
    rw [crp, PMF.pure_apply, initSeg_zero]
    by_cases h : ζ = ∅
    · subst h
      have : Combinatorics.IsSetPartition (∅ : Finset (Fin N)) (∅ : Finset (Finset (Fin N))) :=
        ⟨by simp, by simp, by simp, by simp⟩
      simp [this, ewensSetWeight]
    · have : ¬ Combinatorics.IsSetPartition (∅ : Finset (Fin N)) ζ := by
        rintro ⟨h0, hsub, -, -⟩
        apply h
        apply eq_empty_of_forall_notMem
        intro B hB
        have := hsub B hB
        rw [subset_empty] at this
        exact h0 (this ▸ hB)
      simp [h, this]
  | succ m ih =>
    intro hm ζ'
    have hlt : m < N := hm
    set a : Fin N := ⟨m, hlt⟩ with ha_def
    have ha : a ∉ initSeg N m := notMem_initSeg hlt
    have hins : initSeg N (m + 1) = insert a (initSeg N m) := (insert_initSeg hlt).symm
    rw [crp, PMF.bind_apply]
    rw [tsum_eq_sum (s := Combinatorics.allSetPartitions (initSeg N m))]
    swap
    · intro ζ hζ
      rw [ih hlt.le, ite_eq_right (fun h => hζ (Combinatorics.mem_allSetPartitions.2 h))]
      simp
    have hstep : ∀ ζ ∈ Combinatorics.allSetPartitions (initSeg N m),
        crp θ N m ζ * crpStep θ N m ζ ζ' =
          ∑ o ∈ insertNone ζ, if ζ' = Combinatorics.addElem a ζ o then
            ENNReal.ofReal (ewensSetWeight θ m ζ) * crpWeight θ m ζ o else 0 := by
      intro ζ hζ
      have hζ' := Combinatorics.mem_allSetPartitions.1 hζ
      rw [ih hlt.le, ite_eq_left hζ', crpStep_apply hθ hlt hζ', mul_sum]
      exact sum_congr rfl (fun o _ => by split_ifs <;> simp)
    rw [sum_congr rfl hstep, hins]
    by_cases hη : Combinatorics.IsSetPartition (insert a (initSeg N m)) ζ'
    · rw [ite_eq_left hη]
      obtain ⟨ζ0, hζ0, o0, ho0, rfl⟩ := Combinatorics.exists_addElem hη ha
      have hζ0m : ζ0 ∈ Combinatorics.allSetPartitions (initSeg N m) :=
          Combinatorics.mem_allSetPartitions.2 hζ0
      rw [sum_sigma' (Combinatorics.allSetPartitions (initSeg N m)) (fun ζ => insertNone ζ)
        (fun ζ o => if Combinatorics.addElem a ζ0 o0 = Combinatorics.addElem a ζ o then
          ENNReal.ofReal (ewensSetWeight θ m ζ) * crpWeight θ m ζ o else 0)]
      rw [sum_eq_single (⟨ζ0, o0⟩ : Σ _ : Finset (Finset (Fin N)), Option (Finset (Fin N)))]
      · rw [ite_eq_left rfl]
        cases o0 with
        | none =>
          rw [ewensSetWeight_addElem_none hθ m hζ0 ha, crpWeight,
            ← ENNReal.ofReal_mul (ewensSetWeight_nonneg hθ m ζ0)]
        | some B =>
          have hB : B ∈ ζ0 := by simpa using ho0
          rw [ewensSetWeight_addElem_some hθ m hζ0 ha hB, crpWeight, ite_eq_left hB,
            ← ENNReal.ofReal_mul (ewensSetWeight_nonneg hθ m ζ0)]
      · rintro ⟨ζ, o⟩ hp hne
        simp only [mem_sigma, Combinatorics.mem_allSetPartitions] at hp
        rw [ite_eq_right]
        intro h
        obtain ⟨rfl, rfl⟩ := Combinatorics.addElem_inj hζ0 hp.1 ha ho0 hp.2 h
        exact hne rfl
      · intro h
        exact absurd (mem_sigma.2 ⟨hζ0m, ho0⟩) h
    · rw [ite_eq_right hη]
      refine sum_eq_zero (fun ζ hζ => sum_eq_zero (fun o ho => ?_))
      rw [ite_eq_right]
      intro h
      exact hη (h ▸ Combinatorics.isSetPartition_addElem (Combinatorics.mem_allSetPartitions.1 hζ)
          ha ho)

noncomputable def crpPartition {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    PMF (Finpartition (Finset.univ : Finset (Fin N))) :=
  PMF.ofFintype (fun P => crp θ N N P.parts) (by
    have hsupp : ∀ ζ ∉ Combinatorics.allSetPartitions (Finset.univ : Finset (Fin N)), crp θ N N ζ =
        0 := by
      intro ζ hζ
      rw [crp_apply hθ N le_rfl, initSeg_self,
        ite_eq_right (fun h => hζ (Combinatorics.mem_allSetPartitions.2 h))]
    have h1 : ∑ ζ ∈ Combinatorics.allSetPartitions (Finset.univ : Finset (Fin N)), crp θ N N ζ =
        1 := by
      have := (crp θ N N).tsum_coe
      rwa [tsum_eq_sum (s := Combinatorics.allSetPartitions (Finset.univ : Finset (Fin N))) hsupp]
          at this
    rw [← h1]
    refine sum_nbij' (fun P => P.parts)
      (fun ζ => if h : Combinatorics.IsSetPartition (Finset.univ : Finset (Fin N)) ζ then
        Combinatorics.finpartitionOfSetPartition h else ⊥) ?_ ?_ ?_ ?_ ?_
    · intro P _
      exact Combinatorics.mem_allSetPartitions.2 (Combinatorics.isSetPartition_parts P)
    · intro ζ hζ
      exact mem_univ _
    · intro P _
      rw [dite_eq_left (Combinatorics.isSetPartition_parts P)]
      exact Finpartition.ext rfl
    · intro ζ hζ
      rw [dite_eq_left (Combinatorics.mem_allSetPartitions.1 hζ)]
      rfl
    · intro P _
      rfl)

end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.InfinitePartitions

namespace Rhone.Coalescent.ExchangeablePartition

abbrev EInf := Setoid ℕ

def restrictInf (n : ℕ) (R : EInf) : Setoid (Fin n) := Setoid.comap (fun i : Fin n ↦ (i : ℕ)) R

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.PartitionEncoding

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory

open Classical in
noncomputable def encode (R : EInf) : ℕ × ℕ → Bool := fun p ↦ decide (R.r p.1 p.2)

noncomputable scoped instance measurableSpace_EInf : MeasurableSpace EInf :=
  MeasurableSpace.comap encode inferInstance

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxConstruction

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Nat

def permAction (σ : Equiv.Perm ℕ) (R : Setoid ℕ) : Setoid ℕ := Setoid.comap σ.symm R

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Ancestral

namespace Rhone.MarkovChain

open Finset MeasureTheory

instance instMeasurableSpaceFinpartition {β : Type*} [Lattice β] [OrderBot β] (a : β) :
    MeasurableSpace (Finpartition a) := ⊤

instance instDiscreteMeasurableSpaceFinpartition {β : Type*} [Lattice β] [OrderBot β] (a : β) :
    DiscreteMeasurableSpace (Finpartition a) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit

namespace Rhone.Coalescent
open Finset MeasureTheory ExchangeablePartition
open scoped ExchangeablePartition

noncomputable def finitePartitionOfSetoid {n : ℕ} (ξ : Setoid (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid ξ

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.EwensProjectiveLaw

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability

local instance ewensFiniteStateMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) := ⊤

local instance ewensFiniteStateDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.InfiniteEwensPartitions

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

noncomputable def finitePartitionRestriction (n : ℕ) (R : EInf) :
    Finpartition (Finset.univ : Finset (Fin n)) := finitePartitionOfSetoid (restrictInf n R)

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Palomar.InfiniteEwens.Challenge

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition
attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Thm 1.6, pp. 17–19. -/
theorem ewensPartitionLaw_unique {θ : ℝ} (hθ : 0 < θ) (ν κ : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure)
    (hκ : ∀ n, κ.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) :
    ν = κ := by
  sorry

/--
Source: berestycki2009, sec. 1.3.1, Thms 1.5 and 1.6, pp. 17–19. Background: berestycki2009,
sec. 1.1, Definition 1.1, p. 8. -/
theorem ewensPartitionLaw_sampling {θ : ℝ} (hθ : 0 < θ) (ν : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure)
    {n : ℕ} (e : Fin n ↪ ℕ) :
    ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
      (crpPartition hθ n).toMeasure := by
  sorry

/--
Source: berestycki2009, sec. 1.3.1, eq. (8) and the paragraph after it, Thms 1.5 and 1.6,
pp. 17–19. Background: berestycki2009, sec. 1.1, Definition 1.1, p. 8. -/
theorem infiniteEwensLaw_existsUnique {θ : ℝ} (hθ : 0 < θ) :
    ∃! ν : Measure EInf, IsProbabilityMeasure ν ∧
      (∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) ∧
      (∀ σ : Equiv.Perm ℕ, ν.map (permAction σ) = ν) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ),
        ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
          (crpPartition hθ n).toMeasure) := by
  sorry

end Rhone.Coalescent
