/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.KingmanTripleTest
public import Rhone.Coalescent.Xi.TwoPairTest
public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Mathlib.Data.Fin.VecNotation

/-! # Small samples that detect a nonbinary partition transition -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Finset Function

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {π σ : Finpartition (univ : Finset α)}

private theorem same_part_of_coarsens (hle : π ≤ σ) {a b : α}
    (hab : π.part a = π.part b) : σ.part a = σ.part b := by
  obtain ⟨S, hS, hsubset⟩ := hle (π.part_mem.mpr (mem_univ a))
  have ha := σ.part_eq_of_mem hS (hsubset (π.mem_part (mem_univ a)))
  have hb := σ.part_eq_of_mem hS (hsubset (hab.symm ▸ π.mem_part (mem_univ b)))
  exact ha.trans hb.symm

private theorem restrictAlong_eq_of_part_relation
    {n : ℕ} (f : Fin n → α) (ρ : Finpartition (univ : Finset (Fin n)))
    (h : ∀ i j, σ.part (f i) = σ.part (f j) ↔ ρ.part i = ρ.part j) :
    restrictAlong f σ = ρ := by
  apply finpartition_eq_of_mem_part_iff
  intro i j
  rw [restrictAlong, Finpartition.mem_part_ofSetoid_iff_rel]
  change σ.part (f i) = σ.part (f j) ↔ j ∈ ρ.part i
  rw [h, ρ.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]
  exact eq_comm

private theorem restrictAlong_bot_of_distinct_parts
    {n : ℕ} (f : Fin n → α) (h : Injective (π.part ∘ f)) :
    restrictAlong f π = ⊥ := by
  apply restrictAlong_eq_of_part_relation
  intro i j
  rw [part_bot, part_bot, singleton_inj]
  exact ⟨@h i j, congrArg (π.part ∘ f)⟩

private theorem tripleWitness {a b c : α}
    (hab : π.part a ≠ π.part b) (hac : π.part a ≠ π.part c)
    (hbc : π.part b ≠ π.part c) (h₀ : σ.part a = σ.part b) (h₁ : σ.part a = σ.part c) :
    ∃ f : Fin 3 → α, restrictAlong f π = ⊥ ∧ restrictAlong f σ = ⊤ := by
  let f : Fin 3 → α := ![a, b, c]
  refine ⟨f, restrictAlong_bot_of_distinct_parts f ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hab,
      Ne.symm hac, Ne.symm hbc]
  · apply restrictAlong_eq_of_part_relation
    intro i j
    have htop (k : Fin 3) : (⊤ : Finpartition (univ : Finset (Fin 3))).part k = univ :=
      mem_singleton.mp (Finpartition.parts_top_subset _
        ((⊤ : Finpartition (univ : Finset (Fin 3))).part_mem.mpr (mem_univ k)))
    simp only [htop, iff_true]
    fin_cases i <;> fin_cases j <;> simp_all [f]

private theorem twoPairWitness {a b c d : α}
    (hab : π.part a ≠ π.part b) (hac : π.part a ≠ π.part c)
    (had : π.part a ≠ π.part d) (hbc : π.part b ≠ π.part c)
    (hbd : π.part b ≠ π.part d) (hcd : π.part c ≠ π.part d)
    (h₀ : σ.part a = σ.part b) (h₁ : σ.part c = σ.part d) (hne : σ.part a ≠ σ.part c) :
    ∃ f : Fin 4 → α, restrictAlong f π = ⊥ ∧ restrictAlong f σ = xiTwoPairPartition := by
  let f : Fin 4 → α := ![a, b, c, d]
  refine ⟨f, restrictAlong_bot_of_distinct_parts f ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hab,
      Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  · apply finpartition_eq_of_mem_part_iff
    intro i j
    rw [restrictAlong, Finpartition.mem_part_ofSetoid_iff_rel,
      xiTwoPairPartition, mem_part_kerPartition]
    change σ.part (f i) = σ.part (f j) ↔ xiTwoPairGroup i = xiTwoPairGroup j
    have hne' := Ne.symm hne
    fin_cases i <;> fin_cases j <;> simp_all [f, xiTwoPairGroup]

private noncomputable def representative (B : π.parts) : α :=
  (exists_blockOf_eq B).choose

private theorem blockOf_representative (B : π.parts) : blockOf π (representative B) = B :=
  (exists_blockOf_eq B).choose_spec.2

private theorem part_representative (B : π.parts) : π.part (representative B) = B.val :=
  congrArg Subtype.val (blockOf_representative B)

private theorem eq_ker_representatives (hle : π ≤ σ) :
    σ = kerPartition (fun a => σ.part (representative (blockOf π a))) := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [mem_part_kerPartition, σ.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a),
    same_part_of_coarsens hle (part_representative (blockOf π a)),
    same_part_of_coarsens hle (part_representative (blockOf π b))]
  exact eq_comm

private theorem exists_coarsening_collision (hle : π ≤ σ) (hne : σ ≠ π) :
    ∃ A B : π.parts, A ≠ B ∧ σ.part (representative A) = σ.part (representative B) := by
  let g : π.parts → Finset α := fun B => σ.part (representative B)
  have hker : σ = kerPartition (fun a => g (blockOf π a)) := eq_ker_representatives hle
  change ∃ A B : π.parts, A ≠ B ∧ g A = g B
  by_contra h
  push Not at h
  apply hne
  rw [hker]
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [mem_part_kerPartition, π.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
  exact ⟨fun he => (congrArg Subtype.val (by_contra (fun hn => h _ _ hn he) :
    blockOf π a = blockOf π b)).symm, fun he => congrArg g (Subtype.ext he.symm)⟩

theorem exists_xiPairWitness (hle : π ≤ σ) (hne : σ ≠ π) :
    ∃ f : Fin 2 → α, restrictAlong f π = ⊥ ∧ restrictAlong f σ = ⊤ := by
  obtain ⟨A, B, hAB, hEq⟩ := exists_coarsening_collision hle hne
  let f : Fin 2 → α := ![representative A, representative B]
  have hparts : π.part (representative A) ≠ π.part (representative B) := by
    rw [part_representative, part_representative]
    exact fun h => hAB (Subtype.ext h)
  refine ⟨f, restrictAlong_bot_of_distinct_parts f ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hparts]
  · apply restrictAlong_eq_of_part_relation
    intro i j
    have htop (k : Fin 2) : (⊤ : Finpartition (univ : Finset (Fin 2))).part k = univ :=
      mem_singleton.mp (Finpartition.parts_top_subset _
        ((⊤ : Finpartition (univ : Finset (Fin 2))).part_mem.mpr (mem_univ k)))
    simp only [htop, iff_true]
    fin_cases i <;> fin_cases j <;> simp_all [f]

theorem exists_xiLowSampleWitness (hle : π ≤ σ) (hne : σ ≠ π) (hbad : σ ∉ merges π) :
    (∃ f : Fin 3 → α, restrictAlong f π = ⊥ ∧ restrictAlong f σ = ⊤) ∨
      (∃ f : Fin 4 → α, restrictAlong f π = ⊥ ∧ restrictAlong f σ = xiTwoPairPartition) := by
  classical
  let g : π.parts → Finset α := fun B => σ.part (representative B)
  have hker : σ = kerPartition (fun a => g (blockOf π a)) := eq_ker_representatives hle
  obtain ⟨A, B, hAB, hEq⟩ := exists_coarsening_collision hle hne
  let s : Finset (Finset α) := {A.val, B.val}
  have hABv : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
  have hs : s ⊆ π.parts := by
    intro C h
    simp only [s, mem_insert, mem_singleton] at h
    exact h.elim (fun he => he ▸ A.property) (fun he => he ▸ B.property)
  have hpair : ∃ C D : π.parts, C ≠ D ∧ g C = g D ∧
      ¬ (C.val ∈ s ∧ D.val ∈ s) := by
    by_contra h
    push Not at h
    apply hbad
    have he : σ = mergeBlocks π s := by
      rw [hker]
      refine (kerPartition_blockOf_eq_mergeBlocks_iff g hs (by simp [s])).2 ?_
      intro C D
      constructor
      · intro he
        by_cases hCD : C = D
        · exact Or.inl hCD
        · exact Or.inr (h C D hCD he)
      · rintro (rfl | ⟨hc, hd⟩)
        · rfl
        · have hm (E : π.parts) (he : E.val ∈ s) : E = A ∨ E = B := by
            simpa only [s, mem_insert, mem_singleton, ← Subtype.ext_iff] using he
          obtain rfl | rfl := hm C hc <;> obtain rfl | rfl := hm D hd
          · rfl
          · exact hEq
          · exact hEq.symm
          · rfl
    rw [he, merges]
    exact mem_image_of_mem _ (mem_powersetCard.2 ⟨hs, card_pair hABv⟩)
  obtain ⟨C, D, hCD, hEq', hout⟩ := hpair
  have hd (X Y : π.parts) (h : X ≠ Y) :
      π.part (representative X) ≠ π.part (representative Y) := by
    rw [part_representative, part_representative]
    exact fun he => h (Subtype.ext he)
  by_cases hw : g A = g C
  · left
    have he (E : π.parts) (hE : E.val ∉ s) :
        A ≠ E ∧ B ≠ E := by
      refine ⟨fun h => hE ?_, fun h => hE ?_⟩ <;> rw [← h] <;> simp [s]
    by_cases hC : C.val ∈ s
    · have hD : D.val ∉ s := fun h => hout ⟨hC, h⟩
      exact tripleWitness (hd _ _ hAB) (hd _ _ (he D hD).1) (hd _ _ (he D hD).2)
        hEq (hw.trans hEq')
    · exact tripleWitness (hd _ _ hAB) (hd _ _ (he C hC).1) (hd _ _ (he C hC).2) hEq hw
  · right
    have hac : A ≠ C := fun h => hw (congrArg g h)
    have had : A ≠ D := fun h => hw ((congrArg g h).trans hEq'.symm)
    have hbc : B ≠ C := fun h => hw (hEq.trans (congrArg g h))
    have hbd : B ≠ D := fun h => hw (hEq.trans ((congrArg g h).trans hEq'.symm))
    exact twoPairWitness (hd _ _ hAB) (hd _ _ hac) (hd _ _ had)
      (hd _ _ hbc) (hd _ _ hbd) (hd _ _ hCD) hEq hEq' hw

end Rhone.Coalescent.ExchangeablePartition
