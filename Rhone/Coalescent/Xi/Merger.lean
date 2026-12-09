/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/StateSpace.lean, Descent/Coalescent/MultiMerge.lean,
    Descent/Coalescent/Xi.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.ER <- Descent.Coalescent.ER,
    Rhone.Coalescent.ExchangeablePartition.blocks <- Descent.Coalescent.blocks,
    Rhone.Coalescent.ExchangeablePartition.mergeMap <- Descent.Coalescent.mergeMap,
    Rhone.Coalescent.ExchangeablePartition.merge <- Descent.Coalescent.merge,
    Rhone.Coalescent.ExchangeablePartition.mergeMap_apply_of_ne <-
    Descent.Coalescent.mergeMap_apply_of_ne,
    Rhone.Coalescent.ExchangeablePartition.mergeMap_apply_self <-
    Descent.Coalescent.mergeMap_apply_self, Rhone.Coalescent.ExchangeablePartition.mergeSetMap <-
    Descent.Coalescent.mergeSetMap, Rhone.Coalescent.ExchangeablePartition.mergeSet <-
    Descent.Coalescent.mergeSet, Rhone.Coalescent.ExchangeablePartition.mergeSetMap_of_mem <-
    Descent.Coalescent.mergeSetMap_of_mem,
    Rhone.Coalescent.ExchangeablePartition.mergeSetMap_of_not_mem <-
    Descent.Coalescent.mergeSetMap_of_not_mem, Rhone.Coalescent.ExchangeablePartition.le_mergeSet <-
    Descent.Coalescent.le_mergeSet, Rhone.Coalescent.ExchangeablePartition.range_mergeSetMap <-
    Descent.Coalescent.range_mergeSetMap, Rhone.Coalescent.ExchangeablePartition.blocks_mergeSet <-
    Descent.Coalescent.blocks_mergeSet, Rhone.Coalescent.ExchangeablePartition.mergeSet_pair <-
    Descent.Coalescent.mergeSet_pair, Rhone.Coalescent.ExchangeablePartition.blocks_mergeSet_pair <-
    Descent.Coalescent.blocks_mergeSet_pair, Rhone.Coalescent.ExchangeablePartition.mergeIdem <-
    Descent.Coalescent.mergeIdem, Rhone.Coalescent.ExchangeablePartition.le_mergeIdem <-
    Descent.Coalescent.le_mergeIdem, Rhone.Coalescent.ExchangeablePartition.blocks_mergeIdem <-
    Descent.Coalescent.blocks_mergeIdem, Rhone.Coalescent.ExchangeablePartition.blocks_mergeIdem_le
    <- Descent.Coalescent.blocks_mergeIdem_le,
    Rhone.Coalescent.ExchangeablePartition.mergeSet_eq_mergeIdem <-
    Descent.Coalescent.mergeSet_eq_mergeIdem,
    Rhone.Coalescent.ExchangeablePartition.merge_eq_mergeIdem <-
    Descent.Coalescent.merge_eq_mergeIdem,
    Rhone.Coalescent.ExchangeablePartition.blocks_mergeIdem_add_card_absorbed <-
    Descent.Coalescent.blocks_mergeIdem_add_card_absorbed,
    Rhone.Coalescent.ExchangeablePartition.mergeIdem_id <- Descent.Coalescent.mergeIdem_id
  changes: Selected declarations; renamed namespace; ported from Lean v4.24.0; reduced imports;
    Mathlib API names updated; citing docstrings.
-/
module

public import Mathlib.Data.Setoid.Partition
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-! # Finite simultaneous mergers -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset

/-- Source: sauers2026_descent, “Descent/Coalescent/StateSpace.lean: Descent.Coalescent.ER”. -/
abbrev ER (n : ℕ) := Setoid (Fin n)

/-- Source: sauers2026_descent, “Descent/Coalescent/StateSpace.lean: Descent.Coalescent.blocks”. -/
noncomputable def blocks {n : ℕ} (ξ : ER n) : ℕ := Nat.card (Quotient ξ)

open Classical in
/-- Source: sauers2026_descent, “Descent/Coalescent/StateSpace.lean: Descent.Coalescent.mergeMap”.
-/
noncomputable def mergeMap {n : ℕ} (ξ : ER n) (a b : Quotient ξ) : Quotient ξ → Quotient ξ :=
  fun c ↦ if c = b then a else c

/-- Source: sauers2026_descent, “Descent/Coalescent/StateSpace.lean: Descent.Coalescent.merge”. -/
@[instance_reducible]
noncomputable def merge {n : ℕ} (ξ : ER n) (a b : Quotient ξ) : ER n :=
  Setoid.ker fun x ↦ mergeMap ξ a b (Quotient.mk ξ x)

/-- Source: sauers2026_descent, “Descent/Coalescent/StateSpace.lean:
Descent.Coalescent.mergeMap_apply_of_ne”. -/
theorem mergeMap_apply_of_ne {n : ℕ} (ξ : ER n) (a b c : Quotient ξ) (h : c ≠ b) :
    mergeMap ξ a b c = c := by
  simp [mergeMap, h]

/-- Source: sauers2026_descent, “Descent/Coalescent/StateSpace.lean:
Descent.Coalescent.mergeMap_apply_self”. -/
@[simp] theorem mergeMap_apply_self {n : ℕ} (ξ : ER n) (a b : Quotient ξ) :
    mergeMap ξ a b b = a := by
  simp [mergeMap]

open Classical in
/--
Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean: Descent.Coalescent.mergeSetMap”. -/
noncomputable def mergeSetMap {n : ℕ} (ξ : ER n) (S : Finset (Quotient ξ)) (a : Quotient ξ) :
    Quotient ξ → Quotient ξ := fun c ↦ if c ∈ S then a else c

/-- Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean: Descent.Coalescent.mergeSet”.
-/
@[instance_reducible]
noncomputable def mergeSet {n : ℕ} (ξ : ER n) (S : Finset (Quotient ξ)) (a : Quotient ξ) :
    ER n :=
  Setoid.ker fun x ↦ mergeSetMap ξ S a (Quotient.mk ξ x)

/-- Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean:
Descent.Coalescent.mergeSetMap_of_mem”. -/
theorem mergeSetMap_of_mem {n : ℕ} (ξ : ER n) {S : Finset (Quotient ξ)} {a c : Quotient ξ}
    (h : c ∈ S) : mergeSetMap ξ S a c = a := by
  simp [mergeSetMap, h]

/-- Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean:
Descent.Coalescent.mergeSetMap_of_not_mem”. -/
theorem mergeSetMap_of_not_mem {n : ℕ} (ξ : ER n) {S : Finset (Quotient ξ)} {a c : Quotient ξ}
    (h : c ∉ S) : mergeSetMap ξ S a c = c := by
  simp [mergeSetMap, h]

/--
Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean: Descent.Coalescent.le_mergeSet”. -/
theorem le_mergeSet {n : ℕ} (ξ : ER n) (S : Finset (Quotient ξ)) (a : Quotient ξ) :
    ξ ≤ mergeSet ξ S a := by
  intro x y hxy
  change mergeSetMap ξ S a (Quotient.mk ξ x) = mergeSetMap ξ S a (Quotient.mk ξ y)
  exact congrArg _ (Quotient.sound hxy)

/-- Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean:
Descent.Coalescent.range_mergeSetMap”. -/
theorem range_mergeSetMap {n : ℕ} (ξ : ER n) {S : Finset (Quotient ξ)} {a : Quotient ξ}
    (ha : a ∈ S) :
    Set.range (fun x : Fin n ↦ mergeSetMap ξ S a (Quotient.mk ξ x))
      = {c | c ∉ S} ∪ {a} := by
  ext c
  simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : Quotient.mk ξ x ∈ S
    · exact Or.inr (mergeSetMap_of_mem ξ hx)
    · rw [mergeSetMap_of_not_mem ξ hx]
      exact Or.inl hx
  · rintro (hc | rfl)
    · obtain ⟨x, hx⟩ := Quotient.exists_rep c
      refine ⟨x, ?_⟩
      rw [hx, mergeSetMap_of_not_mem ξ hc]
    · obtain ⟨x, hx⟩ := Quotient.exists_rep c
      refine ⟨x, ?_⟩
      rw [hx, mergeSetMap_of_mem ξ (hx ▸ ha)]

/-- Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean:
Descent.Coalescent.blocks_mergeSet”. -/
theorem blocks_mergeSet {n : ℕ} (ξ : ER n) {S : Finset (Quotient ξ)} {a : Quotient ξ}
    (ha : a ∈ S) : blocks (mergeSet ξ S a) + (S.card - 1) = blocks ξ := by
  classical
  let : Fintype (Quotient ξ) := Fintype.ofFinite _
  have hnotmem : a ∉ {c : Quotient ξ | c ∉ S} := by
    simp only [Set.mem_ofPred_eq, not_not]
    exact ha
  have hrange : blocks (mergeSet ξ S a)
      = Nat.card ({c : Quotient ξ | c ∉ S} : Set _) + 1 := by
    unfold blocks mergeSet
    rw [Nat.card_congr (Setoid.quotientKerEquivRange _),
      Nat.card_congr (Set.equivOfEq (range_mergeSetMap ξ ha)), Set.union_singleton,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem hnotmem (Set.toFinite _)]
  have hcompl : Nat.card ({c : Quotient ξ | c ∉ S} : Set _)
      = Fintype.card (Quotient ξ) - S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    have hset : {c : Quotient ξ | c ∉ S}.toFinset = Sᶜ := by
      ext c
      simp
    rw [hset, Finset.card_compl]
  have hcard : blocks ξ = Fintype.card (Quotient ξ) := Nat.card_eq_fintype_card
  have hle : S.card ≤ Fintype.card (Quotient ξ) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ S)
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
  rw [hrange, hcompl, hcard]
  omega

open Classical in
/--
Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean: Descent.Coalescent.mergeSet_pair”.
-/
theorem mergeSet_pair {n : ℕ} (ξ : ER n) {a b : Quotient ξ} (hab : a ≠ b) :
    mergeSet ξ {a, b} a = merge ξ a b := by
  refine Setoid.ext fun x y ↦ ?_
  have hmap : ∀ c : Quotient ξ, mergeSetMap ξ {a, b} a c = mergeMap ξ a b c := by
    intro c
    by_cases hc : c = b
    · rw [hc, mergeSetMap_of_mem ξ (by simp), mergeMap_apply_self]
    · by_cases hca : c = a
      · rw [hca, mergeSetMap_of_mem ξ (by simp), mergeMap_apply_of_ne ξ a b a hab]
      · rw [mergeSetMap_of_not_mem ξ (by simp [hca, hc]), mergeMap_apply_of_ne ξ a b c hc]
  constructor
  · intro h
    change mergeMap ξ a b (Quotient.mk ξ x) = mergeMap ξ a b (Quotient.mk ξ y)
    rw [← hmap, ← hmap]
    exact h
  · intro h
    change mergeSetMap ξ {a, b} a (Quotient.mk ξ x) = mergeSetMap ξ {a, b} a (Quotient.mk ξ y)
    rw [hmap, hmap]
    exact h

open Classical in
/-- Source: sauers2026_descent, “Descent/Coalescent/MultiMerge.lean:
Descent.Coalescent.blocks_mergeSet_pair”. -/
theorem blocks_mergeSet_pair {n : ℕ} (ξ : ER n) {a b : Quotient ξ} (hab : a ≠ b) :
    blocks (mergeSet ξ {a, b} a) + 1 = blocks ξ := by
  have hcard : ({a, b} : Finset (Quotient ξ)).card = 2 := Finset.card_pair hab
  have h := blocks_mergeSet ξ (S := {a, b}) (a := a) (by simp)
  rw [hcard] at h
  simpa using h

/-- Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.mergeIdem”. -/
@[instance_reducible]
noncomputable def mergeIdem {n : ℕ} (ξ : ER n) (f : Quotient ξ → Quotient ξ) : ER n :=
  Setoid.ker fun x ↦ f (Quotient.mk ξ x)

/-- Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.le_mergeIdem”. -/
theorem le_mergeIdem {n : ℕ} (ξ : ER n) (f : Quotient ξ → Quotient ξ) :
    ξ ≤ mergeIdem ξ f := by
  intro x y hxy
  change f (Quotient.mk ξ x) = f (Quotient.mk ξ y)
  exact congrArg f (Quotient.sound hxy)

/-- Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.blocks_mergeIdem”.
-/
theorem blocks_mergeIdem {n : ℕ} (ξ : ER n) (f : Quotient ξ → Quotient ξ) :
    blocks (mergeIdem ξ f) = Nat.card (Set.range f) := by
  unfold blocks mergeIdem
  rw [Nat.card_congr (Setoid.quotientKerEquivRange _)]
  refine Nat.card_congr (Set.equivOfEq ?_)
  ext c
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Quotient.mk ξ x, rfl⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨x, hx⟩ := Quotient.exists_rep d
    exact ⟨x, by rw [hx]⟩

/--
Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.blocks_mergeIdem_le”. -/
theorem blocks_mergeIdem_le {n : ℕ} (ξ : ER n) (f : Quotient ξ → Quotient ξ) :
    blocks (mergeIdem ξ f) ≤ blocks ξ := by
  classical
  let : Fintype (Quotient ξ) := Fintype.ofFinite _
  rw [blocks_mergeIdem]
  unfold blocks
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_range_le f

/--
Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.mergeSet_eq_mergeIdem”.
-/
theorem mergeSet_eq_mergeIdem {n : ℕ} (ξ : ER n) (S : Finset (Quotient ξ)) (a : Quotient ξ) :
    mergeSet ξ S a = mergeIdem ξ (mergeSetMap ξ S a) := rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.merge_eq_mergeIdem”.
-/
theorem merge_eq_mergeIdem {n : ℕ} (ξ : ER n) (a b : Quotient ξ) :
    merge ξ a b = mergeIdem ξ (mergeMap ξ a b) := rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/Xi.lean:
Descent.Coalescent.blocks_mergeIdem_add_card_absorbed”. -/
theorem blocks_mergeIdem_add_card_absorbed {n : ℕ} (ξ : ER n) (f : Quotient ξ → Quotient ξ) :
    blocks (mergeIdem ξ f) + (blocks ξ - blocks (mergeIdem ξ f)) = blocks ξ := by
  have h := blocks_mergeIdem_le ξ f
  omega

/-- Source: sauers2026_descent, “Descent/Coalescent/Xi.lean: Descent.Coalescent.mergeIdem_id”. -/
theorem mergeIdem_id {n : ℕ} (ξ : ER n) : mergeIdem ξ id = ξ := by
  refine Setoid.ext fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Quotient.exact (show Quotient.mk ξ x = Quotient.mk ξ y from h)
  · change id (Quotient.mk ξ x) = id (Quotient.mk ξ y)
    exact congrArg _ (Quotient.sound h)

end Rhone.Coalescent.ExchangeablePartition
