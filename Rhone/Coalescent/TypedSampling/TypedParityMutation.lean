/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.SelectedLabelSampling
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Rhone.Coalescent.TypedSampling.ThreeSampleBiallelicMoments

/-! # Mutation rewards of signed typed ancestral clades -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset TwoLocusGenealogy TypedAncestralChain

def typedSign {n : ℕ} (S C : Finset (Fin n)) (τ : Fin n → Option (Fin 2)) : ℝ :=
  ∏ i ∈ S \ C, (τ i).elim 0 alleleSign

theorem typedSign_setT {n : ℕ} (S C D : Finset (Fin n)) (hD : D ⊆ C)
    (τ : Fin n → Option (Fin 2)) (a : Fin 2) :
    typedSign S (C \ D) (setT τ D a) = typedSign S C τ * alleleSign a ^ (S ∩ D).card := by
  have hset : S \ (C \ D) = (S \ C) ∪ (S ∩ D) := by
    ext i
    simp only [mem_sdiff, mem_union, mem_inter]
    have hi (h : i ∈ D) : i ∈ C := hD h
    tauto
  have hd : Disjoint (S \ C) (S ∩ D) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (hD (mem_inter.mp hj).2)
  unfold typedSign
  rw [hset, prod_union hd]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [setT_of_not_mem (fun h => (mem_sdiff.mp hi).2 (hD h))]
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [setT_of_mem (mem_inter.mp hi).2]
    rfl

theorem uniform_sign_power_sum (k : ℕ) :
    (∑ a : Fin 2, (1/2 : ℝ) * alleleSign a ^ k) = if Even k then 1 else 0 := by
  rw [Fin.sum_univ_two]
  have h1 : alleleSign 1 = -1 := by norm_num [alleleSign]
  rw [h1]
  by_cases hk : Even k
  · norm_num [alleleSign, hk, hk.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp hk
    norm_num [alleleSign, hk, ho.neg_one_pow]

theorem typedSign_mutation_mean {n : ℕ} (S C D : Finset (Fin n)) (hD : D ⊆ C)
    (τ : Fin n → Option (Fin 2)) :
    (∑ a : Fin 2, (1/2 : ℝ) * typedSign S (C \ D) (setT τ D a)) =
      if Even (S ∩ D).card then typedSign S C τ else 0 := by
  simp_rw [typedSign_setT S C D hD τ]
  have he : (∑ a : Fin 2, (1/2 : ℝ) * (typedSign S C τ * alleleSign a ^ (S ∩ D).card)) =
      typedSign S C τ * ∑ a : Fin 2, (1/2 : ℝ) * alleleSign a ^ (S ∩ D).card := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  rw [he, uniform_sign_power_sum]
  split_ifs <;> simp

def typedResolvedWeight {n : ℕ} (S T : Finset (Fin n)) (s : TSt n 2 2) : ℝ :=
  typedSign S (coverA s.1) s.2.1 * typedSign T (coverB s.1) s.2.2

theorem typedResolvedWeight_coal {n : ℕ} (S T : Finset (Fin n)) (s : TSt n 2 2)
    {p q : Lin n} (hp : p ∈ s.1) (hq : q ∈ s.1.erase p) :
    typedResolvedWeight S T (coalL s.1 p q,s.2) = typedResolvedWeight S T s := by
  simp only [typedResolvedWeight, coverA_coal hp hq, coverB_coal hp hq]

theorem typedResolvedWeight_rec {n : ℕ} (S T : Finset (Fin n)) (s : TSt n 2 2)
    (hw : WF s.1) {p : Lin n} (hp : p ∈ s.1) :
    typedResolvedWeight S T (recL s.1 p,s.2) = typedResolvedWeight S T s := by
  simp only [typedResolvedWeight, coverA_rec hw hp, coverB_rec hw hp]

theorem typedResolvedWeight_mutA {n : ℕ} (S T : Finset (Fin n)) (s : TSt n 2 2)
    (hw : WF s.1) {p : Lin n} (hp : p ∈ s.1) :
    (∑ a : Fin 2, (1/2 : ℝ) * typedResolvedWeight S T
      (mutAL s.1 p,setT s.2.1 p.1 a,s.2.2)) =
      if Even (S ∩ p.1).card then typedResolvedWeight S T s else 0 := by
  simp only [typedResolvedWeight, coverA_mutA hw hp, coverB_mutA hw hp, ← mul_assoc, ← sum_mul]
  have hsub : p.1 ⊆ coverA s.1 := fun i hi => mem_biUnion.mpr ⟨p,hp,hi⟩
  rw [typedSign_mutation_mean _ _ _ hsub]
  split_ifs <;> simp

theorem typedResolvedWeight_mutB {n : ℕ} (S T : Finset (Fin n)) (s : TSt n 2 2)
    (hw : WF s.1) {p : Lin n} (hp : p ∈ s.1) :
    (∑ b : Fin 2, (1/2 : ℝ) * typedResolvedWeight S T
      (mutBL s.1 p,s.2.1,setT s.2.2 p.2 b)) =
      if Even (T ∩ p.2).card then typedResolvedWeight S T s else 0 := by
  simp only [typedResolvedWeight, coverA_mutB hw hp, coverB_mutB hw hp]
  have he : (∑ b : Fin 2, (1/2 : ℝ) *
      (typedSign S (coverA s.1) s.2.1 * typedSign T (coverB s.1 \ p.2) (setT s.2.2 p.2 b))) =
      typedSign S (coverA s.1) s.2.1 * ∑ b : Fin 2, (1/2 : ℝ) *
        typedSign T (coverB s.1 \ p.2) (setT s.2.2 p.2 b) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  rw [he]
  have hsub : p.2 ⊆ coverB s.1 := fun i hi => mem_biUnion.mpr ⟨p,hp,hi⟩
  rw [typedSign_mutation_mean _ _ _ hsub]
  split_ifs <;> simp

def typedParityTag {n : ℕ} (S T : Finset (Fin n)) (p : Lin n) : Bool × Bool :=
  (decide (¬ Even (S ∩ p.1).card), decide (¬ Even (T ∩ p.2).card))

private theorem parity_union {n : ℕ} (S D E : Finset (Fin n)) (hd : Disjoint D E) :
    decide (¬ Even (S ∩ (D ∪ E)).card) =
      Bool.xor (decide (¬ Even (S ∩ D).card)) (decide (¬ Even (S ∩ E).card)) := by
  have he : (S ∩ (D ∪ E)).card = (S ∩ D).card + (S ∩ E).card := by
    rw [inter_union_distrib_left,
      card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  rw [he]
  by_cases hD : Even (S ∩ D).card <;> by_cases hE : Even (S ∩ E).card <;>
    simp [Nat.even_add, hD, hE]

theorem typedParityTag_union {n : ℕ} (S T : Finset (Fin n)) {L : Finset (Lin n)}
    (hL : WF L) {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L.erase p) :
    typedParityTag S T (p.1 ∪ q.1,p.2 ∪ q.2) =
      (Bool.xor (typedParityTag S T p).1 (typedParityTag S T q).1,
        Bool.xor (typedParityTag S T p).2 (typedParityTag S T q).2) := by
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  unfold typedParityTag
  rw [parity_union S p.1 q.1 (hL.disjA p hp q hq' hne.symm),
    parity_union T p.2 q.2 (hL.disjB p hp q hq' hne.symm)]

theorem typedParityTag_split {n : ℕ} (S T : Finset (Fin n)) (p : Lin n) :
    typedParityTag S T (p.1,∅) = ((typedParityTag S T p).1,false) ∧
      typedParityTag S T (∅,p.2) = (false,(typedParityTag S T p).2) := by
  simp [typedParityTag]

private theorem oddClades_card_bound_parity {α β : Type*} [DecidableEq β]
    (S : Finset β) (L : Finset α) (C : α → Finset β)
    (hC : (L : Set α).PairwiseDisjoint C) :
    (L.filter fun p => Odd (S ∩ C p).card).card ≤ S.card ∧
      (Odd (L.filter fun p => Odd (S ∩ C p).card).card ↔ Odd (S ∩ L.biUnion C).card) := by
  classical
  have hd : (L : Set α).PairwiseDisjoint (fun p => S ∩ C p) := by
    intro p hp q hq hne
    exact (hC hp hq hne).mono inter_subset_right inter_subset_right
  have he : S ∩ L.biUnion C = L.biUnion (fun p => S ∩ C p) := by
    ext i
    simp only [mem_inter, mem_biUnion]
    aesop
  have hcard : (S ∩ L.biUnion C).card = ∑ p ∈ L, (S ∩ C p).card := by
    rw [he, card_biUnion hd]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (card_le_card (inter_subset_left : S ∩ L.biUnion C ⊆ S))
    rw [hcard, card_eq_sum_ones, sum_filter]
    apply sum_le_sum
    intro p _
    split_ifs with hp
    · have ho : (S ∩ C p).card ≠ 0 := fun h => by rw [h] at hp; exact (by decide : ¬ Odd 0) hp
      omega
    · exact Nat.zero_le _
  · rw [hcard, odd_sum_iff_odd_card_odd]

def typedOddA {n : ℕ} (S : Finset (Fin n)) (L : Finset (Lin n)) : Finset (Lin n) :=
  L.filter fun p => Odd (S ∩ p.1).card

def typedOddB {n : ℕ} (T : Finset (Fin n)) (L : Finset (Lin n)) : Finset (Lin n) :=
  L.filter fun p => Odd (T ∩ p.2).card

theorem typedOddA_card_bound_parity {n : ℕ} (S : Finset (Fin n)) (L : Finset (Lin n)) (hL : WF L) :
    (typedOddA S L).card ≤ S.card ∧
      (Odd (typedOddA S L).card ↔ Odd (S ∩ coverA L).card) :=
  oddClades_card_bound_parity S L Prod.fst (fun _ hp _ hq => hL.disjA _ hp _ hq)

theorem typedOddB_card_bound_parity {n : ℕ} (T : Finset (Fin n)) (L : Finset (Lin n)) (hL : WF L) :
    (typedOddB T L).card ≤ T.card ∧
      (Odd (typedOddB T L).card ↔ Odd (T ∩ coverB L).card) :=
  oddClades_card_bound_parity T L Prod.snd (fun _ hp _ hq => hL.disjB _ hp _ hq)

theorem qProb_signMoment_eq_restricted_resolvedWeight {n : ℕ} {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (S T : Finset (Fin n)) :
    ∃ U : TSt n 2 2 → ℝ,
      (∀ s, s.1 = ∅ → U s = typedResolvedWeight S T s) ∧
      (∀ s, WF s.1 → stepT a b ρ (fun _ => 1/2) (fun _ => 1/2)
        (fun t => U t - U s) s = 0) ∧
      (∑ w : (Fin n → Fin 2) × (Fin n → Fin 2),
        qProb a b ρ (fun _ => 1/2) (fun _ => 1/2) (cSample w.1 w.2) *
          (subsetSign S w.1 * subsetSign T w.2)) =
        U (restrictTypedState S T (initT n 2 2)) := by
  let π : Fin 2 → ℝ := fun _ => 1/2
  have hπ : ∑ i, π i = 1 := by norm_num [π, Fin.sum_univ_two]
  have h : Adm a b ρ π π :=
    ⟨ha.le,hb.le,hρ,fun _ => by norm_num [π],fun _ => by norm_num [π],hπ,hπ⟩
  obtain ⟨U,hU,hK,hM⟩ := weighted_qProb_eq_restricted_terminal h ha hb S T
    (typedResolvedWeight S T)
  refine ⟨U,hU,hK,?_⟩
  rw [← hM]
  refine sum_congr rfl fun w _ => ?_
  have hS : (∏ i ∈ S, (restrictAssignment S (fun i => some (w.1 i)) i).elim 0 alleleSign) =
      subsetSign S w.1 := by
    unfold subsetSign
    exact prod_congr rfl fun i hi => by simp [restrictAssignment, hi]
  have hT : (∏ i ∈ T, (restrictAssignment T (fun i => some (w.2 i)) i).elim 0 alleleSign) =
      subsetSign T w.2 := by
    unfold subsetSign
    exact prod_congr rfl fun i hi => by simp [restrictAssignment, hi]
  simp only [typedResolvedWeight, typedSign, restrictTypedState, restrictState, image_empty,
    erase_empty, coverA_empty, coverB_empty, sdiff_empty, hS, hT, π]
  ring

end Rhone.Coalescent.BiallelicObservation
