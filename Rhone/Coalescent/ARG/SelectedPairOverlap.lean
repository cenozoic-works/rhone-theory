/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedCrossIdentifiers

/-! # Exact changes to the overlap of two visible carrier sets -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset

def selectedCarrierIds {m : ℕ} (a : Fin m → ℕ) : Finset ℕ := univ.image a

def selectedCrossMatches {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    Finset (Fin m × Fin n) := univ.filter fun p => a p.1 = b p.2

@[simp] theorem mem_selectedCrossMatches {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ)
    (p : Fin m × Fin n) : p ∈ selectedCrossMatches a b ↔ a p.1 = b p.2 := by
  simp [selectedCrossMatches]

theorem selectedCrossMatches_image_eq {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    (selectedCrossMatches a b).image (fun p => a p.1) =
      selectedCarrierIds a ∩ selectedCarrierIds b := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨j,k⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _,
        (mem_selectedCrossMatches a b (j,k)).mp hp |>.symm⟩⟩
  · intro hi
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(j,k), (mem_selectedCrossMatches a b (j,k)).mpr
      (hj.trans hk.symm), hj⟩

private theorem selectedCrossMatches_injOn {m n : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Set.InjOn (fun p => a p.1) (↑(selectedCrossMatches a b) : Set (Fin m × Fin n)) := by
  intro p hp q hq he
  have hs := (mem_selectedCrossMatches a b p).mp hp
  have ht := (mem_selectedCrossMatches a b q).mp hq
  exact Prod.ext (ha he) (hb (hs.symm.trans (he.trans ht)))

theorem selectedCrossMatches_card {m n : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (selectedCrossMatches a b).card = (selectedCarrierIds a ∩ selectedCarrierIds b).card := by
  rw [← selectedCrossMatches_image_eq,
    Finset.card_image_of_injOn (selectedCrossMatches_injOn ha hb)]

theorem selectedCrossMatches_split_eq_filter {m n : ℕ} (s : State) (x y : GenomicProbe)
    (hxy : x < y) (hv : Valid s) (u : Fin s.2.2.1) (c : ℝ)
    (a : Fin m → ℕ) (b : Fin n → ℕ)
    (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hb : ∀ j, ancestorCarried s (y.val : ℝ) (b j)) :
    selectedCrossMatches
        (fun i => ancestorStep s (.inr (.inr (u.val, c))) x (a i))
        (fun j => ancestorStep s (.inr (.inr (u.val, c))) y (b j)) =
      (selectedCrossMatches a b).filter
        (fun p => a p.1 ≠ (s.2.2.2 u).1 ∨ ¬ ((x.val : ℝ) < c ∧ c ≤ (y.val : ℝ))) := by
  ext p
  rw [mem_selectedCrossMatches, Finset.mem_filter, mem_selectedCrossMatches]
  exact ancestorStep_split_cross_eq_iff s x y hxy hv u c (ha p.1) (hb p.2)

theorem selectedCarrierIds_overlap_split {m n : ℕ} (s : State) (x y : GenomicProbe)
    (hxy : x < y) (hv : Valid s) (u : Fin s.2.2.1) (c : ℝ)
    (a : Fin m → ℕ) (b : Fin n → ℕ)
    (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hb : ∀ j, ancestorCarried s (y.val : ℝ) (b j))
    (hia : Function.Injective a) (hib : Function.Injective b) :
    let A := selectedCarrierIds a
    let B := selectedCarrierIds b
    let A' := selectedCarrierIds (fun i => ancestorStep s (.inr (.inr (u.val, c))) x (a i))
    let B' := selectedCarrierIds (fun j => ancestorStep s (.inr (.inr (u.val, c))) y (b j))
    (A' ∩ B').card = (A ∩ B).card -
      if (s.2.2.2 u).1 ∈ A ∩ B ∧ (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ) then 1 else 0 := by
  classical
  dsimp only
  have hia' : Function.Injective (fun i => ancestorStep s (.inr (.inr (u.val, c))) x (a i)) := by
    intro i j he
    by_contra hn
    exact ancestorStep_split_ne s x hv u c (ha i) (ha j) (hia.ne hn) he
  have hib' : Function.Injective (fun i => ancestorStep s (.inr (.inr (u.val, c))) y (b i)) := by
    intro i j he
    by_contra hn
    exact ancestorStep_split_ne s y hv u c (hb i) (hb j) (hib.ne hn) he
  rw [← selectedCrossMatches_card hia' hib', ← selectedCrossMatches_card hia hib,
    selectedCrossMatches_split_eq_filter s x y hxy hv u c a b ha hb]
  let v := (s.2.2.2 u).1
  change ((selectedCrossMatches a b).filter
    (fun p => a p.1 ≠ v ∨ ¬ ((x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)))).card = _
  by_cases hg : (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
  · by_cases hv' : v ∈ selectedCarrierIds a ∩ selectedCarrierIds b
    · have hh : v ∈ (selectedCrossMatches a b).image (fun p => a p.1) := by
        rwa [selectedCrossMatches_image_eq]
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hh
      have hf : (selectedCrossMatches a b).filter
          (fun q => a q.1 ≠ v ∨ ¬ ((x.val : ℝ) < c ∧ c ≤ (y.val : ℝ))) =
          (selectedCrossMatches a b).erase p := by
        ext q
        rw [Finset.mem_filter, Finset.mem_erase]
        simp only [hg.1, hg.2, true_and, not_true_eq_false, or_false]
        constructor
        · rintro ⟨hq, hne⟩
          exact ⟨fun heq => hne (heq ▸ he), hq⟩
        · rintro ⟨hne, hq⟩
          exact ⟨hq, fun h => hne (selectedCrossMatches_injOn hia hib hq hp (h.trans he.symm))⟩
      rw [hf, Finset.card_erase_of_mem hp]
      rw [ite_eq_left ⟨hv', hg⟩]
    · have hf : (selectedCrossMatches a b).filter
          (fun p => a p.1 ≠ v ∨ ¬ ((x.val : ℝ) < c ∧ c ≤ (y.val : ℝ))) =
          selectedCrossMatches a b := by
        apply Finset.filter_true_of_mem
        intro p hp
        refine Or.inl fun he => hv' ?_
        rw [← selectedCrossMatches_image_eq]
        exact Finset.mem_image.mpr ⟨p,hp,he⟩
      rw [hf, ite_eq_right (fun h => hv' h.1), Nat.sub_zero]
  · have hf : (selectedCrossMatches a b).filter
        (fun p => a p.1 ≠ v ∨ ¬ ((x.val : ℝ) < c ∧ c ≤ (y.val : ℝ))) =
        selectedCrossMatches a b :=
      Finset.filter_true_of_mem fun _ _ => Or.inr hg
    rw [hf, ite_eq_right (fun h => hg h.2), Nat.sub_zero]

theorem selectedCarrierIds_overlap_coal {m n : ℕ} (s : State) (x y : GenomicProbe)
    (hv : Valid s) (u v : Fin s.2.2.1) (huv : u.val < v.val)
    (a : Fin m → ℕ) (b : Fin n → ℕ)
    (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hb : ∀ j, ancestorCarried s (y.val : ℝ) (b j))
    (hia : Function.Injective a) (hib : Function.Injective b)
    (hia' : Function.Injective (fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i)))
    (hib' : Function.Injective (fun j => ancestorStep s (.inr (.inl (u.val, v.val))) y (b j))) :
    let A := selectedCarrierIds a
    let B := selectedCarrierIds b
    let A' := selectedCarrierIds (fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i))
    let B' := selectedCarrierIds (fun j => ancestorStep s (.inr (.inl (u.val, v.val))) y (b j))
    let d := (s.2.2.2 u).1
    let e := (s.2.2.2 v).1
    (A' ∩ B').card = (A ∩ B).card +
      if (d ∈ A ∧ e ∈ B) ∨ (e ∈ A ∧ d ∈ B) then 1 else 0 := by
  classical
  dsimp only
  rw [← selectedCrossMatches_card hia' hib', ← selectedCrossMatches_card hia hib]
  let d := (s.2.2.2 u).1
  let e := (s.2.2.2 v).1
  have hde : d ≠ e := by
    intro he
    have hfin : u = v := hv.2.2.2 he
    exact (ne_of_lt huv) (congrArg Fin.val hfin)
  let X : Finset (Fin m × Fin n) :=
    univ.filter fun p => (a p.1 = d ∧ b p.2 = e) ∨ (a p.1 = e ∧ b p.2 = d)
  have hX (p : Fin m × Fin n) :
      p ∈ X ↔ (a p.1 = d ∧ b p.2 = e) ∨ (a p.1 = e ∧ b p.2 = d) := by simp [X]
  have heq : selectedCrossMatches
      (fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i))
      (fun j => ancestorStep s (.inr (.inl (u.val, v.val))) y (b j)) =
      selectedCrossMatches a b ∪ X := by
    ext p
    rw [mem_selectedCrossMatches, Finset.mem_union, mem_selectedCrossMatches, hX]
    exact ancestorStep_coal_cross_eq_iff s x y hv u v huv (ha p.1) (hb p.2)
  have hD : Disjoint (selectedCrossMatches a b) X := by
    apply Finset.disjoint_left.mpr
    intro p hm hx
    have hh := (mem_selectedCrossMatches a b p).mp hm
    rcases (hX p).mp hx with ⟨hd,he⟩ | ⟨he,hd⟩
    · exact hde (hd.symm.trans (hh.trans he))
    · exact hde (hd.symm.trans (hh.symm.trans he))
  have hsingle : X.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    have hpost (r : Fin m × Fin n) (hr : r ∈ X) :
        ancestorStep s (.inr (.inl (u.val, v.val))) x (a r.1) = s.2.1 ∧
        ancestorStep s (.inr (.inl (u.val, v.val))) y (b r.2) = s.2.1 := by
      rw [ancestorStep_coal _ _ _ _ huv, ancestorStep_coal _ _ _ _ huv]
      rcases (hX r).mp hr with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · rw [ite_eq_left (Or.inl hl), ite_eq_left (Or.inr hr)]
        exact ⟨rfl,rfl⟩
      · rw [ite_eq_left (Or.inr hl), ite_eq_left (Or.inl hr)]
        exact ⟨rfl,rfl⟩
    obtain ⟨hpA,hpB⟩ := hpost p hp
    obtain ⟨hqA,hqB⟩ := hpost q hq
    exact Prod.ext (hia' (hpA.trans hqA.symm)) (hib' (hpB.trans hqB.symm))
  have hex : X.Nonempty ↔ (d ∈ selectedCarrierIds a ∧ e ∈ selectedCarrierIds b) ∨
      (e ∈ selectedCarrierIds a ∧ d ∈ selectedCarrierIds b) := by
    constructor
    · rintro ⟨⟨i,j⟩, hij⟩
      rcases (hX (i,j)).mp hij with h | h
      · exact Or.inl ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.1⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.2⟩⟩
      · exact Or.inr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.1⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.2⟩⟩
    · rintro (⟨hA,hB⟩ | ⟨hA,hB⟩)
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hA
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hB
        exact ⟨(i,j), (hX (i,j)).mpr (Or.inl ⟨hi,hj⟩)⟩
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hA
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hB
        exact ⟨(i,j), (hX (i,j)).mpr (Or.inr ⟨hi,hj⟩)⟩
  rw [heq, Finset.card_union_of_disjoint hD]
  change _ = (selectedCrossMatches a b).card + if
    (d ∈ selectedCarrierIds a ∧ e ∈ selectedCarrierIds b) ∨
    (e ∈ selectedCarrierIds a ∧ d ∈ selectedCarrierIds b) then 1 else 0
  by_cases h : X.Nonempty
  · have hp := Finset.card_pos.mpr h
    have hc : X.card = 1 := by omega
    rw [ite_eq_left (hex.mp h), hc]
  · have hz := Finset.not_nonempty_iff_eq_empty.mp h
    rw [ite_eq_right (fun ht => h (hex.mpr ht)), hz, Finset.card_empty]

theorem selectedCarrierIds_coal_injective_iff {m : ℕ} (s : State) (x : GenomicProbe)
    (hv : Valid s) (u v : Fin s.2.2.1) (huv : u.val < v.val)
    (a : Fin m → ℕ) (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hia : Function.Injective a) :
    Function.Injective (fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i)) ↔
      ¬ ((s.2.2.2 u).1 ∈ selectedCarrierIds a ∧ (s.2.2.2 v).1 ∈ selectedCarrierIds a) := by
  constructor
  · rintro hinj ⟨hu,hv'⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv'
    have he := (ancestorStep_coal_cross_eq_iff s x x hv u v huv (ha i) (ha j)).mpr
      (Or.inr (Or.inl ⟨hi,hj⟩))
    have hidx : i = j := hinj he
    have heq : u = v := hv.2.2.2 (hi.symm.trans ((congrArg a hidx).trans hj))
    exact (ne_of_lt huv) (congrArg Fin.val heq)
  · intro hnot i j he
    rcases (ancestorStep_coal_cross_eq_iff s x x hv u v huv (ha i) (ha j)).mp he with
      heq | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact hia heq
    · exact (hnot ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩⟩).elim
    · exact (hnot ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩⟩).elim

theorem selectedCarrierIds_overlap_coal_cross_only {m n : ℕ} (s : State) (x y : GenomicProbe)
    (hv : Valid s) (u v : Fin s.2.2.1) (huv : u.val < v.val)
    (a : Fin m → ℕ) (b : Fin n → ℕ)
    (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hb : ∀ j, ancestorCarried s (y.val : ℝ) (b j))
    (hia : Function.Injective a) (hib : Function.Injective b)
    (hia' : Function.Injective (fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i)))
    (hib' : Function.Injective (fun j => ancestorStep s (.inr (.inl (u.val, v.val))) y (b j))) :
    let A := selectedCarrierIds a
    let B := selectedCarrierIds b
    let A' := selectedCarrierIds (fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i))
    let B' := selectedCarrierIds (fun j => ancestorStep s (.inr (.inl (u.val, v.val))) y (b j))
    let d := (s.2.2.2 u).1
    let e := (s.2.2.2 v).1
    (A' ∩ B').card = (A ∩ B).card +
      if (d ∈ A \ B ∧ e ∈ B \ A) ∨ (e ∈ A \ B ∧ d ∈ B \ A) then 1 else 0 := by
  classical
  dsimp only
  have hA := (selectedCarrierIds_coal_injective_iff s x hv u v huv a ha hia).mp hia'
  have hB := (selectedCarrierIds_coal_injective_iff s y hv u v huv b hb hib).mp hib'
  have h := selectedCarrierIds_overlap_coal s x y hv u v huv a b ha hb hia hib hia' hib'
  simp only [Finset.mem_sdiff]
  have hiff :
      ((s.2.2.2 u).1 ∈ selectedCarrierIds a ∧ (s.2.2.2 v).1 ∈ selectedCarrierIds b) ∨
        ((s.2.2.2 v).1 ∈ selectedCarrierIds a ∧ (s.2.2.2 u).1 ∈ selectedCarrierIds b) ↔
      (((s.2.2.2 u).1 ∈ selectedCarrierIds a ∧ (s.2.2.2 u).1 ∉ selectedCarrierIds b) ∧
        (s.2.2.2 v).1 ∈ selectedCarrierIds b ∧ (s.2.2.2 v).1 ∉ selectedCarrierIds a) ∨
      (((s.2.2.2 v).1 ∈ selectedCarrierIds a ∧ (s.2.2.2 v).1 ∉ selectedCarrierIds b) ∧
        (s.2.2.2 u).1 ∈ selectedCarrierIds b ∧ (s.2.2.2 u).1 ∉ selectedCarrierIds a) := by
    tauto
  simpa only [hiff] using h

end Rhone.Coalescent.IntervalProcess
