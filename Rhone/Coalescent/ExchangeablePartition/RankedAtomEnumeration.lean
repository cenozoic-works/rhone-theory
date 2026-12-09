/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-! # Decreasing enumeration of summable positive atom masses -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Set Function Filter
open scoped ENNReal

theorem exists_antitone_weight_embedding {α : Type*} [Countable α]
    (w : α → ℝ≥0∞) (hw : ∀ a, 0 < w a) (hsum : ∑' a, w a ≠ ∞) :
    ∃ c : α ↪ ℕ,
      (∀ a m, m < c a → ∃ b, c b = m) ∧
      Antitone (fun n => ∑' a, if c a = n then w a else 0) := by
  classical
  obtain ⟨code, hcode⟩ := exists_injective_nat α
  let r : α → α → Prop := fun a b =>
    w b < w a ∨ (w b = w a ∧ code a < code b)
  have hirr (a : α) : ¬ r a a := by simp [r]
  have htrans {a b c : α} (hab : r a b) (hbc : r b c) : r a c := by
    rcases hab with hab | ⟨hab, habc⟩ <;> rcases hbc with hbc | ⟨hbc, hbcc⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hbc.trans hab, habc.trans hbcc⟩
  have htotal (a b : α) (hab : a ≠ b) : r a b ∨ r b a := by
    rcases lt_trichotomy (w b) (w a) with h | h | h
    · exact Or.inl (Or.inl h)
    · have hc : code a ≠ code b := fun he => hab (hcode he)
      rcases lt_or_gt_of_ne hc with hc | hc
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hc⟩)
    · exact Or.inr (Or.inl h)
  have hfinite (a : α) : {b | r b a}.Finite := by
    apply (ENNReal.finite_const_le_of_tsum_ne_top hsum (hw a).ne').subset
    intro b hb
    rcases hb with hb | ⟨hb, _⟩
    · exact hb.le
    · exact hb.le
  let rank : α → ℕ := fun a => {b | r b a}.ncard
  have hranklt {a b : α} (hab : r a b) : rank a < rank b := by
    apply Set.ncard_lt_ncard (ht := hfinite b)
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      exact htrans hc hab
    · intro heq
      have haa : a ∈ {b | r b a} := by
        rw [heq]
        exact hab
      exact hirr a haa
  have hrankinj : Function.Injective rank := by
    intro a b hab
    by_contra hne
    rcases htotal a b hne with h | h
    · have := hranklt h
      omega
    · have := hranklt h
      omega
  have hweight {a b : α} (hab : rank a ≤ rank b) : w b ≤ w a := by
    by_contra h
    have := hranklt (show r b a from Or.inl (lt_of_not_ge h))
    omega
  have hinitial (a : α) (m : ℕ) (hm : m < rank a) : ∃ b, rank b = m := by
    let A := (hfinite a).toFinset
    have hsub : A.image rank ⊆ Finset.range (rank a) := by
      intro n hn
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hranklt ((hfinite a).mem_toFinset.mp hb))
    have hcard : (A.image rank).card = rank a := by
      rw [Finset.card_image_of_injective A hrankinj]
      exact (Set.ncard_eq_toFinset_card _ (hfinite a)).symm
    have heq : A.image rank = Finset.range (rank a) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])
    have hm' : m ∈ A.image rank := by rw [heq]; exact Finset.mem_range.mpr hm
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm'
    exact ⟨b, hb⟩
  let c : α ↪ ℕ := ⟨rank, hrankinj⟩
  refine ⟨c, hinitial, ?_⟩
  let f : ℕ → ℝ≥0∞ := fun n => ∑' a, if c a = n then w a else 0
  have hval (a : α) : f (c a) = w a := by
    simp only [f, c.injective.eq_iff]
    simp
  intro m n hmn
  change f n ≤ f m
  by_cases hn : ∃ b, c b = n
  · obtain ⟨b, rfl⟩ := hn
    by_cases hm : m = c b
    · rw [hm]
    · have hlt : m < rank b := lt_of_le_of_ne hmn hm
      obtain ⟨a, ha⟩ := hinitial b m hlt
      change c a = m at ha
      rw [← ha, hval, hval]
      exact hweight (by change c a ≤ c b; omega)
  · have hz : f n = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro a
      exact ite_eq_right (fun ha => hn ⟨a, ha⟩)
    rw [hz]
    exact bot_le

theorem fiber_weight_tsum {α : Type*} (c : α → ℕ) (w : α → ℝ≥0∞) :
    (∑' n : ℕ, ∑' a, if c a = n then w a else 0) = ∑' a, w a := by
  rw [ENNReal.tsum_comm]
  simp

theorem exists_antitone_weight_enumeration {α : Type*} [Countable α]
    (w : α → ℝ≥0∞) (hw : ∀ a, 0 < w a) (hsum : ∑' a, w a ≠ ∞) :
    ∃ e : ℕ → Option α,
      (∀ a, ∃ n, e n = some a) ∧
      (∀ a m n, e m = some a → e n = some a → m = n) ∧
      (∀ m n, m ≤ n → e m = none → e n = none) ∧
      (∀ n a, e n = some a → 0 < w a) ∧
      Antitone (fun n => (e n).elim 0 w) ∧
      (∑' n, (e n).elim 0 w) = ∑' a, w a := by
  classical
  obtain ⟨c, hinitial, hanti⟩ := exists_antitone_weight_embedding w hw hsum
  let e := Function.partialInv c
  have hp : Function.IsPartialInv c e := c.injective.isPartialInv
  have hval (n : ℕ) : (e n).elim 0 w = ∑' a, if c a = n then w a else 0 := by
    cases he : e n with
    | none =>
      simp only [Option.elim_none]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro a
      exact ite_eq_right (fun ha => by
        have h := (hp a n).mpr ha
        rw [he] at h
        contradiction)
    | some a =>
      simp only [Option.elim_some]
      have ha := (hp a n).mp he
      rw [← ha]
      simp [c.injective.eq_iff]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨c a, hp.eq a⟩
  · intro a m n hm hn
    exact ((hp a m).mp hm).symm.trans ((hp a n).mp hn)
  · intro m n hmn hm
    cases hn : e n with
    | none => rfl
    | some a =>
      have ha : c a = n := (hp a n).mp hn
      by_cases heq : m = n
      · rw [← heq, hm] at hn
        contradiction
      · obtain ⟨b, hb⟩ := hinitial a m (by omega)
        have hh := (hp b m).mpr hb
        rw [hm] at hh
        contradiction
  · intro n a ha
    exact hw a
  · simpa only [hval] using hanti
  · simp_rw [hval]
    exact fiber_weight_tsum c w

theorem initial_embedding_lt_card {α : Type*} [Fintype α] (c : α ↪ ℕ)
    (hinit : ∀ a m, m < c a → ∃ b, c b = m) (a : α) : c a < Fintype.card α := by
  classical
  let A := Finset.univ.filter (fun b => c b < c a)
  have himage : A.image c = Finset.range (c a) := by
    ext m
    constructor
    · intro hm
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    · intro hm
      obtain ⟨b, hb⟩ := hinit a m (Finset.mem_range.mp hm)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, by rw [hb]; exact Finset.mem_range.mp hm⟩, hb⟩
  have hcard : A.card = c a := by
    rw [← Finset.card_image_of_injective A c.injective, himage, Finset.card_range]
  have hstrict : A ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have ha : a ∈ A := by rw [heq]; exact Finset.mem_univ a
    exact lt_irrefl (c a) (Finset.mem_filter.mp ha).2
  have hlt := Finset.card_lt_card hstrict
  simpa only [hcard, Finset.card_univ] using hlt

theorem initial_embedding_range_finite {α : Type*} [Fintype α] (c : α ↪ ℕ)
    (hinit : ∀ a m, m < c a → ∃ b, c b = m) :
    Finset.univ.image c = Finset.range (Fintype.card α) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (initial_embedding_lt_card c hinit a)
  · rw [Finset.card_image_of_injective Finset.univ c.injective,
      Finset.card_range, Finset.card_univ]

theorem initial_embedding_surjective_of_infinite {α : Type*} [Infinite α]
    (c : α ↪ ℕ) (hinit : ∀ a m, m < c a → ∃ b, c b = m) :
    Function.Surjective c := by
  intro n
  obtain ⟨m, ⟨a, rfl⟩, hlt⟩ :=
    (Set.infinite_range_of_injective c.injective).exists_gt n
  exact hinit a n hlt

end Rhone.Coalescent.ExchangeablePartition
