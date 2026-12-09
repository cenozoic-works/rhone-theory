/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Pbwt.Basic

/-! # Stable prefix update invariants -/

@[expose] public section
namespace Rhone.Computation.Pbwt

/-- Source: durbin2014_pbwt, Section 2.1. -/
theorem updateOrder_perm (bit : Nat → Bool) (order : List Nat) :
    (updateOrder bit order).Perm order := by
  simpa [updateOrder] using List.filter_append_perm (fun sample => !bit sample) order

/-- Source: durbin2014_pbwt, Section 2.1. -/
theorem updateOrder_sorted (allele : Nat → Nat → Bool) (k : Nat) (order : List Nat)
    (h : order.Pairwise (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k))) :
    (updateOrder (fun sample => allele sample k) order).Pairwise
      (fun a b => lexLe (reversePrefix allele a (k+1)) (reversePrefix allele b (k+1))) := by
  unfold updateOrder
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem (p := h.filter (fun sample => !allele sample k))
    intro a b ha hb hab
    have ha' : allele a k = false := by
      have hn := (List.mem_filter.mp ha).2
      cases hh : allele a k <;> simp_all
    have hb' : allele b k = false := by
      have hn := (List.mem_filter.mp hb).2
      cases hh : allele b k <;> simp_all
    simpa [reversePrefix,lexLe,ha',hb'] using hab
  · apply List.Pairwise.imp_of_mem (p := h.filter (fun sample => allele sample k))
    intro a b ha hb hab
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    simpa [reversePrefix,lexLe,ha',hb'] using hab
  · intro a ha b hb
    have ha' : allele a k = false := by
      have hn := (List.mem_filter.mp ha).2
      cases hh : allele a k <;> simp_all
    have hb' := (List.mem_filter.mp hb).2
    simp [reversePrefix,lexLe,ha',hb']

theorem initial_sorted (allele : Nat → Nat → Bool) (initial : List Nat) :
    initial.Pairwise (fun a b => lexLe (reversePrefix allele a 0) (reversePrefix allele b 0)) := by
  apply List.pairwise_of_forall
  intro a b
  rfl

theorem orders_perm (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    (orders allele initial k).Perm initial := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (updateOrder_perm _ _).trans ih

theorem orders_sorted (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    (orders allele initial k).Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k)) := by
  induction k with
  | zero => exact initial_sorted allele initial
  | succ k ih => exact updateOrder_sorted allele k (orders allele initial k) ih

theorem matchStart_le (allele : Nat → Nat → Bool) (first second k : Nat) :
    matchStart allele first second k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [matchStart]
    split <;> omega

theorem matchStart_suffix (allele : Nat → Nat → Bool) (first second k : Nat) :
    ∀ j, matchStart allele first second k ≤ j → j < k →
      allele first j = allele second j := by
  induction k with
  | zero => intro j _ hj; omega
  | succ k ih =>
    intro j hl hj
    by_cases heq : allele first k = allele second k
    · simp [matchStart,heq] at hl
      by_cases hjk : j = k
      · simpa [hjk] using heq
      · exact ih j hl (by omega)
    · simp [matchStart,heq] at hl
      omega

theorem matchStart_previous_mismatch (allele : Nat → Nat → Bool)
    (first second k : Nat) (h : 0 < matchStart allele first second k) :
    allele first (matchStart allele first second k-1) ≠
      allele second (matchStart allele first second k-1) := by
  induction k with
  | zero => simp [matchStart] at h
  | succ k ih =>
    by_cases heq : allele first k = allele second k
    · simp [matchStart,heq] at h ⊢
      exact ih h
    · simp [matchStart,heq]

theorem scan_samples (bit : Nat → Bool) (rows : List Entry) (p q : Nat) :
    (scan bit rows p q).1.map Entry.sample =
      (rows.filter (fun entry => !bit entry.sample)).map Entry.sample ∧
    (scan bit rows p q).2.map Entry.sample =
      (rows.filter (fun entry => bit entry.sample)).map Entry.sample := by
  induction rows generalizing p q with
  | nil => simp [scan]
  | cons entry rest ih =>
    by_cases hb : bit entry.sample
    · obtain ⟨hz,ho⟩ := ih (max p entry.start) 0
      simp [scan,hb,hz,ho]
    · obtain ⟨hz,ho⟩ := ih 0 (max q entry.start)
      simp [scan,hb,hz,ho]

theorem update_samples (bit : Nat → Bool) (k : Nat) (rows : List Entry) :
    (update bit k rows).map Entry.sample = updateOrder bit (rows.map Entry.sample) := by
  obtain ⟨hz,ho⟩ := scan_samples bit rows (k+1) (k+1)
  simp only [update,List.map_append,hz,ho,updateOrder,List.filter_map]
  rfl

theorem update_prefix_sorted (allele : Nat → Nat → Bool) (k : Nat) (rows : List Entry)
    (h : (rows.map Entry.sample).Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k))) :
    ((update (fun sample => allele sample k) k rows).map Entry.sample).Pairwise
      (fun a b => lexLe (reversePrefix allele a (k+1)) (reversePrefix allele b (k+1))) := by
  rw [update_samples]
  exact updateOrder_sorted allele k (rows.map Entry.sample) h

end Rhone.Computation.Pbwt
