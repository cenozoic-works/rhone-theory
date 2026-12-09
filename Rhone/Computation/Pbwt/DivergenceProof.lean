/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Pbwt.Proof

/-! # Refinement of the published two-max divergence scan -/

@[expose] public section
namespace Rhone.Computation.Pbwt

theorem lexLe_refl (word : List Bool) : lexLe word word := by
  induction word with
  | nil => rfl
  | cons head tail ih => simpa [lexLe] using ih

theorem lexLe_trans {a b c : List Bool} (hab : lexLe a b) (hbc : lexLe b c) :
    lexLe a c := by
  induction a generalizing b c with
  | nil => rfl
  | cons a rest ih =>
    cases b with
    | nil => simp [lexLe] at hab
    | cons b tail =>
      cases c with
      | nil => simp [lexLe] at hbc
      | cons c last =>
        cases a <;> cases b <;> cases c <;> simp_all [lexLe]
        all_goals exact ih hab hbc

theorem matchStart_self (allele : Nat → Nat → Bool) (sample k : Nat) :
    matchStart allele sample sample k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [matchStart] using ih

theorem matchStart_minimal (allele : Nat → Nat → Bool) (first second k start : Nat)
    (h : ∀ j, start ≤ j → j < k → allele first j = allele second j) :
    matchStart allele first second k ≤ start := by
  by_cases hs : matchStart allele first second k ≤ start
  · exact hs
  · have hp : 0 < matchStart allele first second k := by omega
    have hb := matchStart_le allele first second k
    have hm := matchStart_previous_mismatch allele first second k hp
    exact False.elim (hm (h _ (by omega) (by omega)))

/-- Source: durbin2014_pbwt, Section 2.1. -/
theorem matchStart_between (allele : Nat → Nat → Bool) (first middle last k : Nat)
    (hab : lexLe (reversePrefix allele first k) (reversePrefix allele middle k))
    (hbc : lexLe (reversePrefix allele middle k) (reversePrefix allele last k)) :
    matchStart allele first last k =
      max (matchStart allele first middle k) (matchStart allele middle last k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have habound := matchStart_le allele first middle k
    have hbcbound := matchStart_le allele middle last k
    cases ha : allele first k <;> cases hb : allele middle k <;>
      cases hc : allele last k <;>
      simp_all [reversePrefix,lexLe,matchStart]
    all_goals omega

def Prior (allele : Nat → Nat → Bool) (k : Nat) (bit : Bool)
    (selected : Option Nat) (previous : Nat) : Prop :=
  match selected with
  | none => True
  | some sample => allele sample k = bit ∧
      lexLe (reversePrefix allele sample k) (reversePrefix allele previous k)

theorem prior_advance {allele : Nat → Nat → Bool} {k : Nat} {bit : Bool}
    {selected : Option Nat} {previous current : Nat}
    (h : Prior allele k bit selected previous)
    (hnext : lexLe (reversePrefix allele previous k) (reversePrefix allele current k)) :
    Prior allele k bit selected current := by
  cases selected with
  | none => trivial
  | some sample => exact ⟨h.1,lexLe_trans h.2 hnext⟩

theorem accumulator_step {allele : Nat → Nat → Bool} {k : Nat} {bit : Bool}
    {selected : Option Nat} {previous current : Nat}
    (h : Prior allele k bit selected previous)
    (hnext : lexLe (reversePrefix allele previous k) (reversePrefix allele current k)) :
    max (accumulator allele k selected previous) (matchStart allele previous current k) =
      accumulator allele k selected current := by
  cases selected with
  | none =>
    have hb := matchStart_le allele previous current k
    simp only [accumulator]
    omega
  | some sample =>
    exact (matchStart_between allele sample previous current k h.2 hnext).symm

theorem accumulator_emit {allele : Nat → Nat → Bool} {k : Nat} {bit : Bool}
    {selected : Option Nat} {current : Nat} (h : Prior allele k bit selected current)
    (hbit : allele current k = bit) :
    accumulator allele k selected current = rowStart allele (k+1) selected current := by
  cases selected with
  | none => rfl
  | some sample => simp [accumulator,rowStart,matchStart,h.1,hbit]

theorem scan_refines {allele : Nat → Nat → Bool} (k : Nat) (order : List Nat)
    (previous : Nat) (zero one : Option Nat)
    (hsorted : (previous::order).Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k)))
    (hzero : Prior allele k false zero previous)
    (hone : Prior allele k true one previous) :
    scan (fun sample => allele sample k) (annotate allele k (some previous) order)
      (accumulator allele k zero previous) (accumulator allele k one previous) =
      (annotate allele (k+1) zero (order.filter (fun sample => !allele sample k)),
       annotate allele (k+1) one (order.filter (fun sample => allele sample k))) := by
  induction order generalizing previous zero one with
  | nil => rfl
  | cons current rest ih =>
    have hnext := (List.pairwise_cons.mp hsorted).1 current (by simp)
    have htail := hsorted.of_cons
    have hzero' := prior_advance hzero hnext
    have hone' := prior_advance hone hnext
    have hzstep := accumulator_step hzero hnext
    have hostep := accumulator_step hone hnext
    have hself : accumulator allele k (some current) current = 0 :=
      matchStart_self allele current k
    by_cases hbit : allele current k
    · have hrec := ih current zero (some current) htail hzero'
        ⟨hbit,lexLe_refl _⟩
      rw [hself] at hrec
      have hemit := accumulator_emit hone' hbit
      simp only [annotate,rowStart,scan,List.filter_cons,hbit,Bool.not_true,
        ite_true] at *
      rw [hzstep,hostep,hrec]
      simp [hemit]
    · have hfalse : allele current k = false := by
        cases hb : allele current k <;> simp_all
      have hrec := ih current (some current) one htail ⟨hfalse,lexLe_refl _⟩ hone'
      rw [hself] at hrec
      have hemit := accumulator_emit hzero' hfalse
      simp only [annotate,rowStart,scan,List.filter_cons,hfalse,Bool.not_false,
        ite_true] at *
      rw [hzstep,hostep,hrec]
      simp [hemit]

theorem scan_initial_refines (allele : Nat → Nat → Bool) (k : Nat) (order : List Nat)
    (hsorted : order.Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k))) :
    scan (fun sample => allele sample k) (annotate allele k none order) (k+1) (k+1) =
      (annotate allele (k+1) none (order.filter (fun sample => !allele sample k)),
       annotate allele (k+1) none (order.filter (fun sample => allele sample k))) := by
  cases order with
  | nil => rfl
  | cons current rest =>
    have hself : accumulator allele k (some current) current = 0 :=
      matchStart_self allele current k
    by_cases hbit : allele current k
    · have hrec := scan_refines k rest current none (some current) hsorted trivial
        ⟨hbit,lexLe_refl _⟩
      rw [hself] at hrec
      simp only [accumulator] at hrec
      simp only [annotate,rowStart,scan,List.filter_cons,hbit,Bool.not_true,
        ite_true]
      rw [Nat.max_eq_left (Nat.le_succ k),hrec]
      rfl
    · have hfalse : allele current k = false := by
        cases hb : allele current k <;> simp_all
      have hrec := scan_refines k rest current (some current) none hsorted
        ⟨hfalse,lexLe_refl _⟩ trivial
      rw [hself] at hrec
      simp only [accumulator] at hrec
      simp only [annotate,rowStart,scan,List.filter_cons,hfalse,Bool.not_false,
        ite_true]
      rw [Nat.max_eq_left (Nat.le_succ k),hrec]
      rfl

theorem annotate_groups (allele : Nat → Nat → Bool) (k : Nat) (zero one : List Nat)
    (previous : Option Nat)
    (hprevious : ∀ sample, previous = some sample → allele sample k = false)
    (hzero : ∀ sample ∈ zero, allele sample k = false)
    (hone : ∀ sample ∈ one, allele sample k = true) :
    annotate allele (k+1) previous zero ++ annotate allele (k+1) none one =
      annotate allele (k+1) previous (zero++one) := by
  induction zero generalizing previous with
  | nil =>
    cases one with
    | nil => rfl
    | cons current rest =>
      cases previous with
      | none => rfl
      | some sample =>
        have hp := hprevious sample rfl
        have hc := hone current (by simp)
        simp [annotate,rowStart,matchStart,hp,hc]
  | cons current rest ih =>
    have hc := hzero current (by simp)
    have ht : ∀ sample ∈ rest, allele sample k = false := by
      intro sample hs
      exact hzero sample (by simp [hs])
    simp only [annotate,List.cons_append]
    congr 1
    apply ih (some current)
    · intro sample hs
      cases Option.some.inj hs
      exact hc
    · exact ht

theorem update_refines (allele : Nat → Nat → Bool) (k : Nat) (order : List Nat)
    (hsorted : order.Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k))) :
    update (fun sample => allele sample k) k (annotate allele k none order) =
      annotate allele (k+1) none (updateOrder (fun sample => allele sample k) order) := by
  unfold update
  rw [scan_initial_refines allele k order hsorted]
  apply annotate_groups
  · intro sample hs
    contradiction
  · intro sample hs
    have hn := (List.mem_filter.mp hs).2
    cases hb : allele sample k <;> simp_all
  · intro sample hs
    exact (List.mem_filter.mp hs).2

theorem annotate_samples (allele : Nat → Nat → Bool) (k : Nat)
    (previous : Option Nat) (order : List Nat) :
    (annotate allele k previous order).map Entry.sample = order := by
  induction order generalizing previous with
  | nil => rfl
  | cons current rest ih => simp [annotate,ih]

theorem annotate_zero (allele : Nat → Nat → Bool) (previous : Option Nat)
    (order : List Nat) :
    annotate allele 0 previous order = order.map (fun sample => Entry.mk sample 0) := by
  induction order generalizing previous with
  | nil => rfl
  | cons current rest ih =>
    cases previous <;> simp [annotate,rowStart,matchStart,ih]

theorem states_refines (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    states allele initial k = annotate allele k none (orders allele initial k) := by
  induction k with
  | zero => exact (annotate_zero allele none initial).symm
  | succ k ih =>
    simp only [states,ih]
    exact update_refines allele k (orders allele initial k) (orders_sorted allele initial k)

theorem states_valid (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    ValidState allele initial k (states allele initial k) := by
  have hsamples : (states allele initial k).map Entry.sample = orders allele initial k := by
    rw [states_refines,annotate_samples]
  refine ⟨?_,?_,?_⟩
  · rw [hsamples]
    exact orders_perm allele initial k
  · rw [hsamples]
    exact orders_sorted allele initial k
  · rw [hsamples]
    exact states_refines allele initial k

end Rhone.Computation.Pbwt
