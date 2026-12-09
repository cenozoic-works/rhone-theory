/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocusGenealogy.SelectedLabels
public import Rhone.Coalescent.TypedSampling.SelectedTypedLabels
public import Rhone.Coalescent.TypedAncestralChain.OneStepLaw

/-! # Reindexing the finite typed generator by selected carriers -/

@[expose] public section

namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy

variable {n : ℕ}
variable {A B : Finset (Fin n)} {L : Finset (Lin n)}

private theorem restrictState_eq_image_filter :
    restrictState A B L =
      (L.filter (fun p => restrictLin A B p ≠ (∅, ∅))).image (restrictLin A B) := by
  ext u
  simp only [mem_restrictState, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hv, p, hp, rfl⟩
    exact ⟨p, ⟨hp, hv⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hv⟩, rfl⟩
    exact ⟨hv, p, hp, rfl⟩

private theorem sum_restrictState (h : WF L) (g : Lin n → ℝ) :
    (∑ p ∈ restrictState A B L, g p) =
      ∑ p ∈ L, if restrictLin A B p = (∅, ∅) then 0 else g (restrictLin A B p) := by
  have hi : Set.InjOn (restrictLin A B)
      (↑(L.filter (fun p => restrictLin A B p ≠ (∅, ∅))) : Set (Lin n)) := by
    intro p hp q hq he
    exact restrictLin_injOn h (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hp).2 he
  rw [restrictState_eq_image_filter, Finset.sum_image hi, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : restrictLin A B p = (∅, ∅) <;> simp [he]

theorem sum_restrictState_coal (h : WF L) (G : Finset (Lin n) → ℝ) :
    (∑ p ∈ L, ∑ q ∈ L.erase p,
      (G (restrictState A B (coalL L p q)) - G (restrictState A B L))) =
    ∑ p ∈ restrictState A B L, ∑ q ∈ (restrictState A B L).erase p,
      (G (coalL (restrictState A B L) p q) - G (restrictState A B L)) := by
  rw [sum_restrictState h]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hv : restrictLin A B p = (∅, ∅)
  · rw [ite_eq_left hv]
    apply Finset.sum_eq_zero
    intro q hq
    rw [restrictState_coal h A B hp (Finset.mem_of_mem_erase hq)
      (Ne.symm (Finset.ne_of_mem_erase hq)), ite_eq_left (Or.inl hv), sub_self]
  · rw [ite_eq_right hv, ← restrictState_erase h A B hp, sum_restrictState (h.erase p)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [restrictState_coal h A B hp (Finset.mem_of_mem_erase hq)
      (Ne.symm (Finset.ne_of_mem_erase hq))]
    by_cases hqv : restrictLin A B q = (∅, ∅)
    · simp [hv, hqv]
    · simp [hv, hqv]

theorem sum_restrictState_rec (h : WF L) (G : Finset (Lin n) → ℝ) :
    (∑ p ∈ carC L, (G (restrictState A B (recL L p)) - G (restrictState A B L))) =
    ∑ p ∈ carC (restrictState A B L),
      (G (recL (restrictState A B L) p) - G (restrictState A B L)) := by
  unfold carC
  rw [Finset.sum_filter, Finset.sum_filter, sum_restrictState h]
  apply Finset.sum_congr rfl
  intro p hp
  rw [restrictState_rec h A B hp]
  by_cases ha : (restrictLin A B p).1 = ∅ <;>
    by_cases hb : (restrictLin A B p).2 = ∅
  · have hv : restrictLin A B p = (∅, ∅) := Prod.ext ha hb
    simp [hv]
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun he => hb (congrArg Prod.snd he)
    simp [ha, hb, hv]
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun he => ha (congrArg Prod.fst he)
    simp [ha, hb, hv]
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun he => ha (congrArg Prod.fst he)
    have hpA : p.1.Nonempty := (Finset.nonempty_iff_ne_empty.mpr ha).mono
      Finset.inter_subset_left
    have hpB : p.2.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hb).mono
      Finset.inter_subset_left
    simp [ha, hb, hv, hpA, hpB]

variable {KA KB : ℕ}

private theorem sum_restrictState_mutA (s : TSt n KA KB) (h : WF s.1)
    (G : TSt n KA KB → ℝ) (π : Fin KA → ℝ) :
    (∑ p ∈ carA s.1, ∑ a, π a *
      (G (restrictTypedState A B (mutAL s.1 p, setT s.2.1 p.1 a, s.2.2)) -
        G (restrictTypedState A B s))) =
    ∑ p ∈ carA (restrictState A B s.1), ∑ a, π a *
      (G (mutAL (restrictState A B s.1) p, setT (restrictAssignment A s.2.1) p.1 a,
        restrictAssignment B s.2.2) - G (restrictTypedState A B s)) := by
  unfold carA
  rw [Finset.sum_filter, Finset.sum_filter, sum_restrictState h]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ha : (restrictLin A B p).1 = ∅
  · have hz : (∑ a, π a *
        (G (restrictTypedState A B (mutAL s.1 p, setT s.2.1 p.1 a, s.2.2)) -
          G (restrictTypedState A B s))) = 0 := by
      simp [restrictTypedState_mutA A B s h hp, ha]
    simp [ha, hz]
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun he => ha (congrArg Prod.fst he)
    have hpA : p.1.Nonempty := (Finset.nonempty_iff_ne_empty.mpr ha).mono
      Finset.inter_subset_left
    simp [restrictTypedState_mutA A B s h hp, ha, hv, hpA]

private theorem sum_restrictState_mutB (s : TSt n KA KB) (h : WF s.1)
    (G : TSt n KA KB → ℝ) (π : Fin KB → ℝ) :
    (∑ p ∈ carB s.1, ∑ b, π b *
      (G (restrictTypedState A B (mutBL s.1 p, s.2.1, setT s.2.2 p.2 b)) -
        G (restrictTypedState A B s))) =
    ∑ p ∈ carB (restrictState A B s.1), ∑ b, π b *
      (G (mutBL (restrictState A B s.1) p, restrictAssignment A s.2.1,
        setT (restrictAssignment B s.2.2) p.2 b) - G (restrictTypedState A B s)) := by
  unfold carB
  rw [Finset.sum_filter, Finset.sum_filter, sum_restrictState h]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hb : (restrictLin A B p).2 = ∅
  · have hz : (∑ b, π b *
        (G (restrictTypedState A B (mutBL s.1 p, s.2.1, setT s.2.2 p.2 b)) -
          G (restrictTypedState A B s))) = 0 := by
      simp [restrictTypedState_mutB A B s h hp, hb]
    simp [hb, hz]
  · have hv : restrictLin A B p ≠ (∅, ∅) := fun he => hb (congrArg Prod.snd he)
    have hpB : p.2.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hb).mono
      Finset.inter_subset_left
    simp [restrictTypedState_mutB A B s h hp, hb, hv, hpB]

theorem centered_stepT_restrictTypedState (A B : Finset (Fin n))
    (s : TSt n KA KB) (h : WF s.1) (G : TSt n KA KB → ℝ) (θA θB ρ : ℝ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) :
    stepT θA θB ρ πA πB (fun t =>
      G (restrictTypedState A B t) - G (restrictTypedState A B s)) s =
    stepT θA θB ρ πA πB (fun t => G t - G (restrictTypedState A B s))
      (restrictTypedState A B s) := by
  have hcoal := sum_restrictState_coal (A := A) (B := B) h
    (fun L => G (L, restrictAssignment A s.2.1, restrictAssignment B s.2.2))
  have hrec := sum_restrictState_rec (A := A) (B := B) h
    (fun L => G (L, restrictAssignment A s.2.1, restrictAssignment B s.2.2))
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) hcoal (congrArg (θA * ·) (sum_restrictState_mutA s h G πA)))
      (congrArg (θB * ·) (sum_restrictState_mutB s h G πB)))
    (congrArg (ρ * ·) hrec)

end Rhone.Coalescent.TypedAncestralChain
