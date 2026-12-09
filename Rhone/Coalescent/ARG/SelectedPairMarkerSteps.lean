/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedPairClockRates

/-! # The aggregate selected-clock markers at a given physical event -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset
open scoped ENNReal

theorem sum_crossJoinMarker_coal (x y : GenomicProbe) (z w : AugmentedState)
    (hv : Valid z.1) (u v : Fin z.1.2.2.1) (huv : u.val < v.val)
    (hw : w.2.2 = .inr (.inl (u.val, v.val))) (A B : Finset ℕ)
    (hA : ∀ i ∈ A, ancestorCarried z.1 (x.val : ℝ) i)
    (hB : ∀ i ∈ B, ancestorCarried z.1 (y.val : ℝ) i) :
    let a := (z.1.2.2.2 u).1
    let b := (z.1.2.2.2 v).1
    (∑ p ∈ (A \ B) ×ˢ (B \ A), crossJoinMarker x y z w p.1 p.2) =
      if (a ∈ A \ B ∧ b ∈ B \ A) ∨ (b ∈ A \ B ∧ a ∈ B \ A) then 1 else 0 := by
  classical
  dsimp only
  let a := (z.1.2.2.2 u).1
  let b := (z.1.2.2.2 v).1
  let S := (A \ B) ×ˢ (B \ A)
  have hval (p : ℕ × ℕ) (hp : p ∈ S) :
      crossJoinMarker x y z w p.1 p.2 = if p = (a,b) ∨ p = (b,a) then 1 else 0 := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hiA,hiB⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjB,_⟩ := Finset.mem_sdiff.mp hj
    have hne : p.1 ≠ p.2 := fun he => hiB (he ▸ hjB)
    unfold crossJoinMarker
    rw [hw]
    have ht := ancestorStep_coal_cross_eq_iff z.1 x y hv u v huv (hA _ hiA) (hB _ hjB)
    simp only [hne, false_or] at ht
    have he : p = (a,b) ∨ p = (b,a) ↔
        (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) := by
      cases p
      simp
    simp only [ht, he, a, b]
  change (∑ p ∈ S, crossJoinMarker x y z w p.1 p.2) = _
  rw [Finset.sum_congr rfl hval]
  by_cases h₁ : (a,b) ∈ S
  · have h₂ : (b,a) ∉ S := by
      intro hh
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h₁).1).2
        (Finset.mem_sdiff.mp (Finset.mem_product.mp hh).2).1
    rw [ite_eq_left (Or.inl (Finset.mem_product.mp h₁)), Finset.sum_eq_single_of_mem _ h₁]
    · simp
    · intro p hp hn
      exact ite_eq_right (fun h => h.elim hn (fun he => h₂ (he ▸ hp)))
  · by_cases h₂ : (b,a) ∈ S
    · rw [ite_eq_left (Or.inr (Finset.mem_product.mp h₂)), Finset.sum_eq_single_of_mem _ h₂]
      · simp
      · intro p hp hn
        exact ite_eq_right (fun h => h.elim (fun he => h₁ (he ▸ hp)) hn)
    · rw [ite_eq_right (fun h => h.elim (fun h => h₁ (Finset.mem_product.mpr h))
        (fun h => h₂ (Finset.mem_product.mpr h)))]
      exact Finset.sum_eq_zero fun p hp => ite_eq_right (fun h =>
        h.elim (fun he => h₁ (he ▸ hp)) (fun he => h₂ (he ▸ hp)))

theorem sum_crossSeparateMarker_split (x y : GenomicProbe) (hxy : x < y)
    (z w : AugmentedState) (hv : Valid z.1) (u : Fin z.1.2.2.1) (c : ℝ)
    (hw : w.2.2 = .inr (.inr (u.val, c))) (A B : Finset ℕ)
    (hA : ∀ i ∈ A, ancestorCarried z.1 (x.val : ℝ) i)
    (hB : ∀ i ∈ B, ancestorCarried z.1 (y.val : ℝ) i) :
    (∑ i ∈ A ∩ B, crossSeparateMarker x y z w i) =
      if (z.1.2.2.2 u).1 ∈ A ∩ B ∧ (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ) then 1 else 0 := by
  classical
  let a := (z.1.2.2.2 u).1
  let gap := (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
  have hval (i : ℕ) (hi : i ∈ A ∩ B) :
      crossSeparateMarker x y z w i = if i = a ∧ gap then 1 else 0 := by
    obtain ⟨hiA,hiB⟩ := Finset.mem_inter.mp hi
    unfold crossSeparateMarker
    rw [hw]
    have he := ancestorStep_split_cross_eq_iff z.1 x y hxy hv u c (hA i hiA) (hB i hiB)
    by_cases hh : i = a ∧ gap
    · have hn : ¬ (ancestorStep z.1 (.inr (.inr (u.val, c))) x i =
          ancestorStep z.1 (.inr (.inr (u.val, c))) y i) := by
        intro hg
        rcases (he.mp hg).2 with hn | hn
        · exact hn hh.1
        · exact hn hh.2
      rw [ite_eq_right hn, ite_eq_left hh]
    · have hn : ancestorStep z.1 (.inr (.inr (u.val, c))) x i =
          ancestorStep z.1 (.inr (.inr (u.val, c))) y i := by
        apply he.mpr
        refine ⟨rfl, ?_⟩
        by_cases hi : i = a
        · exact Or.inr (fun h => hh ⟨hi,h⟩)
        · exact Or.inl hi
      rw [ite_eq_left hn, ite_eq_right hh]
  rw [Finset.sum_congr rfl hval]
  change (∑ i ∈ A ∩ B, if i = a ∧ gap then (1 : ℝ≥0∞) else 0) =
    if a ∈ A ∩ B ∧ gap then 1 else 0
  by_cases hg : gap
  · simp only [hg, and_true]
    simp [Finset.sum_ite_eq']
  · simp [hg]

end Rhone.Coalescent.IntervalProcess
