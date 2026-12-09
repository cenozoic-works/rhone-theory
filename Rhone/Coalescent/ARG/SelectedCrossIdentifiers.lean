/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.SampledPair

/-! # Equality of selected ancestral identifiers across probes -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

theorem ancestorStep_coal_cross_eq_iff (s : State) (x y : GenomicProbe)
    (hv : Valid s) (i j : Fin s.2.2.1) (hij : i.val < j.val) {a b : ℕ}
    (ha : ancestorCarried s (x.val : ℝ) a)
    (hb : ancestorCarried s (y.val : ℝ) b) :
    ancestorStep s (.inr (.inl (i.val, j.val))) x a =
      ancestorStep s (.inr (.inl (i.val, j.val))) y b ↔
    a = b ∨
      (a = (s.2.2.2 i).1 ∧ b = (s.2.2.2 j).1) ∨
      (a = (s.2.2.2 j).1 ∧ b = (s.2.2.2 i).1) := by
  by_cases hab : a = b
  · subst b
    rw [ancestorStep_coal _ _ _ _ hij, ancestorStep_coal _ _ _ _ hij]
    simp
  rw [ancestorStep_coal _ _ _ _ hij, ancestorStep_coal _ _ _ _ hij]
  obtain ⟨ka, hka, -⟩ := ha
  obtain ⟨kb, hkb, -⟩ := hb
  have hla := hv.2.2.1 ka
  have hlb := hv.2.2.1 kb
  simp only [hab, false_or]
  split_ifs with h1 h2 h2
  · constructor
    · intro _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hab (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact (hab (h1.trans h2.symm)).elim
    · simp
  · simp only [iff_false_intro (show s.2.1 ≠ b by omega), false_iff]
    exact fun h => h2 (h.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.2))
  · simp only [iff_false_intro (show a ≠ s.2.1 by omega), false_iff]
    exact fun h => h1 (h.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.1))
  · simp only [iff_false_intro hab, false_iff]
    exact fun h => h1 (h.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.1))

theorem ancestorStep_split_cross_eq_iff (s : State) (x y : GenomicProbe)
    (hxy : x < y) (hv : Valid s) (i : Fin s.2.2.1) (c : ℝ) {a b : ℕ}
    (ha : ancestorCarried s (x.val : ℝ) a)
    (hb : ancestorCarried s (y.val : ℝ) b) :
    ancestorStep s (.inr (.inr (i.val, c))) x a =
      ancestorStep s (.inr (.inr (i.val, c))) y b ↔
    a = b ∧ (a ≠ (s.2.2.2 i).1 ∨ ¬ ((x.val : ℝ) < c ∧ c ≤ (y.val : ℝ))) := by
  rw [ancestorStep_split, ancestorStep_split]
  have hxy' : (x.val : ℝ) < (y.val : ℝ) := Rat.cast_lt.mpr hxy
  obtain ⟨ka, hka, -⟩ := ha
  obtain ⟨kb, hkb, -⟩ := hb
  have hla : a < s.2.1 := hka ▸ hv.2.2.1 ka
  have hlb : b < s.2.1 := hkb ▸ hv.2.2.1 kb
  by_cases ha' : a = (s.2.2.2 i).1 <;> by_cases hb' : b = (s.2.2.2 i).1
  · rw [ite_eq_left ha', ite_eq_left hb']
    have he : a = b := ha'.trans hb'.symm
    simp only [he, hb', true_and]
    split_ifs with hx hy hy
    · simp [hx, not_le.mpr hy]
    · simp [hx, le_of_not_gt hy]
    · exact False.elim (hx (hxy'.trans hy))
    · simp [hx]
  · rw [ite_eq_left ha', ite_eq_right hb']
    have hn : a ≠ b := fun he => hb' (he.symm.trans ha')
    simp only [hn, false_and, iff_false]
    split_ifs <;> omega
  · rw [ite_eq_right ha', ite_eq_left hb']
    have hn : a ≠ b := fun he => ha' (he.trans hb')
    simp only [hn, false_and, iff_false]
    split_ifs <;> omega
  · simp [ha', hb']

end Rhone.Coalescent.IntervalProcess
