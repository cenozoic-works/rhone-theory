/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Geiringer.Marginal
public import Rhone.MarkovChain.Structured.StructuredHeterozygosity
public import Rhone.MarkovChain.WrightFisherMultialleleSubset
public import Mathlib.Tactic.Ring

/-! # A single marker in a structured linked Wright–Fisher generation -/

@[expose] public section

namespace Rhone.MarkovChain.StructuredLinkedHeterozygosity

open Finset Geiringer StructuredHeterozygosity

noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]

noncomputable def migrate (m : ℝ) (p q : (L → Bool) → ℝ) (h : L → Bool) : ℝ :=
  afterMigration m (p h) (q h)

noncomputable def marker (p : (L → Bool) → ℝ) (l : L) : ℝ :=
  marginal p {l} (fun _ => true)

theorem marker_recombination (ρ : Finset L → ℝ) (hρ : ∑ s, ρ s = 1)
    (p : (L → Bool) → ℝ) (hp : ∑ h, p h = 1) (l : L) :
    marker (recombination ρ p) l = marker p l := by
  unfold marker
  rw [marginal_recombination_split]
  have hemp : marginal p ∅ (fun _ => true) = 1 := by simpa [marginal] using hp
  have hterm (B : Finset L) :
      marginal p ({l} ∩ B) (fun _ => true) * marginal p ({l} \ B) (fun _ => true) =
        marginal p {l} (fun _ => true) := by
    by_cases hl : l ∈ B
    · have hs : ({l} : Finset L) \ B = ∅ := by
        ext x
        simp only [mem_sdiff, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl, hx⟩
        exact hx hl
      simp [hl, hs, hemp]
    · have hs : ({l} : Finset L) \ B = {l} := by
        ext x
        simp only [mem_sdiff, mem_singleton]
        exact ⟨And.left, fun hx => ⟨hx, hx ▸ hl⟩⟩
      simp [hl, hs, hemp]
  simp_rw [mul_assoc, hterm]
  rw [← sum_mul, hρ, one_mul]

private theorem migrate_mass (m : ℝ) (p q : (L → Bool) → ℝ)
    (hp : ∑ h, p h = 1) (hq : ∑ h, q h = 1) : ∑ h, migrate m p q h = 1 := by
  simp only [migrate, afterMigration, sum_add_distrib, ← mul_sum, hp, hq, mul_one]
  ring

private theorem marker_migrate (m : ℝ) (p q : (L → Bool) → ℝ) (l : L) :
    marker (migrate m p q) l = afterMigration m (marker p l) (marker q l) := by
  unfold marker marginal migrate afterMigration
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun h _ => by ring

abbrev HapCount (n : ℕ) (L : Type) [Fintype L] [DecidableEq L] :=
  AlleleCounts n (Fintype.card (L → Bool))

noncomputable def hapRow (n : ℕ) (p : (L → Bool) → ℝ) (a : HapCount n L) : ℝ :=
  categoricalCountRow n _ (fun x => p ((Fintype.equivFin (L → Bool)).symm x)) a

noncomputable def markerCount {n : ℕ} (l : L) (a : HapCount n L) : ℕ :=
  ∑ x ∈ (univ.filter fun x => (Fintype.equivFin (L → Bool)).symm x l = true), a.val x

theorem hapRow_marker (n : ℕ) (p : (L → Bool) → ℝ) (hp : ∑ h, p h = 1) (l : L) (i : ℕ) :
    (∑ a : HapCount n L, if markerCount l a = i then hapRow n p a else 0) =
      binomRow n (marker p l) i := by
  classical
  let e := Fintype.equivFin (L → Bool)
  have hmass : ∑ x, p (e.symm x) = 1 := by
    rw [Equiv.sum_comp e.symm]
    exact hp
  unfold hapRow markerCount
  rw [categoricalCountRow_subset_count _ _ _ hmass]
  congr 1
  rw [sum_filter]
  unfold marker marginal
  exact Equiv.sum_comp e.symm (fun h => if h l = true then p h else 0) |>.trans
    (sum_congr rfl fun h _ => by cases hh : h l <;> simp [hh])

private theorem recombination_preserves_mass (ρ : Finset L → ℝ) (p : (L → Bool) → ℝ)
    (hρ : ∑ s, ρ s = 1) (hp : ∑ h, p h = 1) : ∑ h, recombination ρ p h = 1 := by
  have h (v : (L → Bool) → ℝ) : marginal v ∅ (fun _ => true) = ∑ x, v x := by
    simp [marginal]
  rw [← h, marginal_recombination_split]
  simp [h, hp, hρ]

noncomputable def linkedRow (n : ℕ) (ρ : Finset L → ℝ) (m : ℝ)
    (p q : (L → Bool) → ℝ) (a b : HapCount n L) : ℝ :=
  hapRow n (recombination ρ (migrate m p q)) a *
    hapRow n (recombination ρ (migrate m q p)) b

private theorem hapRow_probability (n : ℕ) (p : (L → Bool) → ℝ)
    (hp0 : ∀ h, 0 ≤ p h) (hp : ∑ h, p h = 1) :
    (∀ a : HapCount n L, 0 ≤ hapRow n p a) ∧ (∑ a : HapCount n L, hapRow n p a) = 1 := by
  let e := Fintype.equivFin (L → Bool)
  exact ⟨categoricalCountRow_nonneg n _ _ (fun x => hp0 (e.symm x)),
    categoricalCountRow_sum n _ _ ((Equiv.sum_comp e.symm p).trans hp)⟩

theorem linkedRow_probability (n : ℕ) (ρ : Finset L → ℝ)
    (hρ0 : ∀ B, 0 ≤ ρ B) (hρ : ∑ B, ρ B = 1)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (p q : (L → Bool) → ℝ)
    (hp0 : ∀ h, 0 ≤ p h) (hq0 : ∀ h, 0 ≤ q h)
    (hp : ∑ h, p h = 1) (hq : ∑ h, q h = 1) :
    (∀ a b, 0 ≤ linkedRow n ρ m p q a b) ∧
      (∑ a : HapCount n L, ∑ b : HapCount n L, linkedRow n ρ m p q a b) = 1 := by
  have hm {v w : (L → Bool) → ℝ} (hv : ∀ h, 0 ≤ v h) (hw : ∀ h, 0 ≤ w h) (h : L → Bool) :
      0 ≤ migrate m v w h := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hm1) (hv h)) (mul_nonneg hm0 (hw h))
  have hP := recombination_preserves_distribution ρ (migrate m p q) hρ0 hρ
    (hm hp0 hq0) (migrate_mass m p q hp hq)
  have hQ := recombination_preserves_distribution ρ (migrate m q p) hρ0 hρ
    (hm hq0 hp0) (migrate_mass m q p hq hp)
  have hA := hapRow_probability n _ hP.1 hP.2
  have hB := hapRow_probability n _ hQ.1 hQ.2
  refine ⟨fun a b => mul_nonneg (hA.1 a) (hB.1 b), ?_⟩
  simp only [linkedRow, ← mul_sum, hB.2, mul_one, hA.2]

theorem linkedRow_marker (n : ℕ) (ρ : Finset L → ℝ) (hρ : ∑ s, ρ s = 1)
    (m : ℝ) (p q : (L → Bool) → ℝ) (hp : ∑ h, p h = 1) (hq : ∑ h, q h = 1)
    (l : L) (i j : ℕ) :
    (∑ a : HapCount n L, ∑ b : HapCount n L,
      if markerCount l a = i ∧ markerCount l b = j then linkedRow n ρ m p q a b else 0) =
      row n (afterMigration m (marker p l) (marker q l))
        (afterMigration m (marker q l) (marker p l)) i j := by
  classical
  let f : HapCount n L → ℝ := fun a =>
    if markerCount l a = i then hapRow n (recombination ρ (migrate m p q)) a else 0
  let g : HapCount n L → ℝ := fun b =>
    if markerCount l b = j then hapRow n (recombination ρ (migrate m q p)) b else 0
  calc
    _ = (∑ a, f a) * (∑ b, g b) := by
      rw [sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        by_cases ha : markerCount l a = i <;> by_cases hb : markerCount l b = j <;>
          simp [linkedRow, f, g, ha, hb]
    _ = _ := by
      have hp' := migrate_mass m p q hp hq
      have hq' := migrate_mass m q p hq hp
      have hf := recombination_preserves_mass ρ (migrate m p q) hρ hp'
      have hg := recombination_preserves_mass ρ (migrate m q p) hρ hq'
      change (∑ a : HapCount n L,
          if markerCount l a = i then hapRow n (recombination ρ (migrate m p q)) a else 0) *
          (∑ b : HapCount n L,
            if markerCount l b = j then hapRow n (recombination ρ (migrate m q p)) b else 0) = _
      rw [hapRow_marker _ _ hf, hapRow_marker _ _ hg,
        marker_recombination ρ hρ _ hp', marker_recombination ρ hρ _ hq',
        marker_migrate, marker_migrate]
      rfl

noncomputable def linkedExpectedH (n : ℕ) (ρ : Finset L → ℝ) (m : ℝ)
    (p q : (L → Bool) → ℝ) (l : L) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    (∑ a : HapCount n L, ∑ b : HapCount n L,
      if markerCount l a = i ∧ markerCount l b = j then linkedRow n ρ m p q a b else 0) *
      heterozygosity (pooled ((i : ℝ) / n) ((j : ℝ) / n))

theorem linkedExpectedH_eq (n : ℕ) (ρ : Finset L → ℝ) (hρ : ∑ s, ρ s = 1)
    (m : ℝ) (p q : (L → Bool) → ℝ) (hp : ∑ h, p h = 1) (hq : ∑ h, q h = 1)
    (l : L) :
    linkedExpectedH n ρ m p q l =
      expectation n (afterMigration m (marker p l) (marker q l))
        (afterMigration m (marker q l) (marker p l)) := by
  simp only [linkedExpectedH, linkedRow_marker n ρ hρ m p q hp hq l, expectation]

noncomputable def pure (value : Bool) (h : L → Bool) : ℝ :=
  if h = (fun _ => value) then 1 else 0

theorem pure_mass (value : Bool) : ∑ h : L → Bool, pure value h = 1 := by
  simp [pure]

theorem pure_marker (value : Bool) (l : L) : marker (pure value) l = if value then 1 else 0 := by
  unfold marker marginal pure
  simp_rw [ite_mul, one_mul, zero_mul]
  simp

theorem isolated_opposite_markers {n : ℕ} (hn : 0 < n) (ρ : Finset L → ℝ)
    (hρ : ∑ s, ρ s = 1) (l : L) :
    linkedExpectedH n ρ 0 (pure false) (pure true) l = 1 / 2 := by
  rw [linkedExpectedH_eq n ρ hρ _ _ _ (pure_mass false) (pure_mass true)]
  simp only [pure_marker, Bool.false_eq_true, ite_false, ite_true]
  exact opposite_isolated_fixed hn

theorem positive_migration_opposite_mean (ρ : Finset L → ℝ) (hρ : ∑ s, ρ s = 1) (l : L) :
    linkedExpectedH 2 ρ (1 / 4) (pure false) (pure true) l = 13 / 32 := by
  rw [linkedExpectedH_eq 2 ρ hρ _ _ _ (pure_mass false) (pure_mass true)]
  simp only [pure_marker, Bool.false_eq_true, ite_false, ite_true]
  rw [migrate_then_sample (by decide)]
  norm_num [afterMigration, heterozygosity, pooled]

noncomputable def splitMask (r : ℝ) (l : L) (B : Finset L) : ℝ :=
  (if B = univ then 1 - r else 0) + (if B = {l} then r else 0)

theorem splitMask_mass (r : ℝ) (l : L) : ∑ B, splitMask r l B = 1 := by
  simp [splitMask, sum_add_distrib]

theorem splitMask_nonnegative {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (l : L) (B : Finset L) :
    0 ≤ splitMask r l B := by
  unfold splitMask
  split_ifs <;> linarith

private theorem fixed_island_refutation {L' : Type} [Fintype L'] [DecidableEq L']
    (l : L') :
    linkedExpectedH 2 (splitMask (1 / 4) l) 0 (pure false) (pure true) l ≠
      (1 - 1 / (2 * 2)) * heterozygosity (pooled (marker (pure false) l) (marker (pure true) l)) := by
  rw [isolated_opposite_markers (by decide) _ (splitMask_mass _ _)]
  norm_num [pure_marker, heterozygosity, pooled]

theorem two_marker_refutation :
    let l : Fin 2 := 0
    linkedExpectedH 2 (splitMask (1 / 4) l) 0 (pure false) (pure true) l ≠
      (1 - 1 / (2 * 2)) * heterozygosity (pooled (marker (pure false) l) (marker (pure true) l)) :=
  fixed_island_refutation (0 : Fin 2)

theorem three_marker_refutation :
    let l : Fin 3 := 0
    linkedExpectedH 2 (splitMask (1 / 4) l) 0 (pure false) (pure true) l ≠
      (1 - 1 / (2 * 2)) * heterozygosity (pooled (marker (pure false) l) (marker (pure true) l)) :=
  fixed_island_refutation (0 : Fin 3)

end

end Rhone.MarkovChain.StructuredLinkedHeterozygosity
