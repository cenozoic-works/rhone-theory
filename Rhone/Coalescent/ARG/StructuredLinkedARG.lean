/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocus.CalendarTreeMoments
public import Rhone.MarkovChain.RateReach

/-! # Structured linked two-locus ARG -/

@[expose] public section

namespace Rhone.Coalescent.StructuredLinkedARG

open Finset MarkovChain TwoLocusGenealogy ArgLumping

abbrev State (n : ℕ) := {x : Sts n × Finset (Lin n) // x.2 ⊆ x.1.val}

def material {n : ℕ} (x : State n) : Finset (Lin n) := x.val.1.val

def inDemeOne {n : ℕ} (x : State n) : Finset (Lin n) := x.val.2

theorem inDemeOne_subset {n : ℕ} (x : State n) : inDemeOne x ⊆ material x := x.property

def migrate {n : ℕ} (x : State n) (p : ↥(material x)) : State n :=
  ⟨(x.val.1, if p.val ∈ inDemeOne x then (inDemeOne x).erase p.val
    else insert p.val (inDemeOne x)), by
      split_ifs
      · exact (erase_subset _ _).trans (inDemeOne_subset x)
      · exact insert_subset_iff.mpr ⟨p.property, inDemeOne_subset x⟩⟩

@[simp] theorem material_migrate {n : ℕ} (x : State n) (p : ↥(material x)) :
    material (migrate x p) = material x := rfl

@[simp] theorem inDemeOne_migrate {n : ℕ} (x : State n) (p : ↥(material x)) :
    inDemeOne (migrate x p) = (if p.val ∈ inDemeOne x then (inDemeOne x).erase p.val
      else insert p.val (inDemeOne x)) := rfl

def coal {n : ℕ} (x : State n) (p q : Lin n) (hp : p ∈ material x) (hq : q ∈ material x)
    (hne : p ≠ q) : State n :=
  ⟨(⟨coalT (material x) p q, inv_coalT x.val.1.property hp hq hne⟩,
      (coalT (material x) p q).filter fun v =>
        if v = coalNew p q then p ∈ inDemeOne x else v ∈ inDemeOne x), filter_subset _ _⟩

def split {n : ℕ} (x : State n) (p : Lin n) (hp : p ∈ material x)
    (hA : p.1 ≠ ∅) (hB : p.2 ≠ ∅) : State n :=
  ⟨(⟨recT (material x) p, inv_recT x.val.1.property hp hA hB⟩,
      (recT (material x) p).filter fun v =>
        if v = (p.1, ∅) ∨ v = (∅, p.2) then p ∈ inDemeOne x else v ∈ inDemeOne x),
    filter_subset _ _⟩

def coalEvent {n : ℕ} (x : State n) (pq : ↥(material x).offDiag) : State n :=
  have h := mem_offDiag.mp pq.property
  coal x pq.val.1 pq.val.2 h.1 h.2.1 h.2.2

def splitEvent {n : ℕ} (x : State n) (p : ↥(recLins (material x))) : State n :=
  have h := mem_filter.mp p.property
  split x p.val h.1 h.2.1 h.2.2

noncomputable def migrationRate {n : ℕ} (m : ℝ) (x y : State n) : ℝ :=
  ∑ p : ↥(material x), if migrate x p = y then m else 0

noncomputable def coalescenceRate {n : ℕ} (x y : State n) : ℝ :=
  ∑ pq : ↥(material x).offDiag,
    if ((pq.val.1 ∈ inDemeOne x) ↔ (pq.val.2 ∈ inDemeOne x)) ∧ coalEvent x pq = y
    then 1 / 2 else 0

noncomputable def splitRate {n : ℕ} (ρ : ℝ) (x y : State n) : ℝ :=
  ∑ p : ↥(recLins (material x)), if splitEvent x p = y then ρ / 2 else 0

noncomputable def eventRate {n : ℕ} (m ρ : ℝ) (x y : State n) : ℝ :=
  migrationRate m x y + coalescenceRate x y + splitRate ρ x y

theorem migrationRate_nonneg {n : ℕ} {m : ℝ} (hm : 0 ≤ m) (x y : State n) :
    0 ≤ migrationRate m x y :=
  sum_nonneg fun _ _ => by
    split_ifs
    · exact hm
    · exact le_rfl

theorem coalescenceRate_nonneg {n : ℕ} (x y : State n) :
    0 ≤ coalescenceRate x y :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem splitRate_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : State n) :
    0 ≤ splitRate ρ x y :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

noncomputable def chain (n : ℕ) (m ρ : ℝ) (hm : 0 ≤ m) (hρ : 0 ≤ ρ) :
    RateChain (State n) where
  Q x y := eventRate m ρ x y - if y = x then ∑ z, eventRate m ρ x z else 0
  off_diag_nonneg x y h := by
    rw [ite_eq_right h.symm, sub_zero, eventRate]
    exact add_nonneg (add_nonneg (migrationRate_nonneg hm _ _) (coalescenceRate_nonneg _ _))
      (splitRate_nonneg hρ _ _)
  row_sum x := by simp [sum_sub_distrib, sum_ite_eq']

theorem Q_of_ne {n : ℕ} (m ρ : ℝ) (hm : 0 ≤ m) (hρ : 0 ≤ ρ) {x y : State n}
    (h : x ≠ y) : (chain n m ρ hm hρ).Q x y = eventRate m ρ x y := by
  simp [chain, h.symm]

def empty (n : ℕ) : State n :=
  ⟨(TwoLocusCalendarTreeMoments.emptyState n, ∅), empty_subset _⟩

def terminal (n : ℕ) : Finset (State n) := {empty n}

theorem eq_empty_of_material_eq_empty {n : ℕ} {x : State n} (h : material x = ∅) :
    x = empty n := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext h
  · exact subset_empty.mp (h ▸ inDemeOne_subset x)

def sampleStart {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin 2) : State n :=
  ⟨(⟨x0 n, inv_x0 hn⟩, (Finset.univ.filter fun i => d i = 1).image fun i =>
      (({i}, {i}) : Lin n)), image_subset_image (filter_subset _ _)⟩

end Rhone.Coalescent.StructuredLinkedARG
