/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Pbwt.State
public import Rhone.Computation.Pbwt.DivergenceProof

/-! # Soundness and completeness of the independent PBWT state checker -/

@[expose] public section
namespace Rhone.Computation.PbwtState
open Pbwt

theorem allele_at (panel : Panel) (sample site : Nat) (hs : sample < panel.size)
    (hj : site < panel[sample].size) : allele panel sample site = panel[sample][site] := by
  simp [allele,hs,hj]

theorem nat_sorted (order : List Nat) : (order.mergeSort natLe).Pairwise (· ≤ ·) := by
  have hs := List.pairwise_mergeSort (le := natLe)
    (fun a b c hab hbc => by
      simp only [natLe,decide_eq_true_eq] at hab hbc ⊢
      exact Nat.le_trans hab hbc)
    (fun a b => by
      simp only [natLe,Bool.or_eq_true,decide_eq_true_eq]
      exact Nat.le_total a b) order
  simpa only [natLe,decide_eq_true_eq] using hs

theorem permutation_iff (sampleCount : Nat) (order : List Nat) :
    permutation sampleCount order = true ↔ order.Perm (List.range sampleCount) := by
  simp only [permutation,decide_eq_true_eq]
  constructor
  · intro h
    have hp := (List.mergeSort_perm order natLe).symm
    simpa only [h] using hp
  · intro h
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
      (nat_sorted order) List.pairwise_le_range
    exact (List.mergeSort_perm order natLe).trans h

theorem ordered_sound {allele : Nat → Nat → Bool} {k : Nat} {order : List Nat}
    (h : ordered allele k order = true) :
    order.Pairwise (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k)) := by
  induction order with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have hs : lexLe (reversePrefix allele a k) (reversePrefix allele b k) ∧
          ordered allele k (b::rest) = true := by
        simpa only [ordered,Bool.and_eq_true] using h
      have hp := ih hs.2
      have hhead := (List.pairwise_cons.mp hp).1
      rw [List.pairwise_cons]
      refine ⟨?_,hp⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hs.1
      · exact lexLe_trans hs.1 (hhead c hc)

theorem ordered_complete {allele : Nat → Nat → Bool} {k : Nat} {order : List Nat}
    (h : order.Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k))) :
    ordered allele k order = true := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      rw [List.pairwise_cons] at h
      simp only [ordered,Bool.and_eq_true]
      exact ⟨h.1 b (by simp),ih h.2⟩

theorem check_sound {allele : Nat → Nat → Bool} {sampleCount k : Nat} {rows : List Entry}
    (h : check allele sampleCount k rows = true) :
    ValidState allele (List.range sampleCount) k rows := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(permutation_iff _ _).mp h.1.1,ordered_sound h.1.2,h.2⟩

theorem check_complete {allele : Nat → Nat → Bool} {sampleCount k : Nat} {rows : List Entry}
    (h : ValidState allele (List.range sampleCount) k rows) :
    check allele sampleCount k rows = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨(permutation_iff _ _).mpr h.1,ordered_complete h.2.1⟩,h.2.2⟩

theorem panelCheck_iff (panel : Panel) (k : Nat) (rows : List Entry) :
    panelCheck panel k rows = true ↔ PanelValid panel k rows := by
  simp only [panelCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,PanelValid]
  exact and_congr Iff.rfl ⟨check_sound,check_complete⟩

theorem panelCheck_sound {panel : Panel} {k : Nat} {rows : List Entry}
    (h : panelCheck panel k rows = true) : PanelValid panel k rows :=
  (panelCheck_iff _ _ _).mp h

theorem states_pass (panel : Panel) (k : Nat)
    (h : ∀ row ∈ panel.toList, k ≤ row.size) :
    panelCheck panel k (states (allele panel) (List.range panel.size) k) = true :=
  (panelCheck_iff _ _ _).mpr ⟨h,states_valid _ _ _⟩

theorem annotate_start_bound (allele : Nat → Nat → Bool) (k : Nat)
    (previous : Option Nat) (order : List Nat) (entry : Entry)
    (h : entry ∈ annotate allele k previous order) : entry.start ≤ k := by
  induction order generalizing previous with
  | nil => simp [annotate] at h
  | cons sample rest ih =>
    simp only [annotate,List.mem_cons] at h
    rcases h with rfl | h
    · cases previous with
      | none => exact Nat.le_refl k
      | some prior => exact matchStart_le allele prior sample k
    · exact ih (some sample) h

theorem check_sample_bound {allele : Nat → Nat → Bool} {sampleCount k : Nat}
    {rows : List Entry} (h : check allele sampleCount k rows = true)
    {entry : Entry} (he : entry ∈ rows) : entry.sample < sampleCount := by
  have hv := check_sound h
  apply List.mem_range.mp
  exact hv.1.subset (List.mem_map.mpr ⟨entry,he,rfl⟩)

theorem check_start_bound {allele : Nat → Nat → Bool} {sampleCount k : Nat}
    {rows : List Entry} (h : check allele sampleCount k rows = true)
    {entry : Entry} (he : entry ∈ rows) : entry.start ≤ k := by
  have hv := check_sound h
  rw [hv.2.2] at he
  exact annotate_start_bound allele k none _ entry he

theorem update_preserves_valid {allele : Nat → Nat → Bool} {initial : List Nat}
    {k : Nat} {rows : List Entry} (h : ValidState allele initial k rows) :
    ValidState allele initial (k+1) (update (fun sample => allele sample k) k rows) := by
  have hr : update (fun sample => allele sample k) k rows =
      annotate allele (k+1) none
        (updateOrder (fun sample => allele sample k) (rows.map Entry.sample)) := by
    calc
      _ = update (fun sample => allele sample k) k
          (annotate allele k none (rows.map Entry.sample)) := congrArg _ h.2.2
      _ = _ := update_refines allele k (rows.map Entry.sample) h.2.1
  have hs : (update (fun sample => allele sample k) k rows).map Entry.sample =
      updateOrder (fun sample => allele sample k) (rows.map Entry.sample) := by
    rw [hr,annotate_samples]
  refine ⟨?_,?_,?_⟩
  · rw [hs]
    exact (updateOrder_perm _ _).trans h.1
  · rw [hs]
    exact updateOrder_sorted allele k (rows.map Entry.sample) h.2.1
  · rw [hs]
    exact hr

end Rhone.Computation.PbwtState
