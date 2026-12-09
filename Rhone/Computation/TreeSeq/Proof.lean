/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.TreeSeq.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-! # Soundness of typed topology checking -/

@[expose] public section
namespace Rhone.Computation.TreeSeq

theorem before_trans {a b c : Edge} (hab : Before a b) (hbc : Before b c) :
    Before a c := by
  rcases hab with hab | ⟨hab,ha,habr,hb⟩
  · rcases hbc with hbc | ⟨hbc,_,_,_⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc ▸ hab)
  · rcases hbc with hbc | ⟨hbc,_,hbcr,hc⟩
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc,ha,habr.trans (le_trans hb.le hbcr),hc⟩

theorem separated_pairwise {edges : List Edge} (h : separated edges = true) :
    edges.Pairwise Before := by
  induction edges with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have hs : Before a b ∧ separated (b::rest) = true := by
        simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h
      have hp := ih hs.2
      have hphead := (List.pairwise_cons.mp hp).1
      rw [List.pairwise_cons]
      exact ⟨by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hs.1
        · exact before_trans hs.1 (hphead c hc),hp⟩

theorem pairwise_separated {edges : List Edge} (h : edges.Pairwise Before) :
    separated edges = true := by
  induction edges with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      rw [List.pairwise_cons] at h
      simp only [separated,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨h.1 b (by simp),ih h.2⟩

theorem before_apart {a b : Edge} (h : Before a b) : Apart a b := by
  rcases h with h | h
  · exact Or.inl (Nat.ne_of_lt h)
  · exact Or.inr (Or.inl h.2.2.1)

theorem apart_symm {a b : Edge} (h : Apart a b) : Apart b a := by
  rcases h with h | h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem check_sound {table : Tables} (h : check table = true) : Valid table := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,?_,?_⟩
  · simpa only [decide_eq_true_eq] using h.1.2
  · have hs := (separated_pairwise h.2).imp (fun h => before_apart h)
    exact (List.mergeSort_perm table.edges edgeLe).pairwise_iff apart_symm |>.mp hs

theorem edgeLe_trans (a b c : Edge) (hab : edgeLe a b) (hbc : edgeLe b c) :
    edgeLe a c := by
  simp only [edgeLe,decide_eq_true_eq] at hab hbc ⊢
  rcases hab with hab | ⟨hab,habl⟩
  · rcases hbc with hbc | ⟨hbc,_⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc ▸ hab)
  · rcases hbc with hbc | ⟨hbc,hbcl⟩
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc,habl.trans hbcl⟩

theorem edgeLe_total (a b : Edge) : edgeLe a b || edgeLe b a := by
  simp only [edgeLe,Bool.or_eq_true,decide_eq_true_eq]
  by_cases hab : a.child < b.child
  · exact Or.inl (Or.inl hab)
  by_cases hba : b.child < a.child
  · exact Or.inr (Or.inl hba)
  have heq : a.child = b.child := by omega
  rcases le_total a.left b.left with hl | hl
  · exact Or.inl (Or.inr ⟨heq,hl⟩)
  · exact Or.inr (Or.inr ⟨heq.symm,hl⟩)

theorem ordered_apart_before {a b : Edge} (horder : edgeLe a b)
    (hapart : Apart a b) (ha : a.left < a.right) (hb : b.left < b.right) :
    Before a b := by
  simp only [edgeLe,decide_eq_true_eq] at horder
  rcases horder with hchild | ⟨hchild,hleft⟩
  · exact Or.inl hchild
  · right
    refine ⟨hchild,ha,?_,hb⟩
    rcases hapart with hne | hab | hba
    · exact False.elim (hne hchild)
    · exact hab
    · exact False.elim (not_lt_of_ge (hba.trans hleft) hb)

theorem check_complete {table : Tables} (h : Valid table) : check table = true := by
  have hperm := List.mergeSort_perm table.edges edgeLe
  have hlocal : ∀ edge ∈ table.edges.mergeSort edgeLe, LocalValid table edge := by
    intro edge he
    exact h.2.1 edge (hperm.subset he)
  have hsort := List.pairwise_mergeSort edgeLe_trans edgeLe_total table.edges
  have hapart := (hperm.pairwise_iff apart_symm).mpr h.2.2
  have hbefore : (table.edges.mergeSort edgeLe).Pairwise Before := by
    apply List.Pairwise.imp_of_mem (p := hsort.and hapart)
    intro a b ha hb hab
    exact ordered_apart_before hab.1 hab.2 (hlocal a ha).2.1 (hlocal b hb).2.1
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨h.1,by simpa only [decide_eq_true_eq] using h.2.1⟩,
    pairwise_separated hbefore⟩

theorem check_iff (table : Tables) : check table = true ↔ Valid table :=
  ⟨check_sound,check_complete⟩

def ActiveParent (table : Tables) (position : Real) (child parent : Nat) : Prop :=
  ∃ edge ∈ table.edges, edge.child = child ∧ edge.parent = parent ∧
    (edge.left : Real) ≤ position ∧ position < (edge.right : Real)

theorem active_parent_indices_time {table : Tables} {position : Real} {child parent : Nat}
    (hcheck : check table = true) (hparent : ActiveParent table position child parent) :
    child < table.nodeTimes.size ∧ parent < table.nodeTimes.size ∧
      timeAt table child < timeAt table parent := by
  rcases hparent with ⟨edge,he,rfl,rfl,_,_⟩
  have hlocal := (check_sound hcheck).2.1 edge he
  exact ⟨hlocal.2.2.2.2.1,hlocal.2.2.2.1,hlocal.2.2.2.2.2⟩

theorem active_parent_unique {table : Tables} {position : Real} {child p q : Nat}
    (hcheck : check table = true) (hp : ActiveParent table position child p)
    (hq : ActiveParent table position child q) : p = q := by
  rcases hp with ⟨a,ha,hac,hap,hax,hxa⟩
  rcases hq with ⟨b,hb,hbc,hbq,hbx,hxb⟩
  by_cases heq : a = b
  · exact hap.symm.trans (heq ▸ hbq)
  let : Std.Symm Apart := ⟨@apart_symm⟩
  have hd := (check_sound hcheck).2.2.forall ha hb heq
  rcases hd with hchild | hab | hba
  · exact False.elim (hchild (hac.trans hbc.symm))
  · have hr : (a.right : Real) ≤ (b.left : Real) := by exact_mod_cast hab
    exact False.elim (not_lt_of_ge (hr.trans hbx) hxa)
  · have hr : (b.right : Real) ≤ (a.left : Real) := by exact_mod_cast hba
    exact False.elim (not_lt_of_ge (hr.trans hax) hxb)

theorem active_path_time {table : Tables} {position : Real} {child ancestor : Nat}
    (hcheck : check table = true)
    (hpath : Relation.TransGen (ActiveParent table position) child ancestor) :
    timeAt table child < timeAt table ancestor := by
  induction hpath with
  | single h => exact (active_parent_indices_time hcheck h).2.2
  | tail hpath hstep ih => exact ih.trans (active_parent_indices_time hcheck hstep).2.2

theorem active_acyclic {table : Tables} (hcheck : check table = true)
    (position : Real) (node : Nat) :
    ¬Relation.TransGen (ActiveParent table position) node node := by
  intro hcycle
  exact lt_irrefl _ (active_path_time hcheck hcycle)

end Rhone.Computation.TreeSeq
