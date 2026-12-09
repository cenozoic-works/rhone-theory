/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.PedigreeGeneDrop

/-! # Double first cousin pedigree -/

@[expose] public section
namespace Rhone.Combinatorics.Pedigree.DoubleFirstCousin
open Rhone.Combinatorics Rhone.Dynamics.MendelianIBD

def family (j : Fin 4) : Fin 2 := if j.val < 2 then 0 else 1

def index (N t : ℕ) (h : t ≤ N) (j : Fin 4) : Fin (4*(N+1)) :=
  ⟨4*t+j.val, by have := j.isLt; omega⟩

def pedigree (N : ℕ) : Pedigree (4*(N+1)) where
  parents i :=
    if h : 4 ≤ i.val then
      let f := if i.val % 4 < 2 then 0 else 1
      some (⟨4*(i.val/4-1)+f, by have := i.isLt; dsimp [f]; split <;> omega⟩,
        ⟨4*(i.val/4-1)+f+2, by have := i.isLt; dsimp [f]; split <;> omega⟩)
    else none
  parents_lt i p hi := by
    dsimp only at hi
    split at hi
    · rename_i hh
      cases hi
      dsimp only
      split <;> constructor <;> apply Fin.lt_def.mpr <;> dsimp <;> omega
    · contradiction

theorem index_lt (N t : ℕ) (h : t+1 ≤ N) (i j : Fin 4) :
    index N t (by omega) i < index N (t+1) h j := by
  apply Fin.lt_def.mpr
  dsimp [index]
  have := i.isLt
  omega

theorem index_injective (N t : ℕ) (h : t ≤ N) :
    Function.Injective (index N t h) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  apply Fin.ext
  dsimp [index] at hval
  omega

theorem founder_parents (N : ℕ) (j : Fin 4) :
    (pedigree N).parents (index N 0 (by omega) j) = none := by
  simp [pedigree, index, Nat.not_le.mpr j.isLt]

theorem layer_parents (N t : ℕ) (h : t+1 ≤ N) (j : Fin 4) :
    (pedigree N).parents (index N (t+1) h j) =
      some (index N t (by omega) ⟨(family j).val, by have := (family j).isLt; omega⟩,
        index N t (by omega) ⟨(family j).val+2, by have := (family j).isLt; omega⟩) := by
  have hj := j.isLt
  have hdiv : (4*(t+1)+j.val)/4 = t+1 := by omega
  have hmod : (4*(t+1)+j.val)%4 = j.val := by omega
  simp only [pedigree, index, hdiv, hmod]
  rw [dite_eq_left (by omega)]
  by_cases hf : j.val < 2 <;> simp [family, hf]

abbrev Nonidentity := ℚ × ℚ × ℚ

def nonidentityStep (q : Nonidentity) : Nonidentity :=
  (q.2.2, q.1/4+q.2.2/2, (q.2.1+q.2.2)/2)

def nonidentityAt (t : ℕ) : Nonidentity := nonidentityStep^[t] (1,1,1)

structure HasLayerState {n : ℕ} (P : Pedigree n) (row : Fin 4 → Fin n)
    (q : Nonidentity) : Prop where
  within : ∀ i, 1-P.inbreeding (row i) = q.1
  pair : ∀ i j, i ≠ j → 1-P.kinship (row i) (row j) =
    if family i = family j then q.2.1 else q.2.2

private theorem kinship_two_children {n : ℕ} (P : Pedigree n)
    {i j a b c d : Fin n} (hi : P.parents i = some (a,b))
    (hj : P.parents j = some (c,d)) (hlt : i < j) (hc : c < i) (hd : d < i) :
    P.kinship i j = (P.kinship a c + P.kinship a d + P.kinship b c + P.kinship b d)/4 := by
  rw [kinship_of_lt P hlt hj]
  change (P.kinship i c+P.kinship i d)/2 = _
  rw [kinship_of_gt P hc hi, kinship_of_gt P hd hi]
  change ((P.kinship a c+P.kinship b c)/2+(P.kinship a d+P.kinship b d)/2)/2 = _
  ring

private theorem index_lt_same (N t : ℕ) (h : t ≤ N) {i j : Fin 4} (hij : i < j) :
    index N t h i < index N t h j := by
  apply Fin.lt_def.mpr
  exact Nat.add_lt_add_left (Fin.lt_def.mp hij) _

private theorem layer_step (N t : ℕ) (h : t+1 ≤ N) (q : Nonidentity)
    (hq : HasLayerState (pedigree N) (index N t (by omega)) q) :
    HasLayerState (pedigree N) (index N (t+1) h) (nonidentityStep q) := by
  let old := index N t (by omega)
  let new := index N (t+1) h
  let P := pedigree N
  have p0 : P.parents (new 0) = some (old 0,old 2) := layer_parents N t h 0
  have p1 : P.parents (new 1) = some (old 0,old 2) := layer_parents N t h 1
  have p2 : P.parents (new 2) = some (old 1,old 3) := layer_parents N t h 2
  have p3 : P.parents (new 3) = some (old 1,old 3) := layer_parents N t h 3
  have f (i : Fin 4) : P.inbreeding (old i) = 1-q.1 := by
    have hh := hq.within i
    change 1-P.inbreeding (old i) = q.1 at hh
    linarith
  have L {i j : Fin 4} (he : family i ≠ family j) (hn : i ≠ j) :
      P.kinship (old i) (old j) = 1-q.2.2 := by
    have hh := hq.pair i j hn
    rw [ite_eq_right he] at hh
    change 1-P.kinship (old i) (old j) = q.2.2 at hh
    linarith
  have K {i j : Fin 4} (he : family i = family j) (hn : i ≠ j) :
      P.kinship (old i) (old j) = 1-q.2.1 := by
    have hh := hq.pair i j hn
    rw [ite_eq_left he] at hh
    change 1-P.kinship (old i) (old j) = q.2.1 at hh
    linarith
  have h02 := L (i := 0) (j := 2) (by decide) (by decide)
  have h13 := L (i := 1) (j := 3) (by decide) (by decide)
  have h01 := K (i := 0) (j := 1) (by decide) (by decide)
  have h23 := K (i := 2) (j := 3) (by decide) (by decide)
  have h03 := L (i := 0) (j := 3) (by decide) (by decide)
  have h21 := L (i := 2) (j := 1) (by decide) (by decide)
  have hp (i j : Fin 4) : old i < new j := index_lt N t h i j
  have hinj : Function.Injective new := index_injective N (t+1) h
  have same {i j a b : Fin 4} (hne : i ≠ j)
      (hi : P.parents (new i) = some (old a,old b))
      (hj : P.parents (new j) = some (old a,old b))
      (hk : P.kinship (old a) (old b) = 1-q.2.2) :
      1-P.kinship (new i) (new j) = q.1/4+q.2.2/2 := by
    rw [kinship_full_sibs P (fun e => hne (hinj e)) hi hj, f, f, hk]
    ring
  have opposite {i j : Fin 4} (hij : i < j)
      (hi : P.parents (new i) = some (old 0,old 2))
      (hj : P.parents (new j) = some (old 1,old 3)) :
      1-P.kinship (new i) (new j) = (q.2.1+q.2.2)/2 := by
    rw [kinship_two_children P hi hj (index_lt_same N (t+1) h hij) (hp 1 i) (hp 3 i),
      h01,h03,h21,h23]
    ring
  constructor
  · intro i
    change 1-P.inbreeding (new i) = q.2.2
    fin_cases i
    · change 1-P.inbreeding (new 0) = q.2.2
      rw [inbreeding_of_parents P p0, h02]
      ring
    · change 1-P.inbreeding (new 1) = q.2.2
      rw [inbreeding_of_parents P p1, h02]
      ring
    · change 1-P.inbreeding (new 2) = q.2.2
      rw [inbreeding_of_parents P p2, h13]
      ring
    · change 1-P.inbreeding (new 3) = q.2.2
      rw [inbreeding_of_parents P p3, h13]
      ring
  · have increasing (i j : Fin 4) (hij : i < j) :
        1-P.kinship (new i) (new j) =
          if family i = family j then q.1/4+q.2.2/2 else (q.2.1+q.2.2)/2 := by
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
      all_goals norm_num [family]
      all_goals first
        | exact same (by decide) p0 p1 h02
        | exact same (by decide) p2 p3 h13
        | exact opposite (by decide) p0 p2
        | exact opposite (by decide) p0 p3
        | exact opposite (by decide) p1 p2
        | exact opposite (by decide) p1 p3
    intro i j hij
    change 1-P.kinship (new i) (new j) =
      if family i = family j then q.1/4+q.2.2/2 else (q.2.1+q.2.2)/2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact increasing i j hlt
    · rw [kinship_comm]
      have hh := increasing j i hlt
      by_cases e : family i = family j
      · simpa only [ite_eq_left e, ite_eq_left e.symm] using hh
      · simpa only [ite_eq_right e, ite_eq_right (Ne.symm e)] using hh

theorem layer_nonidentity (N t : ℕ) (ht : t ≤ N) :
    HasLayerState (pedigree N) (index N t ht) (nonidentityAt t) := by
  induction t with
  | zero =>
    constructor
    · intro i
      rw [inbreeding_founder _ (founder_parents N i)]
      norm_num [nonidentityAt]
    · intro i j hij
      have hn : index N 0 ht i ≠ index N 0 ht j := fun e => hij (index_injective _ _ _ e)
      rw [kinship_founders _ hn (founder_parents N i) (founder_parents N j)]
      simp [nonidentityAt]
  | succ t ih =>
    rw [nonidentityAt, Function.iterate_succ_apply']
    exact layer_step N t ht (nonidentityAt t) (ih (by omega))

theorem nonidentityAt_succ (t : ℕ) :
    nonidentityAt (t+1) = nonidentityStep (nonidentityAt t) :=
  Function.iterate_succ_apply' nonidentityStep t (1,1,1)

theorem within_scalar_recurrence (t : ℕ) :
    (nonidentityAt (t+3)).1 =
      (nonidentityAt (t+2)).1/2+(nonidentityAt (t+1)).1/4+(nonidentityAt t).1/8 := by
  rw [show t+3 = (t+2)+1 by omega, nonidentityAt_succ,
    show t+2 = (t+1)+1 by omega, nonidentityAt_succ, nonidentityAt_succ t]
  simp [nonidentityStep]
  ring

theorem within_geneDrop (N t : ℕ) (ht : t ≤ N) (i : Fin 4) :
    (1 : ℝ) - founderIbd (geneDropWeight (4*(N+1)))
      (fun ω => (pedigree N).geneDrop ω (index N t ht i)) =
      ((nonidentityAt t).1 : ℝ) := by
  rw [geneDrop_inbreeding]
  exact_mod_cast (layer_nonidentity N t ht).within i

theorem pairs_geneDrop (N t : ℕ) (ht : t ≤ N) (i j : Fin 4) (hij : i ≠ j) :
    (1 : ℝ) - founderKinship (geneDropWeight (4*(N+1)))
      (fun ω => (pedigree N).geneDrop ω (index N t ht i))
      (fun ω => (pedigree N).geneDrop ω (index N t ht j)) =
    if family i = family j then ((nonidentityAt t).2.1 : ℝ) else ((nonidentityAt t).2.2 : ℝ) := by
  rw [geneDrop_kinship]
  have h := (layer_nonidentity N t ht).pair i j hij
  by_cases e : family i = family j
  · rw [ite_eq_left e] at h ⊢
    exact_mod_cast h
  · rw [ite_eq_right e] at h ⊢
    exact_mod_cast h

end Rhone.Combinatorics.Pedigree.DoubleFirstCousin
