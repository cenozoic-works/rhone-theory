/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.VariableCanningsIbd

/-! # Distinct-child IBD for a finite joint parental assignment law -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.StructuredCanningsPairIbd

open Finset Rhone.MarkovChain.EffectiveSize
open VariableCanningsIbd (pairCount pairDen)

/-- The parental assignments of all children can be dependent and need not be exchangeable. -/
structure AssignmentLaw (P C : ℕ) (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  parent : Ω → Fin C → Fin P
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  sum_weight : ∑ ω, weight ω = 1

variable {P C : ℕ} {Ω : Type*} [Fintype Ω]

def familyCount (α : Fin C → Fin P) (a : Fin P) : ℕ :=
  (univ.filter fun i => α i = a).card

private theorem sum_fibers (α : Fin C → Fin P) (f : Fin P → ℝ) :
    (∑ i, f (α i)) = ∑ a, (familyCount α a : ℝ) * f a := by
  calc
    _ = ∑ i : Fin C, ∑ a : Fin P, if α i = a then f a else 0 := by
      simp
    _ = ∑ a : Fin P, ∑ i : Fin C, if α i = a then f a else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp [familyCount, nsmul_eq_mul]

/-- Sum an ordered parental-pair score over the sampled distinct child positions. -/
def childPairScore (α : Fin C → Fin P) (f : Fin P → Fin P → ℝ) : ℝ :=
  ∑ i : Fin C, ∑ j : Fin C, if i = j then 0 else f (α i) (α j)

theorem childPairScore_factorial (α : Fin C → Fin P) (f : Fin P → Fin P → ℝ) :
    childPairScore α f =
      ∑ a : Fin P, ∑ b : Fin P, pairCount (familyCount α) a b * f a b := by
  have hs (i j : Fin C) : (if i = j then 0 else f (α i) (α j)) =
      f (α i) (α j) - if i = j then f (α i) (α i) else 0 := by
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hp (a b : Fin P) : pairCount (familyCount α) a b * f a b =
      (familyCount α a : ℝ) * ((familyCount α b : ℝ) * f a b) -
        (if a = b then (familyCount α a : ℝ) * f a a else 0) := by
    by_cases h : a = b
    · subst b
      simp only [pairCount, eq_self, ite_true]
      ring
    · simp only [pairCount, h, ite_false, sub_zero]
      ring
  unfold childPairScore
  simp only [hs, hp, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [sum_fibers α (fun a => f a a)]
  congr 1
  calc
    _ = ∑ i : Fin C, ∑ b : Fin P, (familyCount α b : ℝ) * f (α i) b := by
      exact sum_congr rfl fun i _ => sum_fibers α (f (α i))
    _ = ∑ a : Fin P, (familyCount α a : ℝ) *
        ∑ b : Fin P, (familyCount α b : ℝ) * f a b :=
      sum_fibers α (fun a => ∑ b, (familyCount α b : ℝ) * f a b)
    _ = _ := by simp only [mul_sum]

/-- Law of the ordered ancestral pair of a uniform ordered pair of distinct children. -/
def parentPairMass (W : AssignmentLaw P C Ω) (a b : Fin P) : ℝ :=
  (∑ ω, W.weight ω * pairCount (familyCount (W.parent ω)) a b) / pairDen C

theorem expected_pair_score (W : AssignmentLaw P C Ω) (f : Fin P → Fin P → ℝ) :
    (∑ ω, W.weight ω * (childPairScore (W.parent ω) f / pairDen C)) =
      ∑ a : Fin P, ∑ b : Fin P, parentPairMass W a b * f a b := by
  calc
    _ = ∑ ω, ∑ a : Fin P, ∑ b : Fin P,
          (W.weight ω * pairCount (familyCount (W.parent ω)) a b / pairDen C) * f a b := by
      simp only [childPairScore_factorial, sum_div, mul_sum]
      apply sum_congr rfl
      intro ω _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp [parentPairMass, sum_mul, sum_div]

theorem parentPairMass_eq_sample (W : AssignmentLaw P C Ω) (a b : Fin P) :
    parentPairMass W a b =
      ∑ ω, W.weight ω *
        ((∑ i : Fin C, ∑ j : Fin C,
          if i ≠ j ∧ W.parent ω i = a ∧ W.parent ω j = b then (1 : ℝ) else 0) / pairDen C) := by
  classical
  let f (x y : Fin P) : ℝ := if x = a ∧ y = b then 1 else 0
  have h (ω : Ω) : childPairScore (W.parent ω) f =
      ∑ i : Fin C, ∑ j : Fin C,
        if i ≠ j ∧ W.parent ω i = a ∧ W.parent ω j = b then (1 : ℝ) else 0 := by
    unfold childPairScore
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [f, hij]
  have hone (x y : Fin P) : parentPairMass W x y * f x y =
      (if x = a then if y = b then parentPairMass W x y else 0 else 0) := by
    by_cases hx : x = a <;> by_cases hy : y = b <;> simp [f, hx, hy]
  rw [← show (∑ x : Fin P, ∑ y : Fin P, parentPairMass W x y * f x y) =
      parentPairMass W a b from by simp [hone]]
  rw [← expected_pair_score W f]
  simp_rw [h]

theorem parentPairMass_nonneg (W : AssignmentLaw P C Ω) (a b : Fin P) :
    0 ≤ parentPairMass W a b := by
  rw [parentPairMass_eq_sample]
  apply sum_nonneg
  intro ω _
  refine mul_nonneg (W.weight_nonneg ω) (div_nonneg ?_ ?_)
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> norm_num
  · unfold pairDen
    positivity

private theorem distinctCopyIbd_eq_childPairScore {A : Type*} [DecidableEq A]
    (α : Fin C → Fin P) (g : Fin P → A) :
    distinctCopyIbd C (g ∘ α) =
      childPairScore α (fun a b => if g a = g b then 1 else 0) / pairDen C := by
  unfold distinctCopyIbd childPairScore
  rw [Fintype.sum_prod_type]
  simp only [sum_div, Function.comp_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j <;> by_cases hg : g (α i) = g (α j) <;>
    simp [hij, hg, pairDen]

theorem sum_parentPairMass (W : AssignmentLaw P C Ω) (hC : 2 ≤ C) :
    ∑ a : Fin P, ∑ b : Fin P, parentPairMass W a b = 1 := by
  have h := expected_pair_score W (fun _ _ => 1)
  have hu (ω : Ω) : childPairScore (W.parent ω) (fun _ _ => 1) / pairDen C = 1 := by
    let g : Fin P → Unit := fun _ => ()
    have he := distinctCopyIbd_eq_childPairScore (W.parent ω) g
    rw [distinct_copy_ibd_pushforward] at he
    simpa [g, Function.comp_def, distinct_copy_pair_mass_sum C hC] using he.symm
  simpa only [hu, mul_one, W.sum_weight] using h.symm

def meanIbd {A : Type*} [DecidableEq A] (W : AssignmentLaw P C Ω) (g : Fin P → A) : ℝ :=
  ∑ ω, W.weight ω * distinctCopyIbd C (g ∘ W.parent ω)

def sameParent (W : AssignmentLaw P C Ω) : ℝ := ∑ a, parentPairMass W a a

theorem expected_ibd_recursion {A : Type*} [DecidableEq A]
    (W : AssignmentLaw P C Ω) (g : Fin P → A) :
    meanIbd W g = sameParent W +
      ∑ a : Fin P, ∑ b : Fin P,
        if a ≠ b ∧ g a = g b then parentPairMass W a b else 0 := by
  unfold meanIbd
  simp_rw [distinctCopyIbd_eq_childPairScore]
  rw [expected_pair_score]
  have h (a b : Fin P) :
      parentPairMass W a b * (if g a = g b then 1 else 0) =
        (if a = b then parentPairMass W a a else 0) +
          (if a ≠ b ∧ g a = g b then parentPairMass W a b else 0) := by
    by_cases hab : a = b
    · subst b
      simp
    · by_cases hg : g a = g b <;> simp [hab, hg]
  simp only [h, sameParent, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

/-- A deme-wise family law on physical child positions that preserves each deme. -/
def demeFamilyParent : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 2, 3], ![1, 1, 2, 3], ![0, 1, 2, 2], ![0, 1, 3, 3]]

def demeFamilyLaw : AssignmentLaw 4 4 (Fin 4) where
  weight _ := 1 / 4
  parent := demeFamilyParent
  weight_nonneg _ := by norm_num
  sum_weight := by norm_num [Fin.sum_univ_succ]

def twoDemeLabel (a : Fin 4) : Bool := decide (a.val < 2)

theorem demeFamily_labels_preserved (ω : Fin 4) : twoDemeLabel ∘ demeFamilyParent ω = twoDemeLabel := by
  funext a
  fin_cases ω <;> fin_cases a <;> decide

private def demeFamilyCounts : Fin 4 → Fin 4 → ℕ :=
  ![![2, 0, 1, 1], ![0, 2, 1, 1], ![1, 1, 2, 0], ![1, 1, 0, 2]]

private theorem demeFamily_familyCount (ω a : Fin 4) :
    familyCount (demeFamilyLaw.parent ω) a = demeFamilyCounts ω a := by
  fin_cases ω <;> fin_cases a <;> decide

theorem demeFamily_sameParent : sameParent demeFamilyLaw = 1 / 6 := by
  simp only [sameParent, parentPairMass, pairCount, eq_self, ite_true, demeFamily_familyCount]
  norm_num [demeFamilyLaw, demeFamilyCounts, pairDen, Fin.sum_univ_succ]

theorem twoDemeLabel_distinctCopyIbd : distinctCopyIbd 4 twoDemeLabel = 1 / 3 := by
  norm_num [distinctCopyIbd, twoDemeLabel, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem demeFamily_scalar_recursion_fails :
    meanIbd demeFamilyLaw twoDemeLabel ≠
      sameParent demeFamilyLaw + (1 - sameParent demeFamilyLaw) * distinctCopyIbd 4 twoDemeLabel := by
  have h (ω : Fin 4) : twoDemeLabel ∘ demeFamilyLaw.parent ω = twoDemeLabel :=
    demeFamily_labels_preserved ω
  simp only [meanIbd, h, ← Finset.sum_mul, demeFamilyLaw.sum_weight, one_mul, demeFamily_sameParent, twoDemeLabel_distinctCopyIbd]
  norm_num

theorem demeFamily_ibd_recursion {A : Type*} [DecidableEq A] (g : Fin 4 → A) :
    meanIbd demeFamilyLaw g = 1 / 6 +
      ∑ a : Fin 4, ∑ b : Fin 4,
        if a ≠ b ∧ g a = g b then parentPairMass demeFamilyLaw a b else 0 := by
  rw [expected_ibd_recursion, demeFamily_sameParent]

end Rhone.Coalescent.StructuredCanningsPairIbd
