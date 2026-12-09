/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! # Exact finite moment criterion for the symmetric biallelic two-site law -/

@[expose] public section
namespace Rhone.Coalescent.BiallelicObservation

open Finset

def alleleSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

def flipAllele (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem flipAllele_involutive : Function.Involutive flipAllele := by
  intro a
  fin_cases a <;> decide

theorem alleleSign_flip (a : Fin 2) : alleleSign (flipAllele a) = -alleleSign a := by
  fin_cases a <;> norm_num [alleleSign, flipAllele]

def flipPatternLeft {n : ℕ} (w : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    (Fin n → Fin 2) × (Fin n → Fin 2) :=
  (fun i => flipAllele (w.1 i),w.2)

def flipPatternRight {n : ℕ} (w : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    (Fin n → Fin 2) × (Fin n → Fin 2) :=
  (w.1,fun i => flipAllele (w.2 i))

def subsetSign {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Fin 2) : ℝ :=
  ∏ i ∈ S, alleleSign (w i)

def twoSiteMoment {n : ℕ} (p : ((Fin n → Fin 2) × (Fin n → Fin 2)) → ℝ)
    (S T : Finset (Fin n)) : ℝ :=
  ∑ w, p w * (subsetSign S w.1 * subsetSign T w.2)

private theorem subsetSign_flip {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Fin 2) :
    subsetSign S (fun i => flipAllele (w i)) = (-1 : ℝ) ^ S.card * subsetSign S w := by
  unfold subsetSign
  have h (i : Fin n) : alleleSign (flipAllele (w i)) = (-1 : ℝ) * alleleSign (w i) := by
    rw [alleleSign_flip, neg_one_mul]
  simp only [h, prod_mul_distrib, prod_const]

theorem twoSiteMoment_eq_zero_of_odd_left {n : ℕ}
    (p : ((Fin n → Fin 2) × (Fin n → Fin 2)) → ℝ)
    (h : ∀ w, p (flipPatternLeft w) = p w) (S T : Finset (Fin n)) (ho : Odd S.card) :
    twoSiteMoment p S T = 0 := by
  classical
  let e : ((Fin n → Fin 2) × (Fin n → Fin 2)) ≃ ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
    ⟨flipPatternLeft,flipPatternLeft,
      fun w => Prod.ext (funext fun i => flipAllele_involutive (w.1 i)) rfl,
      fun w => Prod.ext (funext fun i => flipAllele_involutive (w.1 i)) rfl⟩
  have he := e.sum_comp (fun w => p w * (subsetSign S w.1 * subsetSign T w.2))
  change (∑ w, p (flipPatternLeft w) *
    (subsetSign S (fun i => flipAllele (w.1 i)) * subsetSign T w.2)) = twoSiteMoment p S T at he
  simp only [h, subsetSign_flip, Odd.neg_one_pow ho, one_mul, neg_mul, mul_neg,
    sum_neg_distrib] at he
  change -twoSiteMoment p S T = twoSiteMoment p S T at he
  linarith only [he]

theorem twoSiteMoment_eq_zero_of_odd_right {n : ℕ}
    (p : ((Fin n → Fin 2) × (Fin n → Fin 2)) → ℝ)
    (h : ∀ w, p (flipPatternRight w) = p w) (S T : Finset (Fin n)) (ho : Odd T.card) :
    twoSiteMoment p S T = 0 := by
  classical
  let e : ((Fin n → Fin 2) × (Fin n → Fin 2)) ≃ ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
    ⟨flipPatternRight,flipPatternRight,
      fun w => Prod.ext rfl (funext fun i => flipAllele_involutive (w.2 i)),
      fun w => Prod.ext rfl (funext fun i => flipAllele_involutive (w.2 i))⟩
  have he := e.sum_comp (fun w => p w * (subsetSign S w.1 * subsetSign T w.2))
  change (∑ w, p (flipPatternRight w) *
    (subsetSign S w.1 * subsetSign T (fun i => flipAllele (w.2 i)))) = twoSiteMoment p S T at he
  simp only [h, subsetSign_flip, Odd.neg_one_pow ho, one_mul, neg_mul, mul_neg,
    sum_neg_distrib] at he
  change -twoSiteMoment p S T = twoSiteMoment p S T at he
  linarith only [he]

theorem signResolution {n : ℕ} (u v : Fin n → Fin 2) :
    (∑ S : Finset (Fin n), subsetSign S u * subsetSign S v) =
      if u = v then (2 : ℝ)^n else 0 := by
  classical
  have he : (∑ S : Finset (Fin n), subsetSign S u * subsetSign S v) =
      ∏ i : Fin n, (alleleSign (u i) * alleleSign (v i) + 1) := by
    rw [Fintype.prod_add]
    simp only [subsetSign, prod_const_one, mul_one, prod_mul_distrib]
  rw [he]
  by_cases huv : u = v
  · subst v
    rw [ite_eq_left rfl]
    have h (i : Fin n) : alleleSign (u i) * alleleSign (u i) + 1 = 2 := by
      generalize u i = a
      fin_cases a <;> norm_num [alleleSign]
    simp [h]
  · rw [ite_eq_right huv]
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by
      by_contra hn
      push Not at hn
      exact huv (funext hn)
    apply prod_eq_zero (mem_univ i)
    revert hi
    generalize u i = a
    generalize v i = b
    fin_cases a <;> fin_cases b <;> norm_num [alleleSign]

theorem twoSiteMoment_inversion {n : ℕ}
    (p : ((Fin n → Fin 2) × (Fin n → Fin 2)) → ℝ)
    (v : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      (subsetSign S v.1 * subsetSign T v.2) * twoSiteMoment p S T) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ n * p v := by
  classical
  unfold twoSiteMoment
  simp only [mul_sum]
  have hcomm (S : Finset (Fin n)) : (∑ T : Finset (Fin n), ∑ w,
      (subsetSign S v.1 * subsetSign T v.2) *
        (p w * (subsetSign S w.1 * subsetSign T w.2))) =
      ∑ w, ∑ T : Finset (Fin n), (subsetSign S v.1 * subsetSign T v.2) *
        (p w * (subsetSign S w.1 * subsetSign T w.2)) := sum_comm
  simp_rw [hcomm]
  rw [sum_comm]
  calc
    _ = ∑ w, p w * ((∑ S : Finset (Fin n), subsetSign S v.1 * subsetSign S w.1) *
        (∑ T : Finset (Fin n), subsetSign T v.2 * subsetSign T w.2)) := by
      apply sum_congr rfl
      intro w _
      simp_rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      ring
    _ = _ := by
      simp only [signResolution]
      rw [sum_eq_single v]
      · simp
        ring
      · intro w _ hne
        by_cases he : v.1 = w.1
        · have hf : v.2 ≠ w.2 := fun h => hne (Prod.ext he.symm h.symm)
          simp [hf]
        · simp [he]
      · simp

theorem threeSample_law_eq_of_even_moments
    (p q : ((Fin 3 → Fin 2) × (Fin 3 → Fin 2)) → ℝ)
    (hpA : ∀ w, p (flipPatternLeft w) = p w) (hpB : ∀ w, p (flipPatternRight w) = p w)
    (hqA : ∀ w, q (flipPatternLeft w) = q w) (hqB : ∀ w, q (flipPatternRight w) = q w)
    (h : ∀ S T : Finset (Fin 3), (S = ∅ ∨ S.card = 2) → (T = ∅ ∨ T.card = 2) →
      twoSiteMoment p S T = twoSiteMoment q S T) :
    p = q := by
  have hm (S T : Finset (Fin 3)) : twoSiteMoment p S T = twoSiteMoment q S T := by
    by_cases hS : Odd S.card
    · rw [twoSiteMoment_eq_zero_of_odd_left p hpA S T hS,
        twoSiteMoment_eq_zero_of_odd_left q hqA S T hS]
    by_cases hT : Odd T.card
    · rw [twoSiteMoment_eq_zero_of_odd_right p hpB S T hT,
        twoSiteMoment_eq_zero_of_odd_right q hqB S T hT]
    have hc (U : Finset (Fin 3)) (hu : ¬ Odd U.card) : U = ∅ ∨ U.card = 2 := by
      have hmax : U.card ≤ 3 := (card_le_univ U).trans (by simp)
      have he : U.card = 0 ∨ U.card = 2 := by
        by_contra hn
        have hh : U.card = 1 ∨ U.card = 3 := by omega
        rcases hh with e | e <;> apply hu <;> rw [e] <;> decide
      exact he.imp card_eq_zero.mp id
    exact h S T (hc S hS) (hc T hT)
  funext w
  have h₁ := twoSiteMoment_inversion p w
  have h₂ := twoSiteMoment_inversion q w
  simp_rw [hm] at h₁
  linarith

end Rhone.Coalescent.BiallelicObservation
