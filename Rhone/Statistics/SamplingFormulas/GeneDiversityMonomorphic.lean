/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.GeneDiversityIdentification

/-! # Allele-frequency powers from monomorphic sample probabilities -/

@[expose] public section

namespace Rhone.Statistics.NeiGeneDiversity

open Finset Rhone.MarkovChain Rhone.Probability.FiniteDivergence

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

omit [Fintype Z] in
theorem diversity_zero_iff_constant {n : ℕ} (y : Fin (n+2) → Z) :
    geneDiversity univ y = 0 ↔ y = fun _ => y 0 := by
  let D : ℝ := (n+2 : ℕ) * ((n+2 : ℕ)-1 : ℝ)
  have hd : 0 < D := by dsimp [D]; push_cast; apply mul_pos <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  let v := fun (i j : Fin (n+2)) => if i = j then (0 : ℝ) else 1
  have hrow (i : Fin (n+2)) : (∑ j, v i j) = ((n+2 : ℕ)-1 : ℝ) := by
    have hh (j : Fin (n+2)) : v i j = 1 - (if i=j then 1 else 0) := by
      by_cases h : i=j <;> simp [v,h]
    simp [hh, sum_sub_distrib]
  have ht : (∑ i, ∑ j, v i j) = D := by simp [hrow,D]; ring
  have hzero : geneDiversity univ y = 0 ↔ pairCount univ y = D := by
    simp only [geneDiversity, card_univ, Fintype.card_fin, sub_eq_zero, eq_comm (a := (1 : ℝ)),
      div_eq_iff hd.ne', one_mul, D]
  rw [hzero]
  constructor
  · intro he
    by_contra h
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ y 0 := by
      by_contra! hn
      exact h (funext hn)
    have hi0 : i ≠ 0 := by rintro rfl; exact hi rfl
    have hle (k l : Fin (n+2)) : collision y k l ≤ v k l := by
      by_cases hkl : k=l <;> by_cases h' : y k=y l <;> simp [v,collision,hkl,h']
    have hs : (∑ k, ∑ l, collision y k l) < ∑ k, ∑ l, v k l := by
      apply sum_lt_sum (fun k _ => sum_le_sum fun l _ => hle k l)
      refine ⟨i, mem_univ i, sum_lt_sum (fun l _ => hle i l) ⟨0, mem_univ 0, ?_⟩⟩
      simp [collision,v,hi,hi0]
    change (∑ k, ∑ l, collision y k l) = D at he
    linarith
  · intro h
    have hy (i : Fin (n+2)) : y i = y 0 := congrFun h i
    have same (i j : Fin (n+2)) : collision y i j = v i j := by
      have h' : y i = y j := (hy i).trans (hy j).symm
      simp [collision,v,h']
    simpa only [pairCount,same] using ht

theorem probability_zero_eq_powerSum {n : ℕ} (p : FiniteLaw Z) :
    iidExpect p.mass (fun y : Fin (n+2) → Z => if geneDiversity univ y = 0 then 1 else 0) =
      powerSum p.mass (n+2) := by
  classical
  have he (y : Fin (n+2) → Z) :
      (if geneDiversity univ y = 0 then 1 else 0 : ℝ) =
        ∑ a : Z, if y = (fun _ => a) then 1 else 0 := by
    simp only [diversity_zero_iff_constant]
    by_cases h : y = fun _ => y 0
    · have eqv (a : Z) : y = (fun _ => a) ↔ y 0 = a := by
        constructor
        · exact fun e => congrFun e 0
        · intro e; exact h.trans (congrArg (fun z _ => z) e)
      simp only [eqv, sum_ite_eq, mem_univ, ite_true]
    · have hn (a : Z) : y ≠ fun _ => a := by
        intro ha
        have e : y 0 = a := congrFun ha 0
        exact h (ha.trans (congrArg (fun z _ => z) e.symm))
      simp [h,hn]
  simp_rw [he, iidExpect_sum, iidExpect, mul_ite, mul_one, mul_zero]
  simp [powerSum]

noncomputable def fourFrequenciesA : FiniteLaw (Fin 4) where
  mass := ![9/20, 1/20, 1/4, 1/4]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_four]

noncomputable def fourFrequenciesB : FiniteLaw (Fin 4) where
  mass := ![37/100, 13/100, 41/100, 9/100]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_four]

theorem equal_moments_distinct_four_copy_reports :
    (∀ n, 2 ≤ n → diversityMoments n fourFrequenciesA = diversityMoments n fourFrequenciesB) ∧
    iidExpect fourFrequenciesA.mass
      (fun y : Fin 4 → Fin 4 => if geneDiversity univ y = 0 then 1 else 0) = 1953/40000 ∧
    iidExpect fourFrequenciesB.mass
      (fun y : Fin 4 → Fin 4 => if geneDiversity univ y = 0 then 1 else 0) = 1183761/25000000 := by
  constructor
  · intro n hn
    rw [diversityMoments_eq fourFrequenciesA hn, diversityMoments_eq fourFrequenciesB hn]
    norm_num [powerSum, fourFrequenciesA, fourFrequenciesB, Fin.sum_univ_four]
  · rw [probability_zero_eq_powerSum (n := 2), probability_zero_eq_powerSum (n := 2)]
    norm_num [powerSum, fourFrequenciesA, fourFrequenciesB, Fin.sum_univ_four]

end Rhone.Statistics.NeiGeneDiversity
