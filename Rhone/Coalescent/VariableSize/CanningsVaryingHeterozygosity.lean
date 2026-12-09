/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.HarmonicCounterexample

/-! # With-replacement diversity under varying-census Cannings reproduction -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.VariableCanningsIbd

open Finset Rhone.MarkovChain.EffectiveSize

variable {N P C : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]

def withReplacementHeterozygosity (g : Fin N → A) : ℝ :=
  1 - (∑ i, ∑ j, if g i = g j then (1 : ℝ) else 0) / (N : ℝ) ^ 2

theorem withReplacementHeterozygosity_eq (hN : 2 ≤ N) (g : Fin N → A) :
    withReplacementHeterozygosity g = ((N : ℝ) - 1) / N * (1 - distinctCopyIbd N g) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [withReplacementHeterozygosity, Rhone.Coalescent.EffectiveSize.distinctCopyIbd_eq_sum_sub,
    Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  field_simp
  ring

theorem varyingCannings_expect_withReplacementHeterozygosity
    (U : OffspringLaw P C Ω) (hP : 2 ≤ P) (hC : 2 ≤ C) (g : Fin P → A) :
    (∑ ω, U.w ω * withReplacementHeterozygosity (childLabels U g ω)) =
      (1 - U.pairCoal) * (((C : ℝ) - 1) * P / ((C : ℝ) * ((P : ℝ) - 1))) *
        withReplacementHeterozygosity g := by
  simp_rw [withReplacementHeterozygosity_eq hC]
  calc
    _ = (((C : ℝ) - 1) / C) *
        ∑ ω, U.w ω * (1 - distinctCopyIbd C (childLabels U g ω)) := by
      rw [mul_sum]
      exact sum_congr rfl fun ω _ => mul_left_comm _ _ _
    _ = (((C : ℝ) - 1) / C) * (1 - U.childIbd g) := by
      rw [childIbd_eq_sample_expectation]
      simp only [mul_sub, mul_one, sum_sub_distrib, U.sum_w]
    _ = _ := by
      rw [childIbd_recursion U hP hC, withReplacementHeterozygosity_eq hP]
      have hp : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
      have hm : (P : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring

def twoToThree : OffspringLaw 2 3 (Unit × Equiv.Perm (Fin 2)) :=
  symmetrizedLaw (fun _ : Unit => 1) (fun _ => ![2, 1]) (by simp) (by simp)
    (by norm_num [Fin.sum_univ_succ])

theorem twoToThree_pairClock : twoToThree.pairCoal = 1 / 3 := by
  unfold twoToThree
  rw [symmetrizedLaw_pairCoal]
  norm_num [pairDen, Fin.sum_univ_succ]

theorem twoToThree_heterozygosity_exact :
    withReplacementHeterozygosity (id : Fin 2 → Fin 2) = 1 / 2 ∧
    (∑ ω, twoToThree.w ω *
      withReplacementHeterozygosity (childLabels twoToThree (id : Fin 2 → Fin 2) ω)) = 4 / 9 := by
  have h : withReplacementHeterozygosity (id : Fin 2 → Fin 2) = 1 / 2 := by
    norm_num [withReplacementHeterozygosity, Fin.sum_univ_succ]
  refine ⟨h, ?_⟩
  rw [varyingCannings_expect_withReplacementHeterozygosity _ (by decide) (by decide),
    twoToThree_pairClock, h]
  norm_num

theorem twoToThree_heterozygosity_factor_censusOnly_fails :
    let out := ∑ ω, twoToThree.w ω *
      withReplacementHeterozygosity (childLabels twoToThree (id : Fin 2 → Fin 2) ω)
    let in_ := withReplacementHeterozygosity (id : Fin 2 → Fin 2)
    out = (8 / 9) * in_ ∧
      ∀ d : ℝ, d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 → out ≠ (1 - 1 / d) * in_ := by
  dsimp only
  rw [twoToThree_heterozygosity_exact.1, twoToThree_heterozygosity_exact.2]
  constructor
  · norm_num
  · rintro d (rfl | rfl | rfl | rfl) <;> norm_num

end Rhone.Coalescent.VariableCanningsIbd
