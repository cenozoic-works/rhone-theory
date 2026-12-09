/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Sharpness of finite raw moment identification for normalized Λ measures -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset Set
open scoped ENNReal fwdDiff

def lambdaParityWeight (d : ℕ) (positive : Bool) (j : ℕ) : ℝ :=
  if Even (d - j) ↔ positive = true then d.choose j else 0

private theorem parityWeight_nonneg (d : ℕ) (positive : Bool) (j : ℕ) :
    0 ≤ lambdaParityWeight d positive j := by
  unfold lambdaParityWeight
  split <;> positivity

private theorem parityWeight_sub (d j : ℕ) :
    lambdaParityWeight d true j - lambdaParityWeight d false j =
      (-1 : ℝ) ^ (d - j) * d.choose j := by
  rw [neg_one_pow_eq_ite]
  by_cases h : Even (d - j) <;> simp [lambdaParityWeight, h]

private theorem signedBinomialPower (d i : ℕ) :
    (∑ j ∈ range (d + 1), (-1 : ℝ) ^ (d - j) * d.choose j * (j : ℝ) ^ i) =
      Δ_[(1 : ℝ)]^[d] (fun x : ℝ => x ^ i) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  congr 1 with j
  simp [zsmul_eq_mul, nsmul_eq_mul]

private theorem parityMass_eq (d : ℕ) (hd : 0 < d) :
    (∑ j ∈ range (d + 1), lambdaParityWeight d true j) =
      ∑ j ∈ range (d + 1), lambdaParityWeight d false j := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [parityWeight_sub]
  simpa using (signedBinomialPower d 0).trans
    (congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hd) 0)

private theorem parityMass_pos (d : ℕ) (positive : Bool) (hd : 0 < d) :
    0 < ∑ j ∈ range (d + 1), lambdaParityWeight d positive j := by
  have hp : 0 < ∑ j ∈ range (d + 1), lambdaParityWeight d true j := by
    have hsum := single_le_sum (f := lambdaParityWeight d true)
        (fun j _ => parityWeight_nonneg d true j) (mem_range.mpr (Nat.lt_succ_self d))
    have h1 : lambdaParityWeight d true d = 1 := by simp [lambdaParityWeight]
    linarith
  cases positive
  · rwa [parityMass_eq d hd] at hp
  · exact hp

noncomputable def lambdaParityMeasure (d : ℕ) (positive : Bool) : Measure ℝ :=
  ∑ j ∈ range (d + 1), ENNReal.ofReal
    (lambdaParityWeight d positive j /
      (∑ k ∈ range (d + 1), lambdaParityWeight d positive k)) •
      Measure.dirac ((j : ℝ) / d)

private theorem lambdaGrid_mem (d j : ℕ) (hd : 0 < d) (hj : j ∈ range (d + 1)) :
    (j : ℝ) / d ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by exact_mod_cast hd : (0 : ℝ) < d)).2 ?_⟩
  exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hj))

theorem lambdaParityMeasure_supported (d : ℕ) (positive : Bool) (hd : 0 < d) :
    lambdaParityMeasure d positive (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [lambdaParityMeasure, Measure.finsetSum_apply]
  exact sum_eq_zero fun j hj => by
    simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      lambdaGrid_mem d j hd hj]

theorem lambdaParityMeasure_total_mass (d : ℕ) (positive : Bool) (hd : 0 < d) :
    lambdaParityMeasure d positive univ = 1 := by
  have hm := parityMass_pos d positive hd
  rw [lambdaParityMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (parityWeight_nonneg d positive j)
    hm.le), ← sum_div, div_self hm.ne', ENNReal.ofReal_one]

private theorem lambdaParityMeasure_moment (d i : ℕ) (positive : Bool) (hd : 0 < d) :
    (∫ x, x ^ i ∂lambdaParityMeasure d positive) =
      (∑ j ∈ range (d + 1), lambdaParityWeight d positive j * (j : ℝ) ^ i) /
        ((∑ j ∈ range (d + 1), lambdaParityWeight d positive j) * (d : ℝ) ^ i) := by
  have hm := parityMass_pos d positive hd
  rw [lambdaParityMeasure, integral_finsetSum_measure]
  · rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (div_nonneg (parityWeight_nonneg d positive j) hm.le), smul_eq_mul, div_pow]
    ring
  · intro j _
    exact (integrable_dirac (f := fun x : ℝ => x ^ i) (a := (j : ℝ) / d)
      (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem lambdaParityMeasure_moment_sub (d i : ℕ) (hd : 0 < d) :
    (∫ x, x ^ i ∂lambdaParityMeasure d true) - (∫ x, x ^ i ∂lambdaParityMeasure d false) =
      Δ_[(1 : ℝ)]^[d] (fun x : ℝ => x ^ i) 0 /
        ((∑ j ∈ range (d + 1), lambdaParityWeight d true j) * (d : ℝ) ^ i) := by
  rw [lambdaParityMeasure_moment d i true hd, lambdaParityMeasure_moment d i false hd,
    ← parityMass_eq d hd, ← sub_div, ← sum_sub_distrib, ← signedBinomialPower]
  congr 1
  exact sum_congr rfl fun j _ => by rw [← sub_mul, parityWeight_sub]

theorem exists_lambda_moments_agree_through_and_differ_next (n : ℕ) (hn : 2 ≤ n) :
    ∃ Λ ν : Measure ℝ, Λ univ = 1 ∧ ν univ = 1 ∧
      Λ (Icc (0 : ℝ) 1)ᶜ = 0 ∧ ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ i : ℕ, i + 2 ≤ n → (∫ x, x ^ i ∂Λ) = ∫ x, x ^ i ∂ν) ∧
      (∫ x, x ^ (n - 1) ∂Λ) ≠ ∫ x, x ^ (n - 1) ∂ν := by
  let d := n - 1
  have hd : 0 < d := by dsimp [d]; omega
  refine ⟨lambdaParityMeasure d true, lambdaParityMeasure d false,
    lambdaParityMeasure_total_mass d true hd, lambdaParityMeasure_total_mass d false hd,
    lambdaParityMeasure_supported d true hd, lambdaParityMeasure_supported d false hd, ?_, ?_⟩
  · intro i hi
    apply sub_eq_zero.mp
    have hid : i < d := by dsimp [d]; omega
    rw [lambdaParityMeasure_moment_sub d i hd, fwdDiff_iter_pow_eq_zero_of_lt hid]
    simp
  · intro h
    have hpos : 0 < ((∑ j ∈ range (d + 1), lambdaParityWeight d true j) * (d : ℝ) ^ d) :=
      mul_pos (parityMass_pos d true hd) (pow_pos (by exact_mod_cast hd) d)
    have hm := lambdaParityMeasure_moment_sub d d hd
    rw [h, sub_self, fwdDiff_iter_eq_factorial] at hm
    have hfac : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    exact div_ne_zero hfac.ne' hpos.ne' hm.symm

end Rhone.Coalescent
