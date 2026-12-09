/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.RareMutationMarker

/-! # Kimura rates for transitions between fixed-allele faces -/

@[expose] public section

namespace Rhone.Coalescent

open Diffusion MvPolynomial Set Finset

variable {KA KB : ℕ}

noncomputable def twoLocusRareFaceOffDiagonalRate (πA : Fin KA → ℝ) (i₀ : Fin KA)
    (σ : ℝ) (a b : Fin KA) : ℝ :=
  if b = i₀ then πA b * deriv (kimuraFixationFn (σ / 2)) 0
  else if a = i₀ then πA b * deriv (kimuraFixationFn (σ / 2)) 1 else πA b

noncomputable def twoLocusRareFaceMutationScore (πA : Fin KA → ℝ) (i₀ : Fin KA)
    (σ : ℝ) (b : Fin KA) (x : gameteSimplex KA KB) : ℝ :=
  if b = i₀ then
    let y := eval x.val (margA (KB := KB) i₀)
    (πA i₀ - y) * deriv (kimuraFixationFn (σ / 2)) y
  else twoLocusNonfavoredMutationObservable πA σ i₀ b x

theorem twoLocusRareFaceMutationScore_eq_offDiagonalRate
    (πA : Fin KA → ℝ) (i₀ : Fin KA) (σ : ℝ)
    {a b : Fin KA} (hab : a ≠ b) (x : gameteSimplex KA KB) (hx : x ∈ twoLocusFixedAFace a) :
    twoLocusRareFaceMutationScore πA i₀ σ b x = twoLocusRareFaceOffDiagonalRate πA i₀ σ a b := by
  have hB := marginalA_value_on_fixedAFace x hx b
  have hI := marginalA_value_on_fixedAFace x hx i₀
  have hf₀ : twoLocusNonfavoredScaleFactor σ 0 = 1 := by
    simpa only [sub_zero, one_mul, kimuraFixationFn_zero] using
      one_sub_mul_twoLocusNonfavoredScaleFactor σ 0
  by_cases hbi : b = i₀
  · subst b
    simp only [twoLocusRareFaceMutationScore, twoLocusRareFaceOffDiagonalRate,
      hI, eq_self, ite_true, Ne.symm hab, ite_false, sub_zero]
  · rw [twoLocusRareFaceMutationScore, twoLocusRareFaceOffDiagonalRate,
      ite_eq_right hbi, ite_eq_right hbi]
    dsimp only [twoLocusNonfavoredMutationObservable]
    simp only [hB, Ne.symm hab, ite_false, sub_zero, zero_mul, add_zero, hI]
    by_cases hai : a = i₀
    · subst a
      rw [ite_eq_left rfl, ite_eq_left rfl, twoLocusNonfavoredScaleFactor_one]
    · rw [ite_eq_right hai, ite_eq_right (Ne.symm hai), hf₀, mul_one]

private theorem deriv_kimuraFixationFn_zero_eq_exp_mul_one (σ : ℝ) :
    deriv (kimuraFixationFn (σ / 2)) 0 =
      Real.exp σ * deriv (kimuraFixationFn (σ / 2)) 1 := by
  by_cases hs : σ / 2 = 0
  · have hσ : σ = 0 := by linarith
    simp [hσ, kimuraFixationFn_zero_left]
  rw [kimuraFixationFn_of_ne hs]
  let s := σ / 2
  have hd (z : ℝ) : HasDerivAt (kimuraFixation s)
      (2 * s * Real.exp (-(2 * s * z)) / (1 - Real.exp (-(2 * s)))) z := by
    unfold kimuraFixation
    have hl : HasDerivAt (fun y : ℝ => -(2 * s * y)) (-(2 * s)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * s)).fun_neg
    convert ((hl.exp).const_sub 1).div_const (1 - Real.exp (-(2 * s))) using 1
    ring
  rw [(hd 0).deriv, (hd 1).deriv, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have he : Real.exp σ * Real.exp (-(2 * s)) = 1 := by
    rw [← Real.exp_add, show σ + -(2 * s) = 0 by dsimp only [s]; ring, Real.exp_zero]
  calc
    _ = 2 * s * (Real.exp σ * Real.exp (-(2 * s))) / (1 - Real.exp (-(2 * s))) := by
      rw [he, mul_one]
    _ = _ := by ring

theorem twoLocusRareFaceOffDiagonalRate_detailedBalance
    (πA : Fin KA → ℝ) (i₀ : Fin KA) (σ : ℝ) {a b : Fin KA} (hab : a ≠ b) :
    twoLocusRareLocusAWeight πA i₀ σ a * twoLocusRareFaceOffDiagonalRate πA i₀ σ a b =
      twoLocusRareLocusAWeight πA i₀ σ b * twoLocusRareFaceOffDiagonalRate πA i₀ σ b a := by
  by_cases ha : a = i₀
  · subst a
    simp only [twoLocusRareFaceOffDiagonalRate, twoLocusRareLocusAWeight, eq_self, ite_true,
      Ne.symm hab, ite_false, deriv_kimuraFixationFn_zero_eq_exp_mul_one]
    ring
  · by_cases hb : b = i₀
    · subst b
      simp only [twoLocusRareFaceOffDiagonalRate, twoLocusRareLocusAWeight, eq_self, ite_true,
        ha, ite_false, deriv_kimuraFixationFn_zero_eq_exp_mul_one]
      ring
    · simp only [twoLocusRareFaceOffDiagonalRate, twoLocusRareLocusAWeight, ha, hb, ite_false]
      ring

theorem twoLocusRareFaceOffDiagonalRate_nonneg
    (πA : Fin KA → ℝ) (i₀ : Fin KA) (σ : ℝ) (a b : Fin KA) (hπ : 0 ≤ πA b) :
    0 ≤ twoLocusRareFaceOffDiagonalRate πA i₀ σ a b := by
  obtain ⟨m, _, hm, _, h⟩ := (kimuraFixationFn_geometry (σ / 2)).2
  have hD (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 ≤ deriv (kimuraFixationFn (σ / 2)) y := hm.le.trans (h y hy).1
  unfold twoLocusRareFaceOffDiagonalRate
  split_ifs
  · exact mul_nonneg hπ (hD 0 (by norm_num))
  · exact mul_nonneg hπ (hD 1 (by norm_num))
  · exact hπ

end Rhone.Coalescent
