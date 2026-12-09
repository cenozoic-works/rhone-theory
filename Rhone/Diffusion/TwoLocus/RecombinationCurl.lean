/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Curl of the two-locus mutation–recombination one-form -/

@[expose] public section

namespace Rhone.Diffusion.TwoLocusRecombinationCurl

def fourthFrequency (x y z : ℝ) : ℝ :=
  1 - x - y - z

def disequilibrium (x y z : ℝ) : ℝ :=
  x * fourthFrequency x y z - y * z

noncomputable def firstDrift (θ ρ x y z : ℝ) : ℝ :=
  θ * ((y + z) / 2 - x) - ρ * disequilibrium x y z

noncomputable def secondDrift (θ ρ x y z : ℝ) : ℝ :=
  θ * ((x + fourthFrequency x y z) / 2 - y) + ρ * disequilibrium x y z

noncomputable def fourthDrift (θ ρ x y z : ℝ) : ℝ :=
  θ * ((y + z) / 2 - fourthFrequency x y z) - ρ * disequilibrium x y z

noncomputable def firstComponent (θ ρ x y z : ℝ) : ℝ :=
  firstDrift θ ρ x y z / x - fourthDrift θ ρ x y z / fourthFrequency x y z

noncomputable def secondComponent (θ ρ x y z : ℝ) : ℝ :=
  secondDrift θ ρ x y z / y - fourthDrift θ ρ x y z / fourthFrequency x y z

noncomputable def curl (θ ρ x y z : ℝ) : ℝ :=
  deriv (fun t => secondComponent θ ρ t y z) x - deriv (fun t => firstComponent θ ρ x t z) y

private theorem fourthFrequency_dx (x y z : ℝ) :
    HasDerivAt (fun t => fourthFrequency t y z) (-1) x := by
  simpa only [fourthFrequency] using
    (((hasDerivAt_id' x).const_sub 1).sub_const y).sub_const z

private theorem fourthFrequency_dy (x y z : ℝ) :
    HasDerivAt (fun t => fourthFrequency x t z) (-1) y := by
  simpa only [fourthFrequency] using
    ((hasDerivAt_id' y).const_sub (1 - x)).sub_const z

private theorem disequilibrium_dx (x y z : ℝ) :
    HasDerivAt (fun t => disequilibrium t y z) (fourthFrequency x y z - x) x := by
  have h := ((hasDerivAt_id' x).fun_mul (fourthFrequency_dx x y z)).sub_const (y * z)
  simpa only [disequilibrium, one_mul, mul_neg, mul_one, sub_eq_add_neg] using h

private theorem disequilibrium_dy (x y z : ℝ) :
    HasDerivAt (fun t => disequilibrium x t z) (-(x + z)) y := by
  have h := ((fourthFrequency_dy x y z).const_mul x).sub ((hasDerivAt_id' y).mul_const z)
  apply h.congr_deriv
  ring

private theorem secondDrift_dx (θ ρ x y z : ℝ) :
    HasDerivAt (fun t => secondDrift θ ρ t y z) (ρ * (fourthFrequency x y z - x)) x := by
  have h := ((hasDerivAt_id' x).add (fourthFrequency_dx x y z)).div_const 2
  have hshift := (h.sub_const y).const_mul θ
  have htotal := hshift.add ((disequilibrium_dx x y z).const_mul ρ)
  apply htotal.congr_deriv
  ring

private theorem firstDrift_dy (θ ρ x y z : ℝ) :
    HasDerivAt (fun t => firstDrift θ ρ x t z) (θ / 2 + ρ * (x + z)) y := by
  have h := (((hasDerivAt_id' y).add_const z).div_const 2).sub_const x
  have htotal := (h.const_mul θ).sub ((disequilibrium_dy x y z).const_mul ρ)
  apply htotal.congr_deriv
  ring

private theorem fourthDrift_dx (θ ρ x y z : ℝ) :
    HasDerivAt (fun t => fourthDrift θ ρ t y z) (θ - ρ * (fourthFrequency x y z - x)) x := by
  have h := ((fourthFrequency_dx x y z).const_sub ((y + z) / 2)).const_mul θ
  have htotal := h.sub ((disequilibrium_dx x y z).const_mul ρ)
  apply htotal.congr_deriv
  ring

private theorem fourthDrift_dy (θ ρ x y z : ℝ) :
    HasDerivAt (fun t => fourthDrift θ ρ x t z) (3 * θ / 2 + ρ * (x + z)) y := by
  have h := (((hasDerivAt_id' y).add_const z).div_const 2).sub (fourthFrequency_dy x y z)
  have htotal := (h.const_mul θ).sub ((disequilibrium_dy x y z).const_mul ρ)
  apply htotal.congr_deriv
  ring

theorem secondComponent_dx (θ ρ x y z : ℝ) (hw : fourthFrequency x y z ≠ 0) :
    HasDerivAt (fun t => secondComponent θ ρ t y z)
      (ρ * (fourthFrequency x y z - x) / y -
        ((θ - ρ * (fourthFrequency x y z - x)) * fourthFrequency x y z +
          fourthDrift θ ρ x y z) / fourthFrequency x y z ^ 2) x := by
  have h₁ := (secondDrift_dx θ ρ x y z).div_const y
  have h₂ := (fourthDrift_dx θ ρ x y z).fun_div (fourthFrequency_dx x y z) hw
  simpa only [secondComponent, mul_neg, mul_one, sub_neg_eq_add] using h₁.fun_sub h₂

theorem firstComponent_dy (θ ρ x y z : ℝ) (hw : fourthFrequency x y z ≠ 0) :
    HasDerivAt (fun t => firstComponent θ ρ x t z)
      ((θ / 2 + ρ * (x + z)) / x -
        ((3 * θ / 2 + ρ * (x + z)) * fourthFrequency x y z +
          fourthDrift θ ρ x y z) / fourthFrequency x y z ^ 2) y := by
  have h₁ := (firstDrift_dy θ ρ x y z).div_const x
  have h₂ := (fourthDrift_dy θ ρ x y z).fun_div (fourthFrequency_dy x y z) hw
  simpa only [firstComponent, mul_neg, mul_one, sub_neg_eq_add] using h₁.fun_sub h₂

theorem curl_at_first_point (θ ρ : ℝ) :
    curl θ ρ (2/5) (1/10) (1/5) = -5 * (ρ - θ/2) / 6 := by
  have hw : fourthFrequency (2/5) (1/10) (1/5) ≠ 0 := by norm_num [fourthFrequency]
  rw [curl, (secondComponent_dx θ ρ _ _ _ hw).deriv, (firstComponent_dy θ ρ _ _ _ hw).deriv]
  norm_num [fourthFrequency, fourthDrift, disequilibrium]
  ring

theorem curl_at_second_point (θ ρ : ℝ) :
    curl θ ρ (2/5) (1/5) (1/10) = -5 * (ρ - θ) / 12 := by
  have hw : fourthFrequency (2/5) (1/5) (1/10) ≠ 0 := by norm_num [fourthFrequency]
  rw [curl, (secondComponent_dx θ ρ _ _ _ hw).deriv, (firstComponent_dy θ ρ _ _ _ hw).deriv]
  norm_num [fourthFrequency, fourthDrift, disequilibrium]
  ring

theorem curl_zero_at_both_iff (θ ρ : ℝ) :
    (curl θ ρ (2/5) (1/10) (1/5) = 0 ∧ curl θ ρ (2/5) (1/5) (1/10) = 0) ↔
      θ = 0 ∧ ρ = 0 := by
  rw [curl_at_first_point, curl_at_second_point]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

end Rhone.Diffusion.TwoLocusRecombinationCurl
