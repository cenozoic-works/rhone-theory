/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusGenerator
public import Rhone.Diffusion.TwoLocus.RecombinationCurl
public import Mathlib.Algebra.BigOperators.Fin

/-! # The one-form of the symmetric two-locus generator in simplex coordinates -/

@[expose] public section

namespace Rhone.Diffusion.TwoLocusRecombinationCurl

open MvPolynomial

def chartPoint (x y z : ℝ) (g : Fin 2 × Fin 2) : ℝ :=
  if g.1 = 0 then (if g.2 = 0 then x else y)
  else if g.2 = 0 then z else fourthFrequency x y z

theorem chartPoint_total (x y z : ℝ) : ∑ g, chartPoint x y z g = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, chartPoint, fourthFrequency]

theorem chartPoint_pos (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < fourthFrequency x y z) (g : Fin 2 × Fin 2) :
    0 < chartPoint x y z g := by
  unfold chartPoint
  split_ifs <;> assumption

noncomputable def neutralDriftAt (θ ρ x y z : ℝ) (g : Fin 2 × Fin 2) : ℝ :=
  eval (chartPoint x y z) (neutralDrift θ θ ρ (fun _ => 1/2) (fun _ => 1/2) g)

theorem neutralDriftAt_first (θ ρ x y z : ℝ) :
    neutralDriftAt θ ρ x y z (0, 0) = firstDrift θ ρ x y z := by
  simp [neutralDriftAt, neutralDrift, chartPoint, margA, margB, Fin.sum_univ_two,
    firstDrift, disequilibrium, fourthFrequency]
  ring

theorem neutralDriftAt_second (θ ρ x y z : ℝ) :
    neutralDriftAt θ ρ x y z (0, 1) = secondDrift θ ρ x y z := by
  simp [neutralDriftAt, neutralDrift, chartPoint, margA, margB, Fin.sum_univ_two,
    secondDrift, disequilibrium, fourthFrequency]
  ring

theorem neutralDriftAt_fourth (θ ρ x y z : ℝ) :
    neutralDriftAt θ ρ x y z (1, 1) = fourthDrift θ ρ x y z := by
  simp [neutralDriftAt, neutralDrift, chartPoint, margA, margB, Fin.sum_univ_two,
    fourthDrift, disequilibrium, fourthFrequency]
  ring

theorem generator_oneForm_first (θ ρ x y z : ℝ) :
    firstComponent θ ρ x y z =
      neutralDriftAt θ ρ x y z (0, 0) / x -
        neutralDriftAt θ ρ x y z (1, 1) / fourthFrequency x y z := by
  rw [neutralDriftAt_first, neutralDriftAt_fourth, firstComponent]

theorem generator_oneForm_second (θ ρ x y z : ℝ) :
    secondComponent θ ρ x y z =
      neutralDriftAt θ ρ x y z (0, 1) / y -
        neutralDriftAt θ ρ x y z (1, 1) / fourthFrequency x y z := by
  rw [neutralDriftAt_second, neutralDriftAt_fourth, secondComponent]

noncomputable def generatorCurl (θ ρ x y z : ℝ) : ℝ :=
  deriv (fun t => neutralDriftAt θ ρ t y z (0, 1) / y -
    neutralDriftAt θ ρ t y z (1, 1) / fourthFrequency t y z) x -
  deriv (fun t => neutralDriftAt θ ρ x t z (0, 0) / x -
    neutralDriftAt θ ρ x t z (1, 1) / fourthFrequency x t z) y

theorem generatorCurl_eq_curl (θ ρ x y z : ℝ) :
    generatorCurl θ ρ x y z = curl θ ρ x y z := by
  unfold generatorCurl curl
  simp_rw [← generator_oneForm_first, ← generator_oneForm_second]

theorem generatorCurl_interior_witness (θ ρ : ℝ) (h : θ ≠ 0 ∨ ρ ≠ 0) :
    ∃ x y z : ℝ, (∀ g, 0 < chartPoint x y z g) ∧ generatorCurl θ ρ x y z ≠ 0 := by
  by_cases hfirst : curl θ ρ (2/5) (1/10) (1/5) = 0
  · refine ⟨2/5, 1/5, 1/10, chartPoint_pos _ _ _ ?_ ?_ ?_ ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num [fourthFrequency]
    · rw [generatorCurl_eq_curl]
      intro hsecond
      obtain ⟨hθ, hρ⟩ := (curl_zero_at_both_iff θ ρ).mp ⟨hfirst, hsecond⟩
      exact h.elim (fun hne => hne hθ) (fun hne => hne hρ)
  · refine ⟨2/5, 1/10, 1/5, chartPoint_pos _ _ _ ?_ ?_ ?_ ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num [fourthFrequency]
    · rwa [generatorCurl_eq_curl]

end Rhone.Diffusion.TwoLocusRecombinationCurl
