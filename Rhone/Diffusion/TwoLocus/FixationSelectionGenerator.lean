/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.AllelePolynomial
public import Rhone.Diffusion.TwoLocus.LDRelaxation

/-! # Generator bounds for small-selection fixation perturbations -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset Set

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ}

noncomputable def twoLocusHeterozygosityPolynomial
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) : MvPolynomial (Fin KA × Fin KB) ℝ :=
  f * (1 - f)

noncomputable def twoLocusMarkerLDPolynomial (i : Fin KA) (j : Fin KB) :
    MvPolynomial (Fin KA × Fin KB) ℝ :=
  X (i, j) - margA i * margB j

theorem eval_twoLocusHeterozygosityPolynomial
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusHeterozygosityPolynomial f) = eval x f * (1 - eval x f) := by
  simp [twoLocusHeterozygosityPolynomial]

theorem eval_twoLocusMarkerLDPolynomial
    (i : Fin KA) (j : Fin KB) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusMarkerLDPolynomial i j) = x (i, j) - eval x (margA i) * eval x (margB j) := by
  simp [twoLocusMarkerLDPolynomial]

theorem eval_twoLocusGenerator_margA_zero_mutation
    (hπB : ∑ j, πB j = 1) (a : Fin KA) (x : gameteSimplex KA KB) :
    eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ (margA a)) =
      σ * (eval x.val (margA a) * ((if a = i₀ then 1 else 0) - eval x.val (margA i₀))) := by
  have hn : eval x.val (neutralGenerator 0 θB ρ πA πB (margA a)) = 0 := by
    rw [← show twoLocusGenerator 0 θB ρ πA πB i₀ 0 (margA a) =
      neutralGenerator 0 θB ρ πA πB (margA a) by
      simp [twoLocusGenerator], eval_twoLocusGenerator_margA_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero]
    rw [sum_eval_neutralDrift_row 0 θB ρ πA hπB x.property.2 a, zero_mul]
  rw [twoLocusGenerator, map_add, hn, zero_add, map_mul, eval_C, selDrift_margA]
  simp only [map_mul, map_sub, eval_C]

theorem eval_twoLocusGenerator_margB_zero_mutation
    (hπA : ∑ i, πA i = 1) (b : Fin KB) (x : gameteSimplex KA KB) :
    eval x.val (twoLocusGenerator θA 0 ρ πA πB i₀ σ (margB b)) =
      σ * eval x.val (twoLocusMarkerLDPolynomial i₀ b) := by
  have hn : eval x.val (neutralGenerator θA 0 ρ πA πB (margB b)) = 0 := by
    rw [← show twoLocusGenerator θA 0 ρ πA πB i₀ 0 (margB b) =
      neutralGenerator θA 0 ρ πA πB (margB b) by
      simp [twoLocusGenerator], eval_twoLocusGenerator_margB_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero]
    rw [sum_eval_neutralDrift_col θA 0 ρ πB hπA x.property.2 b, zero_mul]
  rw [twoLocusGenerator, map_add, hn, zero_add, map_mul, eval_C, selDrift_margB]
  simp only [twoLocusMarkerLDPolynomial, mul_comm (margB b)]

theorem abs_eval_twoLocusMarkerLDPolynomial_le_margB_heterozygosity
    (i : Fin KA) (j : Fin KB) (x : gameteSimplex KA KB) :
    |eval x.val (twoLocusMarkerLDPolynomial i j)| ≤
      eval x.val (twoLocusHeterozygosityPolynomial (margB j)) := by
  classical
  let y := eval x.val (margB j)
  let z := eval x.val (margA i)
  let r := x.val (i, j)
  have hy := eval_margB_mem_unitInterval x j
  have hr : 0 ≤ r := x.property.1 _
  have hrY : r ≤ y := by
    simpa only [r, y, margB, map_sum, eval_X] using
      single_le_sum (f := fun k => x.val (k, j)) (fun k _ => x.property.1 (k, j)) (mem_univ i)
  have hrZ : r ≤ z := by
    simpa only [r, z, margA, map_sum, eval_X] using
      single_le_sum (f := fun k => x.val (i, k)) (fun k _ => x.property.1 (i, k)) (mem_univ j)
  have hrow : (∑ k ∈ (univ : Finset (Fin KB)).erase j, x.val (i, k)) + r = z := by
    simpa only [r, z, margA, map_sum, eval_X] using
      (sum_erase_add (s := (univ : Finset (Fin KB))) (fun k => x.val (i, k)) (mem_univ j))
  have htotal : (∑ k ∈ (univ : Finset (Fin KB)).erase j, eval x.val (margB k)) + y = 1 := by
    calc
      _ = ∑ k, eval x.val (margB k) :=
        sum_erase_add (s := (univ : Finset (Fin KB)))
          (fun k => eval x.val (margB k)) (Finset.mem_univ j)
      _ = 1 := sum_eval_margB x.property.2
  have hsum : (∑ k ∈ (univ : Finset (Fin KB)).erase j, x.val (i, k)) ≤
      ∑ k ∈ (univ : Finset (Fin KB)).erase j, eval x.val (margB k) := by
    apply sum_le_sum
    intro k _
    simpa only [margB, map_sum, eval_X] using
      single_le_sum (f := fun a => x.val (a, k)) (fun a _ => x.property.1 (a, k)) (mem_univ i)
  have hrest : z - r ≤ 1 - y := by linarith only [hrow, htotal, hsum]
  rw [eval_twoLocusMarkerLDPolynomial, eval_twoLocusHeterozygosityPolynomial]
  change |r - z * y| ≤ y * (1 - y)
  rw [show r - z * y = (1 - y) * r - y * (z - r) by ring, abs_le]
  have hleft := mul_le_mul_of_nonneg_left hrY (sub_nonneg.mpr hy.2)
  have hright := mul_le_mul_of_nonneg_left hrest hy.1
  have hl0 := mul_nonneg (sub_nonneg.mpr hy.2) hr
  have hr0 := mul_nonneg hy.1 (sub_nonneg.mpr hrZ)
  constructor <;> linarith only [hleft, hright, hl0, hr0]

theorem eval_twoLocusGenerator_markerLD_zero_B_mutation
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (b : Fin KB) (x : gameteSimplex KA KB) :
    eval x.val (twoLocusGenerator θA 0 ρ πA πB i₀ σ (twoLocusMarkerLDPolynomial i₀ b)) =
      -(2 + θA + ρ) * eval x.val (twoLocusMarkerLDPolynomial i₀ b) +
        σ * ((1 - 2 * eval x.val (margA i₀)) * eval x.val (twoLocusMarkerLDPolynomial i₀ b)) := by
  have hNeutral : eval x.val (neutralGenerator θA 0 ρ πA πB (twoLocusMarkerLDPolynomial i₀ b)) =
      -(2 + θA + ρ) * eval x.val (twoLocusMarkerLDPolynomial i₀ b) := by
    simpa only [twoLocusMarkerLDPolynomial, eval_twoLocusMarkerLDPolynomial, margA, margB,
      map_sub, map_mul, map_sum, eval_X, twoLocusGenerator, map_zero, zero_mul, add_zero] using
      twoLocusGenerator_ld_eigenfunction θA 0 ρ hπA hπB i₀ i₀ b x.property.2
  rw [twoLocusGenerator, map_add, hNeutral, map_mul, eval_C]
  congr 1
  unfold twoLocusMarkerLDPolynomial
  rw [map_sub (selDrift i₀), Derivation.leibniz, selDrift_X, selDrift_margA, selDrift_margB]
  simp only [smul_eq_mul, map_sub, map_add, map_mul, eval_X, eq_self, ite_true, map_one]
  ring

private theorem eval_twoLocusGenerator_heterozygosity
    (q : MvPolynomial (Fin KA × Fin KB) ℝ) (x : Fin KA × Fin KB → ℝ)
    (hc : ∀ p : Polynomial ℝ,
      eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C q)) =
        p.derivative.eval (eval x q) * eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ q) +
        p.derivative.derivative.eval (eval x q) * (eval x q * (1 - eval x q))) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (twoLocusHeterozygosityPolynomial q)) =
      (1 - 2 * eval x q) * eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ q) -
        2 * eval x (twoLocusHeterozygosityPolynomial q) := by
  let p : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X)
  have hp : p.eval₂ C q = twoLocusHeterozygosityPolynomial q := by
    simp [p, Polynomial.eval₂_sub, twoLocusHeterozygosityPolynomial]
  have hderiv : p.derivative = 1 - Polynomial.C 2 * Polynomial.X := by
    simp only [p, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, Polynomial.C_ofNat]
    ring
  rw [← hp, hc p, hderiv]
  rw [show p.eval₂ C q = twoLocusHeterozygosityPolynomial q from hp]
  simp [Polynomial.derivative_sub, eval_twoLocusHeterozygosityPolynomial]
  ring

theorem eval_twoLocusGenerator_margA_heterozygosity
    (a : Fin KA) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (twoLocusHeterozygosityPolynomial (margA a))) =
      (1 - 2 * eval x (margA a)) * eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (margA a)) -
        2 * eval x (twoLocusHeterozygosityPolynomial (margA a)) :=
  eval_twoLocusGenerator_heterozygosity (margA a) x (eval_twoLocusGenerator_margAPolynomial a x)

theorem eval_twoLocusGenerator_margB_heterozygosity
    (b : Fin KB) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (twoLocusHeterozygosityPolynomial (margB b))) =
      (1 - 2 * eval x (margB b)) * eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (margB b)) -
        2 * eval x (twoLocusHeterozygosityPolynomial (margB b)) :=
  eval_twoLocusGenerator_heterozygosity (margB b) x (eval_twoLocusGenerator_margBPolynomial b x)

noncomputable def twoLocusAlleleSelectionPolynomial (i₀ a : Fin KA) :
    MvPolynomial (Fin KA × Fin KB) ℝ :=
  margA a * (C (if a = i₀ then 1 else 0) - margA i₀)

theorem eval_twoLocusAlleleSelectionPolynomial (i₀ a : Fin KA) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusAlleleSelectionPolynomial i₀ a) =
      eval x (margA a) * ((if a = i₀ then 1 else 0) - eval x (margA i₀)) := by
  simp [twoLocusAlleleSelectionPolynomial]

theorem abs_eval_twoLocusAlleleSelectionPolynomial_le_heterozygosity
    (i₀ a : Fin KA) (x : gameteSimplex KA KB) :
    |eval x.val (twoLocusAlleleSelectionPolynomial i₀ a)| ≤
      eval x.val (twoLocusHeterozygosityPolynomial (margA a)) := by
  rw [eval_twoLocusAlleleSelectionPolynomial, eval_twoLocusHeterozygosityPolynomial]
  have hy := eval_margA_mem_unitInterval x a
  by_cases ha : a = i₀
  · subst a
    rw [ite_eq_left rfl, abs_of_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]
  · classical
    let v (i : Fin KA) := eval x.val (margA (KB := KB) i)
    have hsum := sum_erase_add (s := (univ : Finset (Fin KA))) v (mem_univ a)
    have hv : ∑ i, v i = 1 := sum_eval_margA x.property.2
    have hle := single_le_sum (s := (univ : Finset (Fin KA)).erase a) (f := v)
      (fun i _ => (eval_margA_mem_unitInterval x i).1)
      (mem_erase.mpr ⟨Ne.symm ha, mem_univ i₀⟩)
    have hz : v i₀ ≤ 1 - v a := by linarith only [hsum, hv, hle]
    rw [ite_eq_right ha, zero_sub, mul_neg, abs_neg,
      abs_of_nonneg (mul_nonneg hy.1 (eval_margA_mem_unitInterval x i₀).1)]
    exact mul_le_mul_of_nonneg_left hz hy.1

theorem eval_twoLocusAlleleSelectionPolynomial_nonneg_of_favored
    (i₀ : Fin KA) (x : gameteSimplex KA KB) :
    0 ≤ eval x.val (twoLocusAlleleSelectionPolynomial i₀ i₀) := by
  rw [eval_twoLocusAlleleSelectionPolynomial, ite_eq_left rfl]
  have hy := eval_margA_mem_unitInterval x i₀
  exact mul_nonneg hy.1 (sub_nonneg.mpr hy.2)

theorem eval_twoLocusAlleleSelectionPolynomial_nonpos_of_other
    {i₀ a : Fin KA} (ha : a ≠ i₀) (x : gameteSimplex KA KB) :
    eval x.val (twoLocusAlleleSelectionPolynomial i₀ a) ≤ 0 := by
  rw [eval_twoLocusAlleleSelectionPolynomial, ite_eq_right ha, zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (eval_margA_mem_unitInterval x a).1
    (neg_nonpos.mpr (eval_margA_mem_unitInterval x i₀).1)

end Rhone.Diffusion
