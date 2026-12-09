/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusMoran

/-! # Drift bounds for alleles with zero two-locus mutation weights -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset Set

variable {KA KB : ℕ}

theorem eval_margA_mem_unitInterval
    (x : gameteSimplex KA KB) (a : Fin KA) : eval x.val (margA (KB := KB) a) ∈ Icc (0 : ℝ) 1 := by
  simp only [margA, map_sum, eval_X]
  refine ⟨sum_nonneg fun j _ => x.property.1 _, ?_⟩
  calc
    ∑ j, x.val (a, j) ≤ ∑ i, ∑ j, x.val (i, j) :=
      single_le_sum (fun i _ => sum_nonneg fun j _ => x.property.1 _) (mem_univ a)
    _ = 1 := by simpa only [Fintype.sum_prod_type] using x.property.2

theorem eval_margB_mem_unitInterval
    (x : gameteSimplex KA KB) (b : Fin KB) : eval x.val (margB (KA := KA) b) ∈ Icc (0 : ℝ) 1 := by
  simp only [margB, map_sum, eval_X]
  refine ⟨sum_nonneg fun i _ => x.property.1 _, ?_⟩
  calc
    ∑ i, x.val (i, b) ≤ ∑ j, ∑ i, x.val (i, j) :=
      single_le_sum (f := fun j => ∑ i, x.val (i, j))
        (fun j _ => sum_nonneg fun i _ => x.property.1 (i, j)) (mem_univ b)
    _ = ∑ i, ∑ j, x.val (i, j) := sum_comm
    _ = 1 := by simpa only [Fintype.sum_prod_type] using x.property.2

theorem eval_twoLocusGenerator_margA_eq_sum (θA θB ρ : ℝ) (πA : Fin KA → ℝ)
    (πB : Fin KB → ℝ) (i₀ a : Fin KA) (σ : ℝ) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (margA (KB := KB) a)) =
      ∑ j, eval x (twoLocusDrift θA θB ρ πA πB i₀ σ (a, j)) := by
  classical
  rw [eval_twoLocusGenerator_eq_sum]
  have hh (g h : Fin KA × Fin KB) : pderiv g (pderiv h (margA (KB := KB) a)) = 0 := by
    rw [pderiv_margA]
    split_ifs <;> simp
  simp only [hh, map_zero, mul_zero, sum_const_zero, sub_zero, add_zero]
  simp only [pderiv_margA, Fintype.sum_prod_type, apply_ite, map_one, map_zero,
    mul_one, mul_zero]
  rw [sum_comm]
  simp

theorem eval_twoLocusGenerator_margB_eq_sum (θA θB ρ : ℝ) (πA : Fin KA → ℝ)
    (πB : Fin KB → ℝ) (i₀ : Fin KA) (b : Fin KB) (σ : ℝ) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (margB (KA := KA) b)) =
      ∑ i, eval x (twoLocusDrift θA θB ρ πA πB i₀ σ (i, b)) := by
  classical
  rw [eval_twoLocusGenerator_eq_sum]
  have hh (g h : Fin KA × Fin KB) : pderiv g (pderiv h (margB (KA := KA) b)) = 0 := by
    rw [pderiv_margB]
    split_ifs <;> simp
  simp only [hh, map_zero, mul_zero, sum_const_zero, sub_zero, add_zero]
  simp [pderiv_margB, Fintype.sum_prod_type, apply_ite]

private theorem abs_selection_sum_le {G : Type*} [Fintype G] (σ z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1)
    (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) (p : G → Prop) [DecidablePred p] :
    |∑ g, σ * (w g * ((if p g then 1 else 0) - z))| ≤ |σ| * (∑ g, w g) := by
  calc
    _ ≤ ∑ g, |σ * (w g * ((if p g then 1 else 0) - z))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, |σ| * w g := by
      apply sum_le_sum
      intro g _
      have ht : |(if p g then (1 : ℝ) else 0) - z| ≤ 1 := by
        rw [abs_le]
        split_ifs <;> constructor <;> linarith [hz.1, hz.2]
      rw [abs_mul, abs_mul, abs_of_nonneg (hw g), ← mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg _) (hw g))
    _ = _ := by rw [mul_sum]

theorem eval_twoLocusGenerator_margA_zero_weight_bounds
    {θA θB ρ : ℝ} (πA : Fin KA → ℝ) {πB : Fin KB → ℝ} (hπB : ∑ j, πB j = 1)
    (i₀ a : Fin KA) (σ : ℝ) (ha : πA a = 0) (x : gameteSimplex KA KB) :
    let y := eval x.val (margA (KB := KB) a)
    let d := eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (margA (KB := KB) a));
    -(θA + |σ|) * y ≤ d ∧ d ≤ (|σ| - θA) * y := by
  intro y d
  let z := eval x.val (margA (KB := KB) i₀)
  let S := ∑ j, σ * (x.val (a, j) * ((if a = i₀ then 1 else 0) - z))
  have hd : d = -θA * y + S := by
    dsimp only [d]
    rw [eval_twoLocusGenerator_margA_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, map_sub, eval_C, eval_X, sum_add_distrib]
    rw [sum_eval_neutralDrift_row θA θB ρ πA hπB x.property.2 a, ha]
    change θA * (0 - y) + S = _
    ring
  have hS : |S| ≤ |σ| * y := by
    change |S| ≤ |σ| * eval x.val (margA (KB := KB) a)
    simp only [margA, map_sum, eval_X]
    exact abs_selection_sum_le σ z (eval_margA_mem_unitInterval x i₀)
      (fun j => x.val (a, j)) (fun j => x.property.1 _) (fun _ => a = i₀)
  have h := abs_le.mp hS
  rw [hd]
  constructor <;> linarith

theorem eval_twoLocusGenerator_margB_zero_weight_bounds
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} (πB : Fin KB → ℝ) (hπA : ∑ i, πA i = 1)
    (i₀ : Fin KA) (b : Fin KB) (σ : ℝ) (hb : πB b = 0) (x : gameteSimplex KA KB) :
    let y := eval x.val (margB (KA := KA) b)
    let d := eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (margB (KA := KA) b));
    -(θB + |σ|) * y ≤ d ∧ d ≤ (|σ| - θB) * y := by
  intro y d
  let z := eval x.val (margA (KB := KB) i₀)
  let S := ∑ i, σ * (x.val (i, b) * ((if i = i₀ then 1 else 0) - z))
  have hd : d = -θB * y + S := by
    dsimp only [d]
    rw [eval_twoLocusGenerator_margB_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, map_sub, eval_C, eval_X, sum_add_distrib]
    rw [sum_eval_neutralDrift_col θA θB ρ πB hπA x.property.2 b, hb]
    change θB * (0 - y) + S = _
    ring
  have hS : |S| ≤ |σ| * y := by
    change |S| ≤ |σ| * eval x.val (margB (KA := KA) b)
    simp only [margB, map_sum, eval_X]
    exact abs_selection_sum_le σ z (eval_margA_mem_unitInterval x i₀)
      (fun i => x.val (i, b)) (fun i => x.property.1 _) (fun i => i = i₀)
  have h := abs_le.mp hS
  rw [hd]
  constructor <;> linarith

end Rhone.Diffusion
