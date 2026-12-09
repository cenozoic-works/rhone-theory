/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.TwoLocusGenerator
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Row and column quadratic mean errors -/
public section
namespace Rhone.Diffusion
open MeasureTheory Filter Set
open scoped Topology

theorem twoLocus_rowColumn_quadratic_mean_le {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin 2 × Fin 2 → ℝ) (hX : Measurable X)
    (hmem : ∀ᵐ ω ∂μ, X ω ∈ Rhone.Diffusion.gameteSimplex 2 2)
    (z : Fin 2 × Fin 2 → ℝ) (hz : z ∈ Rhone.Diffusion.gameteSimplex 2 2) :
    Integrable (fun ω => ∑ g : Fin 2 × Fin 2, (X ω g - z g) ^ 2) μ ∧
      Integrable (fun ω => ∑ j : Fin 2, X ω (0, j)) μ ∧
      Integrable (fun ω => ∑ i : Fin 2, X ω (i, 1)) μ ∧
      ((∫ ω, (∑ j : Fin 2, X ω (0, j)) ∂μ) - ∑ j : Fin 2, z (0, j)) ^ 2 ≤
        2 * (∫ ω, (∑ g : Fin 2 × Fin 2, (X ω g - z g) ^ 2) ∂μ) ∧
      ((∫ ω, (∑ i : Fin 2, X ω (i, 1)) ∂μ) - ∑ i : Fin 2, z (i, 1)) ^ 2 ≤
        2 * (∫ ω, (∑ g : Fin 2 × Fin 2, (X ω g - z g) ^ 2) ∂μ) := by
  classical
  let G := Fin 2 × Fin 2
  let Y : (G → ℝ) → ℝ := fun x => ∑ j : Fin 2, x (0, j)
  let B : (G → ℝ) → ℝ := fun x => ∑ i : Fin 2, x (i, 1)
  let A : (G → ℝ) → ℝ := fun x => ∑ g : G, (x g - z g) ^ 2
  have hYc : Continuous Y := by dsimp only [Y]; fun_prop
  have hBc : Continuous B := by dsimp only [B]; fun_prop
  have hAc : Continuous A := by dsimp only [A]; fun_prop
  have hYunit : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, Y x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨Finset.sum_nonneg fun j _ => hx.1 _, ?_⟩
    calc
      Y x ≤ ∑ i : Fin 2, ∑ j : Fin 2, x (i, j) := by
        change (∑ j : Fin 2, x (0, j)) ≤ ∑ i : Fin 2, ∑ j : Fin 2, x (i, j)
        exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hx.1 (i, j))
          (Finset.mem_univ (0 : Fin 2))
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
  have hBunit : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, B x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨Finset.sum_nonneg fun i _ => hx.1 _, ?_⟩
    calc
      B x ≤ ∑ k : Fin 2, ∑ i : Fin 2, x (i, k) := by
        change (∑ i : Fin 2, x (i, 1)) ≤ ∑ k : Fin 2, ∑ i : Fin 2, x (i, k)
        exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => hx.1 (i, k))
          (Finset.mem_univ (1 : Fin 2))
      _ = 1 := by
        rw [Finset.sum_comm]
        simpa only [Fintype.sum_prod_type] using hx.2
  have hcoord (x : G → ℝ) (hx : x ∈ Rhone.Diffusion.gameteSimplex 2 2) (g : G) :
      x g ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1 g, (Finset.single_le_sum (fun a _ => hx.1 a) (Finset.mem_univ g)).trans_eq hx.2⟩
  have hAbs (x : G → ℝ) (hx : x ∈ Rhone.Diffusion.gameteSimplex 2 2) (g : G) :
      |x g - z g| ≤ 1 := by
    have hxg := hcoord x hx g
    have hzg := hcoord z hz g
    apply abs_le.mpr
    constructor <;> linarith only [hxg.1, hxg.2, hzg.1, hzg.2]
  have hA0 (x : G → ℝ) : 0 ≤ A x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAb : ∀ᵐ ω ∂μ, ‖A (X ω)‖ ≤ 4 := by
    filter_upwards [hmem] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hA0 _)]
    calc
      A (X ω) ≤ ∑ _ : G, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro g _
        simpa only [sq_abs, one_pow] using
          pow_le_pow_left₀ (abs_nonneg (X ω g - z g)) (hAbs _ hω g) 2
      _ = 4 := by simp [G]
  have hAI : Integrable (fun ω => A (X ω)) μ :=
    Integrable.of_bound (hAc.measurable.comp hX).aestronglyMeasurable 4 hAb
  have hUnitI (L : (G → ℝ) → ℝ) (hL : Continuous L)
      (hLu : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, L x ∈ Icc (0 : ℝ) 1) :
      Integrable (fun ω => L (X ω)) μ := by
    refine Integrable.of_bound (hL.measurable.comp hX).aestronglyMeasurable 1 ?_
    filter_upwards [hmem] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hLu _ hω).1]
    exact (hLu _ hω).2
  have hLI (L : (G → ℝ) → ℝ) (hL : Continuous L)
      (hLu : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, L x ∈ Icc (0 : ℝ) 1) :
      MemLp (fun ω => L (X ω) - L z) 2 μ := by
    refine MemLp.of_bound ((hL.measurable.comp hX).sub_const (L z)).aestronglyMeasurable 1 ?_
    filter_upwards [hmem] with ω hω
    have hωL := hLu _ hω
    have hzL := hLu _ hz
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith only [hωL.1, hωL.2, hzL.1, hzL.2]
  have hJensen (f : Ω → ℝ) (hf : MemLp f 2 μ) :
      (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
    have hv := ProbabilityTheory.variance_nonneg f μ
    rw [ProbabilityTheory.variance_eq_sub hf] at hv
    simpa only [Pi.pow_apply] using sub_nonneg.mp hv
  have hRow (x : G → ℝ) : (Y x - Y z) ^ 2 ≤ 2 * A x := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin 2 => x (0, j) - z (0, j)) (fun _ => (1 : ℝ))
    have hcs' : (∑ j : Fin 2, (x (0, j) - z (0, j))) ^ 2 ≤
        2 * ∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2 := by
      simpa [mul_comm] using hcs
    have hs : (∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2) ≤ A x := by
      have he : (∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2) ≤
          ∑ i : Fin 2, ∑ j : Fin 2, (x (i, j) - z (i, j)) ^ 2 := Finset.single_le_sum
        (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
          Finset.sum_nonneg fun j _ => sq_nonneg (x (i, j) - z (i, j)))
        (Finset.mem_univ (0 : Fin 2))
      change (∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2) ≤
        ∑ g : Fin 2 × Fin 2, (x g - z g) ^ 2
      rw [Fintype.sum_prod_type]
      exact he
    have hsub : Y x - Y z = ∑ j : Fin 2, (x (0, j) - z (0, j)) := by
      simp only [Y, Finset.sum_sub_distrib]
    rw [hsub]
    exact hcs'.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hCol (x : G → ℝ) : (B x - B z) ^ 2 ≤ 2 * A x := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 2 => x (i, 1) - z (i, 1)) (fun _ => (1 : ℝ))
    have hcs' : (∑ i : Fin 2, (x (i, 1) - z (i, 1))) ^ 2 ≤
        2 * ∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2 := by
      simpa [mul_comm] using hcs
    have hs : (∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2) ≤ A x := by
      have he : (∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2) ≤
          ∑ j : Fin 2, ∑ i : Fin 2, (x (i, j) - z (i, j)) ^ 2 := Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
          Finset.sum_nonneg fun i _ => sq_nonneg (x (i, j) - z (i, j)))
        (Finset.mem_univ (1 : Fin 2))
      rw [Finset.sum_comm] at he
      change (∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2) ≤
        ∑ g : Fin 2 × Fin 2, (x g - z g) ^ 2
      rw [Fintype.sum_prod_type]
      exact he
    have hsub : B x - B z = ∑ i : Fin 2, (x (i, 1) - z (i, 1)) := by
      simp only [B, Finset.sum_sub_distrib]
    rw [hsub]
    exact hcs'.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hYi := hUnitI Y hYc hYunit
  have hBi := hUnitI B hBc hBunit
  have hYLp := hLI Y hYc hYunit
  have hBLp := hLI B hBc hBunit
  have hMeanBound (L : (G → ℝ) → ℝ) (hI : Integrable (fun ω => L (X ω)) μ)
      (hLp : MemLp (fun ω => L (X ω) - L z) 2 μ)
      (hPoint : ∀ x, (L x - L z) ^ 2 ≤ 2 * A x) :
      ((∫ ω, L (X ω) ∂μ) - L z) ^ 2 ≤ 2 * ∫ ω, A (X ω) ∂μ := by
    have he : (∫ ω, (L (X ω) - L z) ∂μ) = (∫ ω, L (X ω) ∂μ) - L z := by
      rw [integral_sub (f := fun ω : Ω => L (X ω)) (g := fun _ : Ω => L z)
        hI (integrable_const (L z))]
      simp
    have hj := hJensen (fun ω => L (X ω) - L z) hLp
    rw [he] at hj
    have hineq := integral_mono_ae hLp.integrable_sq (hAI.const_mul 2)
      (Eventually.of_forall fun ω => hPoint (X ω))
    rw [integral_const_mul] at hineq
    exact hj.trans hineq
  exact ⟨hAI, hYi, hBi, hMeanBound Y hYi hYLp hRow, hMeanBound B hBi hBLp hCol⟩

end Rhone.Diffusion
