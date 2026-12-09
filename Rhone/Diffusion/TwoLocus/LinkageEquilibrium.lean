/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LDRecombinationBound
public import Rhone.Diffusion.TwoLocus.RecombinationPathLawKernel
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Actual strong-recombination linkage disequilibrium concentration. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction Matrix

/-- Source: durrett2008, Thm 8.9, eq. (8.9), pp. 326–327. -/
theorem twoLocus_neutral_linkage_equilibrium_kernel_exists :
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
    ∃ K : ProbabilityTheory.Kernel (ℝ≥0 × gameteSimplex 2 2)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2,
        (IsProbabilityMeasure (K (rho, z0)) ∧
      (∀ᵐ w ∂(K (rho, z0)), w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
      (∀ᵐ w ∂(K (rho, z0)), ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (rho : ℝ) (fun _ => (1 / 2 : ℝ))
                (fun _ => (1 / 2 : ℝ)) (0 : Fin 2) 0 f)) *
              h (fun l => w (r l)) ∂(K (rho, z0))) = 0))) ∧
      (∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2, ∀ t : ℝ≥0,
        Integrable (fun w => D (w t) ^ 2) (K (rho, z0)) ∧
          (∫ w, D (w t) ^ 2 ∂K (rho, z0)) ≤
            Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ)) *
                D (z0 : Fin 2 × Fin 2 → ℝ) ^ 2 +
              ((5 / 8 : ℝ) / (6 + 2 * (rho : ℝ))) *
                (1 - Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ)))) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ eps : ℝ, 0 < eps →
        ∀ᶠ rho : ℝ≥0 in Filter.atTop, ∀ z0 : gameteSimplex 2 2,
          (∫ w, D (w t) ^ 2 ∂K (rho, z0)) < eps)
 := by
  classical
  let G := Fin 2 × Fin 2
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
  let pi : Fin 2 → ℝ := fun _ => 1 / 2
  have hPi0 : ∀ i, 0 ≤ pi i := by intro i; norm_num [pi]
  have hPi : ∑ i : Fin 2, pi i = 1 := by norm_num [pi, Fin.sum_univ_two]
  obtain ⟨K, hK⟩ := twoLocus_recombination_pathLaw_kernel_exists
    (KA := 2) (KB := 2) (thetaA := 0) (thetaB := 0)
    (piA := pi) (piB := pi) (by norm_num) (by norm_num) hPi0 hPi0 hPi hPi (0 : Fin 2) 0
  have hBound (rho : ℝ≥0) (z0 : gameteSimplex 2 2) (t : ℝ≥0) :=
    twoLocus_ld_secondMoment_recombination_bound rho.property (0 : Fin 2) (hK rho z0) t
  refine ⟨K, ?_, ?_, ?_⟩
  · intro rho z0
    simpa only [pi] using hK rho z0
  · intro rho z0 t
    convert! hBound rho z0 t using 1
  · intro t ht eps heps
    have ht' : 0 < (t : ℝ) := ht
    have hCont : Continuous (fun z : G → ℝ => D z ^ 2) := by dsimp [D]; fun_prop
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hCont.continuousOn
    let g : ℝ≥0 → ℝ := fun rho =>
      |C| * Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ)) +
        (5 / 8 : ℝ) / (6 + 2 * (rho : ℝ))
    have hr : Tendsto (fun rho : ℝ≥0 => (rho : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hl : Tendsto (fun rho : ℝ≥0 => 6 + 2 * (rho : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 6 (hr.const_mul_atTop (by norm_num))
    have he : Tendsto (fun rho : ℝ≥0 =>
        Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ))) atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.atTop_mul_const ht')
      convert! hh using 1
      ext rho
      simp only [Function.comp_def, neg_mul]
    have hi : Tendsto (fun rho : ℝ≥0 =>
        (5 / 8 : ℝ) / (6 + 2 * (rho : ℝ))) atTop (𝓝 0) := by
      convert! (tendsto_inv_atTop_zero.comp hl).const_mul (5 / 8 : ℝ) using 1
      simp only [div_eq_mul_inv, mul_zero]
    have hg : Tendsto g atTop (𝓝 0) := by
      simpa only [g, mul_zero, add_zero] using (he.const_mul |C|).add hi
    have htail : ∀ᶠ rho : ℝ≥0 in atTop, g rho < eps :=
      hg.eventually (eventually_lt_nhds heps)
    filter_upwards [htail] with rho htailrho
    intro z0
    have hInit : D (z0 : G → ℝ) ^ 2 ≤ |C| := by
      have hh := (hC (z0 : G → ℝ) z0.property).trans (le_abs_self C)
      calc
        D (z0 : G → ℝ) ^ 2 ≤ ‖D (z0 : G → ℝ) ^ 2‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        _ ≤ |C| := hh
    have hlam : 0 < 6 + 2 * (rho : ℝ) := by positivity
    have hcoef : 0 ≤ (5 / 8 : ℝ) / (6 + 2 * (rho : ℝ)) := by positivity
    have hExp : 0 ≤ Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ)) := (Real.exp_pos _).le
    have hh := (hBound rho z0 t).2
    have hle : (∫ w, D (w t) ^ 2 ∂K (rho, z0)) ≤ g rho := by
      apply hh.trans
      dsimp only [g]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left hInit hExp).trans_eq (mul_comm _ _)
      · exact mul_le_of_le_one_right hcoef (sub_le_self _ hExp)
    exact hle.trans_lt htailrho

end Rhone.Diffusion
