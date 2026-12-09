/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.ScaledLDVarianceBound
public import Rhone.Diffusion.TwoLocus.LinkageEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Sharp recombination scale of actual linkage disequilibrium variance. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset NormedSpace
open scoped NNReal BoundedContinuousFunction Matrix

/--
Source: durrett2008, Thm 8.9,
eq. (8.9), pp. 326–327. -/
theorem twoLocus_neutral_scaled_ld_variance_kernel_exists :
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z =>
      z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
    let U : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z =>
      (∑ b, z (0, b)) * (1 - ∑ b, z (0, b)) *
        (∑ a, z (a, 0)) * (1 - ∑ a, z (a, 0))
    ∃ K : ProbabilityTheory.Kernel (ℝ≥0 × gameteSimplex 2 2)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2,
        IsProbabilityMeasure (K (rho, z0)) ∧
        (∀ᵐ w ∂K (rho, z0), w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
        (∀ᵐ w ∂K (rho, z0), ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
        (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
          ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
            (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 (rho : ℝ) (fun _ => (1 / 2 : ℝ))
                  (fun _ => (1 / 2 : ℝ)) (0 : Fin 2) 0 f)) *
                h (fun l => w (r l)) ∂K (rho, z0)) = 0)) ∧
      (∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2, ∀ t : ℝ≥0,
        Integrable (fun w => D (w t)) (K (rho, z0)) ∧
          Integrable (fun w => D (w t) ^ 2) (K (rho, z0))) ∧
      (∀ rho : ℝ≥0, 8 ≤ (rho : ℝ) → ∀ z0 : gameteSimplex 2 2, ∀ t : ℝ≥0,
        |(rho : ℝ) * (∫ w, D (w t) ^ 2 ∂K (rho, z0)) -
            Real.exp (-4 * (t : ℝ)) * U (z0 : Fin 2 × Fin 2 → ℝ)| ≤
        ((((rho : ℝ) + 17) / 16) * Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ)) +
          Real.exp (-(10 + (rho : ℝ)) * (t : ℝ)) +
          17 / (8 * (6 + 2 * (rho : ℝ))) + 2 / (10 + (rho : ℝ)) + 5 / (4 * (6 + (rho : ℝ))))) ∧
      (∀ delta : ℝ≥0, 0 < delta → ∀ eps : ℝ, 0 < eps →
        ∀ᶠ rho : ℝ≥0 in Filter.atTop, ∀ z0 : gameteSimplex 2 2,
          ∀ t : ℝ≥0, delta ≤ t →
            |(rho : ℝ) * (∫ w, D (w t) ^ 2 ∂K (rho, z0)) -
                Real.exp (-4 * (t : ℝ)) * U (z0 : Fin 2 × Fin 2 → ℝ)| < eps) ∧
      (∃ zLE : gameteSimplex 2 2,
        ((zLE : Fin 2 × Fin 2 → ℝ) = fun _ => (1 / 4 : ℝ)) ∧
        D (zLE : Fin 2 × Fin 2 → ℝ) = 0 ∧
        U (zLE : Fin 2 × Fin 2 → ℝ) = (1 / 16 : ℝ) ∧
        ∀ t : ℝ≥0,
          (∀ rho : ℝ≥0, (∫ w, D (w t) ∂K (rho, zLE)) = 0) ∧
          (0 < t → Filter.Tendsto
            (fun rho : ℝ≥0 => (rho : ℝ) * (∫ w, D (w t) ^ 2 ∂K (rho, zLE)))
            Filter.atTop (𝓝 (Real.exp (-4 * (t : ℝ)) / 16))) ∧
          (0 < t → 0 < Real.exp (-4 * (t : ℝ)) / 16)) := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
  let U : (G → ℝ) → ℝ := fun z => (∑ b, z (0, b)) * (1 - ∑ b, z (0, b)) *
    (∑ a, z (a, 0)) * (1 - ∑ a, z (a, 0))
  obtain ⟨K, hK, _, _⟩ := twoLocus_neutral_linkage_equilibrium_kernel_exists
  have hMom (rho : ℝ≥0) (z0 : gameteSimplex 2 2) (t : ℝ≥0) :
      Integrable (fun w : E => D (w t)) (K (rho, z0)) ∧
        Integrable (fun w : E => D (w t) ^ 2) (K (rho, z0)) := by
    have : IsProbabilityMeasure (K (rho, z0)) := (hK rho z0).1
    have hc : Continuous D := by dsimp [D]; fun_prop
    obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨?_, ?_⟩
    · apply Integrable.of_bound (hc.comp (continuous_eval_const t)).aestronglyMeasurable |B|
      filter_upwards [(hK rho z0).2.2.1] with w hw
      exact (hB _ (hw t)).trans (le_abs_self B)
    · exact (twoLocus_ld_secondMoment_recombination_bound rho.property
        (0 : Fin 2) (hK rho z0) t).1
  have hSharp (rho : ℝ≥0) (hrho : 8 ≤ (rho : ℝ)) (z0 : gameteSimplex 2 2) (t : ℝ≥0) :=
    (twoLocus_scaled_ld_secondMoment_error_bound hrho (0 : Fin 2) (hK rho z0) t).2
  have hTail (delta : ℝ≥0) (hdelta : 0 < delta) (eps : ℝ) (heps : 0 < eps) :
      ∀ᶠ rho : ℝ≥0 in atTop, ∀ z0 : gameteSimplex 2 2, ∀ t : ℝ≥0, delta ≤ t →
        |(rho : ℝ) * (∫ w : E, D (w t) ^ 2 ∂K (rho, z0)) -
          Real.exp (-4 * (t : ℝ)) * U (z0 : G → ℝ)| < eps := by
    have hd : 0 < (delta : ℝ) := hdelta
    have hr : Tendsto (fun rho : ℝ≥0 => (rho : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hl : Tendsto (fun rho : ℝ≥0 => 6 + 2 * (rho : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 6 (hr.const_mul_atTop (by norm_num))
    have hn : Tendsto (fun rho : ℝ≥0 => 10 + (rho : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 10 hr
    have hz : Tendsto (fun rho : ℝ≥0 => 6 + (rho : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 6 hr
    have hplain : Tendsto (fun rho : ℝ≥0 =>
        Real.exp (-(2 * (delta : ℝ)) * (rho : ℝ))) atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hr.const_mul_atTop (by positivity : 0 < 2 * (delta : ℝ)))
      convert! hh using 1
      ext rho
      simp only [Function.comp_def, neg_mul]
    have hpoly : Tendsto (fun rho : ℝ≥0 => (rho : ℝ) *
        Real.exp (-(2 * (delta : ℝ)) * (rho : ℝ))) atTop (𝓝 0) := by
      have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        1 (2 * (delta : ℝ)) (by positivity)).comp hr
      convert! hh using 1
      ext rho
      simp only [Function.comp_def, Real.rpow_one]
    have he1 : Tendsto (fun rho : ℝ≥0 => (((rho : ℝ) + 17) / 16) *
        Real.exp (-(6 + 2 * (rho : ℝ)) * (delta : ℝ))) atTop (𝓝 0) := by
      have hh := ((hpoly.add (hplain.const_mul 17)).const_mul
        (Real.exp (-6 * (delta : ℝ)) / 16))
      convert! hh using 1
      · ext rho
        rw [show -(6 + 2 * (rho : ℝ)) * (delta : ℝ) =
          -6 * (delta : ℝ) + -(2 * (delta : ℝ)) * (rho : ℝ) by ring, Real.exp_add]
        ring
      · norm_num
    have he2 : Tendsto (fun rho : ℝ≥0 =>
        Real.exp (-(10 + (rho : ℝ)) * (delta : ℝ))) atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_const hd)
      convert! hh using 1
      ext rho
      simp only [Function.comp_def, neg_mul]
    have hi1 : Tendsto (fun rho : ℝ≥0 => 17 / (8 * (6 + 2 * (rho : ℝ)))) atTop (𝓝 0) := by
      convert! (tendsto_inv_atTop_zero.comp hl).const_mul (17 / 8 : ℝ) using 1
      · ext rho
        simp only [Function.comp_def, div_eq_mul_inv, mul_inv_rev]
        ring
      · simp only [mul_zero]
    have hi2 : Tendsto (fun rho : ℝ≥0 => 2 / (10 + (rho : ℝ))) atTop (𝓝 0) := by
      convert! (tendsto_inv_atTop_zero.comp hn).const_mul (2 : ℝ) using 1
      simp only [mul_zero]
    have hi3 : Tendsto (fun rho : ℝ≥0 => 5 / (4 * (6 + (rho : ℝ)))) atTop (𝓝 0) := by
      convert! (tendsto_inv_atTop_zero.comp hz).const_mul (5 / 4 : ℝ) using 1
      · ext rho
        simp only [Function.comp_def, div_eq_mul_inv, mul_inv_rev]
        ring
      · simp only [mul_zero]
    let B : ℝ≥0 → ℝ := fun rho =>
      (((rho : ℝ) + 17) / 16) * Real.exp (-(6 + 2 * (rho : ℝ)) * (delta : ℝ)) +
        Real.exp (-(10 + (rho : ℝ)) * (delta : ℝ)) +
        17 / (8 * (6 + 2 * (rho : ℝ))) + 2 / (10 + (rho : ℝ)) + 5 / (4 * (6 + (rho : ℝ)))
    have hB : Tendsto B atTop (𝓝 0) := by
      simpa only [B, add_zero] using (((he1.add he2).add hi1).add hi2).add hi3
    have hsmall : ∀ᶠ rho : ℝ≥0 in atTop, B rho < eps :=
      hB.eventually (eventually_lt_nhds heps)
    filter_upwards [hsmall, hr.eventually (eventually_ge_atTop (8 : ℝ))] with rho hs hrho
    intro z0 t ht
    have ht' : (delta : ℝ) ≤ (t : ℝ) := ht
    have heA : Real.exp (-(6 + 2 * (rho : ℝ)) * (t : ℝ)) ≤
        Real.exp (-(6 + 2 * (rho : ℝ)) * (delta : ℝ)) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht' (by linarith))
    have heB : Real.exp (-(10 + (rho : ℝ)) * (t : ℝ)) ≤
        Real.exp (-(10 + (rho : ℝ)) * (delta : ℝ)) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht' (by linarith))
    have hm := mul_le_mul_of_nonneg_left heA
      (by positivity : 0 ≤ ((rho : ℝ) + 17) / 16)
    have hb := hSharp rho hrho z0 t
    apply hb.trans_lt
    apply lt_of_le_of_lt _ hs
    dsimp only [B]
    linarith
  let z : G → ℝ := fun _ => 1 / 4
  have hz : z ∈ gameteSimplex 2 2 := by
    constructor
    · intro g
      norm_num [z]
    · norm_num [z, Fintype.sum_prod_type, Fin.sum_univ_two]
  let zLE : gameteSimplex 2 2 := ⟨z, hz⟩
  have hD : D (zLE : G → ℝ) = 0 := by norm_num [D, zLE, z, Fin.sum_univ_two]
  have hU : U (zLE : G → ℝ) = (1 / 16 : ℝ) := by
    norm_num [U, zLE, z, Fin.sum_univ_two]
  have hMean (rho : ℝ≥0) (t : ℝ≥0) : (∫ w : E, D (w t) ∂K (rho, zLE)) = 0 := by
    have : IsProbabilityMeasure (K (rho, zLE)) := (hK rho zLE).1
    have hPi : ∑ i : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
    have hh := twoLocus_ld_history_relaxation (thetaA := 0) (thetaB := 0)
      (by norm_num) (by norm_num) rho.property hPi hPi (0 : Fin 2) (0 : Fin 2) (0 : Fin 2)
      (hK rho zLE) 0 t (by positivity) 0 Fin.elim0 (fun l => l.elim0)
      (BoundedContinuousFunction.const _ 1)
    have hinit : (∫ w : E, D (w 0) ∂K (rho, zLE)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [(hK rho zLE).2.1] with w hw
      change D (w 0) = 0
      rw [hw, hD]
    have hh' : (∫ w : E, D (w t) ∂K (rho, zLE)) =
        Real.exp (-(2 + 0 + 0 + (rho : ℝ)) * ((t : ℝ) - 0)) *
          (∫ w : E, D (w 0) ∂K (rho, zLE)) := by
      convert! hh using 1 <;> simp [D] <;> rfl
    rw [hinit, mul_zero] at hh'
    exact hh'
  refine ⟨K, hK, hMom, ?_, hTail, zLE, rfl, hD, hU, ?_⟩
  · intro rho hrho z0 t
    exact hSharp rho hrho z0 t
  · intro t
    refine ⟨fun rho => hMean rho t, ?_, ?_⟩
    · intro ht
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      filter_upwards [hTail t ht eps heps] with rho hrho
      have hh := hrho zLE t le_rfl
      rw [Real.dist_eq]
      convert! hh using 1
      simp only [D, hU, div_eq_mul_inv, one_mul]
      rfl
    · intro ht
      positivity

end Rhone.Diffusion
