/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.StationaryMeasure
public import Rhone.Diffusion.WrightFisher.StationaryMomentUniqueness

/-!
# Characterization of the selected Wright stationary measure

Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem integral_wfSelectionMutationGenerator_wrightMeasureSel
    (sigma : ℝ) {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2) (p : ℝ[X]) :
    (∫ x, wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2) = 0 := by
  have hc : Continuous fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x := by
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  rw [integral_wrightMeasureSel_eq_wrightDensitySel sigma h1 h2 _ hc]
  have he (x : ℝ) : wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x = wfGeneratorForces sigma theta1 theta2
        (fun z => p.eval z) x := by
    simp only [wfSelectionMutationGenerator, wfGeneratorForces]
    ring
  simp_rw [he]
  rw [integral_wfGeneratorForces_polynomial_mul_wrightDensitySel sigma h1 h2 p, zero_div]

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem eq_wrightMeasureSel_of_wfSelectionMutation_annihilator
    (sigma : ℝ) {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu : Measure ℝ} [IsProbabilityMeasure mu]
    (hmu : mu (Icc (0 : ℝ) 1)ᶜ = 0)
    (hA : ∀ p : ℝ[X],
      (∫ x, wfSelectionMutationGenerator sigma theta1 theta2
        (fun z => p.eval z) x ∂mu) = 0) :
    mu = wrightMeasureSel sigma theta1 theta2 := by
  have hUnique (s a d : ℝ) (hs : s ≤ 0) (ha : 0 < a) (hd : 0 < d)
      (ρ η : Measure ℝ) (hρprob : IsProbabilityMeasure ρ) (hηprob : IsProbabilityMeasure η)
      (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) (hη : η (Icc (0 : ℝ) 1)ᶜ = 0)
      (hρA : ∀ p : ℝ[X],
        (∫ x, wfSelectionMutationGenerator s a d (fun z => p.eval z) x ∂ρ) = 0)
      (hηA : ∀ p : ℝ[X],
        (∫ x, wfSelectionMutationGenerator s a d (fun z => p.eval z) x ∂η) = 0) : ρ = η := by
    have := hρprob
    have := hηprob
    have hMomentInt (ν : Measure ℝ) (hνprob : IsProbabilityMeasure ν)
        (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) :
        Integrable (fun x : ℝ => x ^ n) ν := by
      have := hνprob
      have hr : ν.restrict (Icc (0 : ℝ) 1) = ν :=
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hν)
      rw [← hr]
      exact (continuous_id.pow n).continuousOn.integrableOn_compact isCompact_Icc
    have hMomentBound (ν : Measure ℝ) (hνprob : IsProbabilityMeasure ν)
        (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) : |∫ x, x ^ n ∂ν| ≤ 1 := by
      have := hνprob
      have hpoint : ∀ᵐ x ∂ν, ‖x ^ n‖ ≤ 1 := by
        filter_upwards [mem_ae_iff.2 hν] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 n)]
        exact pow_le_one₀ hx.1 hx.2
      have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
        (f := fun x : ℝ => x ^ n) hpoint
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
    have hRec (ν : Measure ℝ) (hνprob : IsProbabilityMeasure ν)
        (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0)
        (hνA : ∀ p : ℝ[X],
          (∫ x, wfSelectionMutationGenerator s a d (fun z => p.eval z) x ∂ν) = 0)
        (n : ℕ) :
        (wfMomentRate n + (n : ℝ) * a / 2) *
            ((∫ x, x ^ (n - 1) ∂ν) - ∫ x, x ^ n ∂ν) +
          (-s) * (n : ℝ) * ((∫ x, x ^ (n + 1) ∂ν) - ∫ x, x ^ n ∂ν) -
          (n : ℝ) * d / 2 * (∫ x, x ^ n ∂ν) = 0 := by
      have hi (k : ℕ) := hMomentInt ν hνprob hν k
      have hdown : Integrable (fun x : ℝ =>
          (wfMomentRate n + (n : ℝ) * a / 2) * (x ^ (n - 1) - x ^ n)) ν :=
        ((hi (n - 1)).sub (hi n)).const_mul (wfMomentRate n + (n : ℝ) * a / 2)
      have hup : Integrable (fun x : ℝ => (-s) * (n : ℝ) * (x ^ (n + 1) - x ^ n)) ν :=
        ((hi (n + 1)).sub (hi n)).const_mul ((-s) * (n : ℝ))
      have hkill : Integrable (fun x : ℝ => (n : ℝ) * d / 2 * x ^ n) ν :=
        (hi n).const_mul ((n : ℝ) * d / 2)
      have hsum : Integrable (fun x : ℝ =>
          (wfMomentRate n + (n : ℝ) * a / 2) * (x ^ (n - 1) - x ^ n) +
            (-s) * (n : ℝ) * (x ^ (n + 1) - x ^ n)) ν := hdown.add hup
      have hm := hνA (X ^ n)
      simp_rw [wfSelectionMutationGenerator_monomial] at hm
      rw [integral_sub hsum hkill, integral_add hdown hup,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sub (hi (n - 1)) (hi n), integral_sub (hi (n + 1)) (hi n)] at hm
      exact hm
    let hseq : ℕ → ℝ := fun n => (∫ x, x ^ n ∂ρ) - ∫ x, x ^ n ∂η
    have hzero : hseq 0 = 0 := by simp [hseq]
    have hbounded : ∃ M : ℝ, ∀ n : ℕ, |hseq n| ≤ M := by
      refine ⟨2, fun n => ?_⟩
      change |(∫ x, x ^ n ∂ρ) - ∫ x, x ^ n ∂η| ≤ 2
      calc
        _ ≤ |∫ x, x ^ n ∂ρ| + |∫ x, x ^ n ∂η| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hMomentBound ρ hρprob hρ n) (hMomentBound η hηprob hη n)
        _ = 2 := by ring
    have hrec : ∀ n : ℕ,
        (wfMomentRate n + (n : ℝ) * a / 2) * (hseq (n - 1) - hseq n) +
          (-s) * (n : ℝ) * (hseq (n + 1) - hseq n) -
          (n : ℝ) * d / 2 * hseq n = 0 := by
      intro n
      dsimp [hseq]
      linear_combination hRec ρ hρprob hρ hρA n - hRec η hηprob hη hηA n
    have hz := eq_zero_of_bounded_wfStationaryRecurrence
      (neg_nonneg.mpr hs) ha.le hd hzero hbounded hrec
    apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq hρ hη
    intro n
    exact sub_eq_zero.mp (hz n)
  have := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hν := wrightMeasureSel_Icc_compl sigma theta1 theta2
  have hνA := integral_wfSelectionMutationGenerator_wrightMeasureSel sigma h1 h2
  rcases le_total sigma 0 with hs | hs
  · exact hUnique sigma theta1 theta2 hs h1 h2 mu (wrightMeasureSel sigma theta1 theta2)
      inferInstance inferInstance hmu hν hA hνA
  · let E : ℝ ≃ᵐ ℝ :=
      { toFun := fun x => 1 - x
        invFun := fun x => 1 - x
        left_inv := fun x => by ring
        right_inv := fun x => by ring
        measurable_toFun := (continuous_const.sub continuous_id).measurable
        measurable_invFun := (continuous_const.sub continuous_id).measurable }
    have hRefSupport (ρ : Measure ℝ) (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) :
        ρ.map E (Icc (0 : ℝ) 1)ᶜ = 0 := by
      apply mem_ae_iff.1
      change ∀ᵐ x ∂ρ.map E, x ∈ Icc (0 : ℝ) 1
      rw [E.measurableEmbedding.ae_map_iff]
      filter_upwards [mem_ae_iff.2 hρ] with x hx
      change 0 ≤ 1 - x ∧ 1 - x ≤ 1
      constructor <;> linarith [hx.1, hx.2]
    have hRefA (ρ : Measure ℝ)
        (hρA : ∀ p : ℝ[X],
          (∫ x, wfSelectionMutationGenerator sigma theta1 theta2
            (fun z => p.eval z) x ∂ρ) = 0) (p : ℝ[X]) :
        (∫ x, wfSelectionMutationGenerator (-sigma) theta2 theta1
          (fun z => p.eval z) x ∂ρ.map E) = 0 := by
      rw [integral_map_equiv E]
      change (∫ x, wfSelectionMutationGenerator (-sigma) theta2 theta1
        (fun z => p.eval z) (1 - x) ∂ρ) = 0
      have hp (x : ℝ) : wfSelectionMutationGenerator sigma theta1 theta2
          (fun z => (p.comp (1 - X)).eval z) x =
            wfSelectionMutationGenerator (-sigma) theta2 theta1 (fun z => p.eval z) (1 - x) := by
        simpa only [eval_comp, eval_sub, eval_one, eval_X] using
          wfSelectionMutationGenerator_reflect sigma theta1 theta2 p x
      simp_rw [← hp]
      exact hρA (p.comp (1 - X))
    have hEq : mu.map E = (wrightMeasureSel sigma theta1 theta2).map E :=
      hUnique (-sigma) theta2 theta1 (neg_nonpos.mpr hs) h2 h1
        (mu.map E) ((wrightMeasureSel sigma theta1 theta2).map E) inferInstance inferInstance
        (hRefSupport mu hmu) (hRefSupport _ hν) (hRefA mu hA) (hRefA _ hνA)
    exact E.map_measurableEquiv_injective hEq

end Rhone.Diffusion
