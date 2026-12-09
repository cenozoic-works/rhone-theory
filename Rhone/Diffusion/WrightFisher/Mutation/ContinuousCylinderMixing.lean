/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialCylinderMixing

/-!
# Continuous mutation observables mix uniformly over finite past cylinders -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem wrightFisherMutation_continuous_cylinder_uniform_mixing
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) {eps : ℝ} (heps : 0 < eps) :
    ∃ T : ℝ≥0, ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P →
      ∀ s u : ℝ≥0, T ≤ u → ∀ k : ℕ, ∀ r : Fin k → ℝ≥0,
      (∀ j, r j ≤ s) → ∀ h : (Fin k → ℝ) →ᵇ ℝ, ‖h‖ ≤ 1 →
      |(∫ w, f (w (s + u)) * h (fun j => w (r j)) ∂P) -
        (∫ z, f z ∂ProbabilityTheory.betaMeasure a b) *
          ∫ w, h (fun j => w (r j)) ∂P| < eps := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
  have hib (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (eps / 3) (by positivity)
  have hcloseB : |(∫ z, p.eval z ∂beta) - ∫ z, f z ∂beta| ≤ eps / 3 := by
    rw [← integral_sub (hib (fun z => p.eval z) p.continuous) (hib f hf)]
    have hh := norm_integral_le_of_norm_le_const (μ := beta) (C := eps / 3)
      (f := fun z : ℝ => p.eval z - f z) (by
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with z hz
        rw [Real.norm_eq_abs]
        exact (hp z hz).le)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  obtain ⟨K, hK, hbound⟩ := wrightFisherMutation_polynomial_cylinder_mixing_bound ha hb p
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hpos : 0 < (a + b) / 2 := by positivity
  have hexp : Tendsto (fun t : ℝ≥0 => Real.exp (-(a + b) * (t : ℝ) / 2)) atTop
      (nhds (0 : ℝ)) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const hpos) using 1
    funext t
    congr 1
    ring
  have hlim : Tendsto (fun t : ℝ≥0 => K * Real.exp (-(a + b) * (t : ℝ) / 2)) atTop
      (nhds (0 : ℝ)) := by simpa only [mul_zero] using hexp.const_mul K
  have hev : ∀ᶠ t : ℝ≥0 in atTop, K * Real.exp (-(a + b) * (t : ℝ) / 2) < eps / 3 :=
    (tendsto_order.1 hlim).2 (eps / 3) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨T, ?_⟩
  intro mu0 P hP s u htu k r hr h hh
  have := hP.1
  let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
  let M : ℝ := ∫ w, H w ∂P
  have hc : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hip (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun w : C(ℝ≥0, ℝ) => g (w (s + u)) * H w) P := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound (C := B * ‖h‖)
      ((hg.comp (continuous_eval_const (s + u))).mul hc).aestronglyMeasurable ?_
    filter_upwards [hP.2.2.1] with w hw
    rw [norm_mul]
    exact mul_le_mul (hB _ (hw (s + u))) (h.norm_coe_le_norm _) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hB _ (hw (s + u))))
  have hM : |M| ≤ 1 := by
    have hm := norm_integral_le_of_norm_le_const (μ := P) (C := ‖h‖) (f := H)
      (Filter.Eventually.of_forall fun w => h.norm_coe_le_norm _)
    have hm' : |M| ≤ ‖h‖ := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hm
    exact hm'.trans hh
  have hcloseP :
      |(∫ w, f (w (s + u)) * H w ∂P) - ∫ w, p.eval (w (s + u)) * H w ∂P| ≤
        eps / 3 := by
    rw [← integral_sub (hip f hf) (hip (fun z => p.eval z) p.continuous)]
    have he := norm_integral_le_of_norm_le_const (μ := P) (C := eps / 3)
      (f := fun w : C(ℝ≥0, ℝ) => f (w (s + u)) * H w - p.eval (w (s + u)) * H w)
      (by
        filter_upwards [hP.2.2.1] with w hw
        rw [← sub_mul, norm_mul, Real.norm_eq_abs]
        have hnear : |f (w (s + u)) - p.eval (w (s + u))| ≤ eps / 3 := by
          rw [abs_sub_comm]
          exact (hp _ (hw (s + u))).le
        calc
          _ ≤ (eps / 3) * ‖h‖ := mul_le_mul hnear (h.norm_coe_le_norm _)
            (norm_nonneg _) (by positivity)
          _ ≤ eps / 3 := mul_le_of_le_one_right (by positivity) hh)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using he
  have hcloseTarget :
      |(∫ z, p.eval z ∂beta) * M - (∫ z, f z ∂beta) * M| ≤ eps / 3 := by
    rw [← sub_mul, abs_mul]
    calc
      _ ≤ (eps / 3) * 1 := mul_le_mul hcloseB hM (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hpoly :
      |(∫ w, p.eval (w (s + u)) * H w ∂P) - (∫ z, p.eval z ∂beta) * M| <
        eps / 3 := by
    have he : K * ‖h‖ * Real.exp (-(a + b) * (u : ℝ) / 2) ≤
        K * Real.exp (-(a + b) * (u : ℝ) / 2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hh)
        (Real.exp_pos _).le
    exact lt_of_le_of_lt ((hbound hP s u k r hr h).trans he) (hT u htu)
  change |(∫ w, f (w (s + u)) * H w ∂P) - (∫ z, f z ∂beta) * M| < eps
  calc
    _ ≤ |(∫ w, f (w (s + u)) * H w ∂P) - ∫ w, p.eval (w (s + u)) * H w ∂P| +
        |(∫ w, p.eval (w (s + u)) * H w ∂P) - (∫ z, f z ∂beta) * M| :=
      abs_sub_le _ _ _
    _ ≤ |(∫ w, f (w (s + u)) * H w ∂P) - ∫ w, p.eval (w (s + u)) * H w ∂P| +
        (|(∫ w, p.eval (w (s + u)) * H w ∂P) - (∫ z, p.eval z ∂beta) * M| +
          |(∫ z, p.eval z ∂beta) * M - (∫ z, f z ∂beta) * M|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ < eps := by linarith [hcloseP, hpoly, hcloseTarget]

end Rhone.Diffusion
