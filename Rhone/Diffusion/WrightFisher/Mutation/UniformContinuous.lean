/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.ExponentialRate

/-!
# Continuous mutation observables converge uniformly over initial laws -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal

theorem wrightFisherMutation_continuous_uniform_convergence
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (f : ℝ → ℝ) (hf : Continuous f) {eps : ℝ} (heps : 0 < eps) :
    ∃ T : ℝ≥0, ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P →
      ∀ t : ℝ≥0, T ≤ t →
        |(∫ w, f (w t) ∂P) - ∫ z, f z ∂ProbabilityTheory.betaMeasure theta1 theta2| < eps := by
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let beta := ProbabilityTheory.betaMeasure theta1 theta2
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hib (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (eps / 3) (by positivity)
  have hcloseB : |(∫ z, f z ∂beta) - ∫ z, p.eval z ∂beta| ≤ eps / 3 := by
    rw [← integral_sub (hib f hf) (hib (fun z => p.eval z) p.continuous)]
    have hh := norm_integral_le_of_norm_le_const (μ := beta) (C := eps / 3)
      (f := fun z : ℝ => f z - p.eval z) (by
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2)] with z hz
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp z hz).le)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  obtain ⟨K, _hK, hbound⟩ :=
    wrightFisherMutation_polynomial_uniform_exponential_bound h1 h2 p
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hpos : 0 < (theta1 + theta2) / 2 := by positivity
  have hexp : Tendsto (fun t : ℝ≥0 => Real.exp (-(theta1 + theta2) * (t : ℝ) / 2)) atTop
      (nhds (0 : ℝ)) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const hpos) using 1
    funext t
    congr 1
    ring
  have hlim : Tendsto (fun t : ℝ≥0 => K * Real.exp (-(theta1 + theta2) * (t : ℝ) / 2))
      atTop (nhds (0 : ℝ)) := by simpa only [mul_zero] using hexp.const_mul K
  have hev : ∀ᶠ t : ℝ≥0 in atTop,
      K * Real.exp (-(theta1 + theta2) * (t : ℝ) / 2) < eps / 3 :=
    (tendsto_order.1 hlim).2 (eps / 3) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨T, ?_⟩
  intro mu0 P hP t htt
  have := hP.1
  have hip (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun w : C(ℝ≥0, ℝ) => g (w t)) P := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound (C := B)
      (hg.comp (continuous_eval_const t)).aestronglyMeasurable ?_
    filter_upwards [hP.2.2.1] with w hw
    exact hB _ (hw t)
  have hcloseP : |(∫ w, f (w t) ∂P) - ∫ w, p.eval (w t) ∂P| ≤ eps / 3 := by
    rw [← integral_sub (hip f hf) (hip (fun z => p.eval z) p.continuous)]
    have hh := norm_integral_le_of_norm_le_const (μ := P) (C := eps / 3)
      (f := fun w : C(ℝ≥0, ℝ) => f (w t) - p.eval (w t)) (by
        filter_upwards [hP.2.2.1] with w hw
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp _ (hw t)).le)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  have hm := lt_of_le_of_lt (hbound hP t) (hT t htt)
  have hb : |(∫ z, p.eval z ∂beta) - ∫ z, f z ∂beta| ≤ eps / 3 := by
    rw [abs_sub_comm]
    exact hcloseB
  change |(∫ w, f (w t) ∂P) - ∫ z, f z ∂beta| < eps
  calc
    |(∫ w, f (w t) ∂P) - ∫ z, f z ∂beta| ≤
        |(∫ w, f (w t) ∂P) - ∫ w, p.eval (w t) ∂P| +
          |(∫ w, p.eval (w t) ∂P) - ∫ z, f z ∂beta| := abs_sub_le _ _ _
    _ ≤ |(∫ w, f (w t) ∂P) - ∫ w, p.eval (w t) ∂P| +
        (|(∫ w, p.eval (w t) ∂P) - ∫ z, p.eval z ∂beta| +
          |(∫ z, p.eval z ∂beta) - ∫ z, f z ∂beta|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ < eps := by linarith [hcloseP]

end Rhone.Diffusion
