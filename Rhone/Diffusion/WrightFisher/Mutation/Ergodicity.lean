/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialSpectrum
public import Rhone.Diffusion.WrightFisher.PolynomialEigenfunctionRegression
public import Rhone.Analysis.HausdorffMoment
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# One-time mutation convergence to the Beta law -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open MeasureTheory.ProbabilityMeasure
open scoped NNReal

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_polynomial_tendsto_beta
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (p : ℝ[X]) :
    Filter.Tendsto (fun t : ℝ≥0 => ∫ w, p.eval (w t) ∂P) Filter.atTop
      (nhds (∫ z, p.eval z ∂ProbabilityTheory.betaMeasure theta1 theta2)) := by
  classical
  have := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let beta := ProbabilityTheory.betaMeasure theta1 theta2
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hiP (q : ℝ[X]) (t : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) => q.eval (w t)) P := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (q.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound (C := B)
      (q.continuous.comp (continuous_eval_const t)).aestronglyMeasurable ?_
    filter_upwards [hP.2.2.1] with w hw
    exact hB _ (hw t)
  have hiB (q : ℝ[X]) : Integrable (fun z => q.eval z) beta := by
    rw [← hbr]
    exact q.continuous.continuousOn.integrableOn_compact isCompact_Icc
  choose ep hem hed hei using
    (fun n : ℕ => wfMutationPolynomialGenerator_monic_eigenpolynomial_exists
      (add_pos h1 h2) n)
  let lam : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + theta1 + theta2) / 2
  have hlam (n : ℕ) (hn : n ≠ 0) : 0 < lam n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hh : 0 < (n : ℝ) - 1 + theta1 + theta2 := by linarith
    exact div_pos (mul_pos hn0 hh) (by norm_num)
  have heq (n : ℕ) (x : ℝ) :
      wfSelectionMutationGenerator 0 theta1 theta2 (fun z => (ep n).eval z) x =
        -lam n * (ep n).eval x := by
    rw [← wfMutationPolynomialGenerator_eval, hei n]
    simp only [eval_mul, eval_neg, eval_C]
    rfl
  have hreg (n : ℕ) (t : ℝ≥0) : (∫ w, (ep n).eval (w t) ∂P) =
      Real.exp (-lam n * (t : ℝ)) * ∫ w, (ep n).eval (w (0 : ℝ≥0)) ∂P := by
    have hh := hP.polynomial_eigenfunction_regression (ep n)
      (fun x _ => heq n x) 0 t (show (0 : ℝ≥0) ≤ t from zero_le) 0 Fin.elim0 (fun j => j.elim0)
      (BoundedContinuousFunction.const _ (1 : ℝ))
    simpa only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      sub_zero] using hh
  have hmeanB (n : ℕ) (hn : n ≠ 0) : (∫ z, (ep n).eval z ∂beta) = 0 := by
    have hh := wfMutationPolynomialGenerator_eigenpolynomials_orthogonal
      (lam := lam n) (mu := 0) h1 h2 (ne_of_gt (hlam n hn)) (ep n) 1 (hei n)
      (by simp [wfMutationPolynomialGenerator])
    simpa only [eval_one, mul_one] using hh
  have hlim (n : ℕ) : Tendsto (fun t : ℝ≥0 => ∫ w, (ep n).eval (w t) ∂P) atTop
      (nhds (∫ z, (ep n).eval z ∂beta)) := by
    by_cases hn : n = 0
    · subst n
      have hep0 : ep 0 = 1 := eq_one_of_monic_natDegree_zero (hem 0) (hed 0)
      simpa only [hep0, eval_one, integral_const, probReal_univ, one_smul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (1 : ℝ)) atTop (nhds 1))
    · have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      have hexp : Tendsto (fun t : ℝ≥0 => Real.exp (-lam n * (t : ℝ))) atTop
          (nhds (0 : ℝ)) := by
        convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (ht.atTop_mul_const (hlam n hn)) using 1
        funext t
        congr 1
        ring
      have hz : Tendsto (fun t : ℝ≥0 => Real.exp (-lam n * (t : ℝ)) *
          (∫ w, (ep n).eval (w (0 : ℝ≥0)) ∂P)) atTop (nhds (0 : ℝ)) := by
        simpa only [zero_mul] using hexp.mul_const
          (∫ w, (ep n).eval (w (0 : ℝ≥0)) ∂P)
      rw [hmeanB n hn]
      convert hz using 1
      funext t
      exact hreg n t
  let S : Polynomial.Sequence ℝ :=
    { elems' := ep
      degree_eq' := fun n => by rw [degree_eq_natDegree (hem n).ne_zero, hed n] }
  have hcoeff (n : ℕ) : IsUnit (S n).leadingCoeff := by
    change IsUnit (ep n).leadingCoeff
    rw [(hem n).leadingCoeff]
    exact isUnit_one
  let b := S.basis hcoeff
  have hb (n : ℕ) : b n = ep n := by simp only [b, Polynomial.Sequence.basis_eq_self]; rfl
  let c := b.repr p
  have hrepr : p = ∑ n ∈ c.support, c n • ep n := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, hb] using
      (b.linearCombination_repr p).symm
  have hpath (t : ℝ≥0) : (∫ w, p.eval (w t) ∂P) =
      ∑ n ∈ c.support, c n * ∫ w, (ep n).eval (w t) ∂P := by
    rw [hrepr]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun n _ => (hiP (ep n) t).const_mul (c n)]
    simp only [integral_const_mul]
  have hbeta : (∫ z, p.eval z ∂beta) = ∑ n ∈ c.support, c n * ∫ z, (ep n).eval z ∂beta := by
    rw [hrepr]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun n _ => (hiB (ep n)).const_mul (c n)]
    simp only [integral_const_mul]
  change Tendsto (fun t : ℝ≥0 => ∫ w, p.eval (w t) ∂P) atTop (nhds (∫ z, p.eval z ∂beta))
  simp_rw [hpath]
  rw [hbeta]
  exact tendsto_finsetSum c.support fun n _ => (hlim n).const_mul (c n)

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_continuous_tendsto_beta
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Filter.Tendsto (fun t : ℝ≥0 => ∫ w, f (w t) ∂P) Filter.atTop
      (nhds (∫ z, f z ∂ProbabilityTheory.betaMeasure theta1 theta2)) := by
  have := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let beta := ProbabilityTheory.betaMeasure theta1 theta2
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hib (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hip (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, ℝ) => g (w t)) P := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound (C := B)
      (hg.comp (continuous_eval_const t)).aestronglyMeasurable ?_
    filter_upwards [hP.2.2.1] with w hw
    exact hB _ (hw t)
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (eps / 3) (by positivity)
  have hcloseP (t : ℝ≥0) :
      |(∫ w, f (w t) ∂P) - ∫ w, p.eval (w t) ∂P| ≤ eps / 3 := by
    rw [← integral_sub (hip f hf t) (hip (fun z => p.eval z) p.continuous t)]
    have hh := norm_integral_le_of_norm_le_const (μ := P) (C := eps / 3)
      (f := fun w : C(ℝ≥0, ℝ) => f (w t) - p.eval (w t)) (by
        filter_upwards [hP.2.2.1] with w hw
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp _ (hw t)).le)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  have hcloseB : |(∫ z, f z ∂beta) - ∫ z, p.eval z ∂beta| ≤ eps / 3 := by
    rw [← integral_sub (hib f hf) (hib (fun z => p.eval z) p.continuous)]
    have hh := norm_integral_le_of_norm_le_const (μ := beta) (C := eps / 3)
      (f := fun z : ℝ => f z - p.eval z) (by
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2)] with z hz
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp z hz).le)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  have hlim := hP.mutation_polynomial_tendsto_beta h1 h2 p
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (eps / 3) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  have hm := hN t ht
  rw [Real.dist_eq] at hm ⊢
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
    _ < eps := by linarith [hcloseP t]

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_marginalLaw_tendsto_beta
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P) :
    Filter.Tendsto
      (fun t : ℝ≥0 => MeasureTheory.ProbabilityMeasure.map
        (⟨P, hP.1⟩ : MeasureTheory.ProbabilityMeasure C(ℝ≥0, ℝ))
        (fun w : C(ℝ≥0, ℝ) => w t)) Filter.atTop
      (nhds (⟨ProbabilityTheory.betaMeasure theta1 theta2,
        ProbabilityTheory.isProbabilityMeasureBeta h1 h2⟩ :
        MeasureTheory.ProbabilityMeasure ℝ)) := by
  have := hP.1
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hh := hP.mutation_continuous_tendsto_beta h1 h2 f f.continuous
  convert hh using 1
  · funext t
    change (∫ z, f z ∂P.map (fun w => w t)) = ∫ w, f (w t) ∂P
    exact integral_map (continuous_eval_const t).aemeasurable f.continuous.aestronglyMeasurable
  · simp only [ProbabilityMeasure.coe_mk]

end Rhone.Diffusion
