/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.Ergodicity
public import Rhone.Diffusion.WrightFisher.Mutation.Relaxation
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw

/-!
# Uniform polynomial mutation convergence and sharp coordinate rate -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal

theorem wrightFisherMutation_polynomial_uniform_exponential_bound
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P →
      ∀ t : ℝ≥0,
        |(∫ w, p.eval (w t) ∂P) -
          ∫ z, p.eval z ∂ProbabilityTheory.betaMeasure theta1 theta2| ≤
          K * Real.exp (-(theta1 + theta2) * t / 2) := by
  classical
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let beta := ProbabilityTheory.betaMeasure theta1 theta2
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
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
  have hgap (n : ℕ) (hn : n ≠ 0) : (theta1 + theta2) / 2 ≤ lam n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hprod : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) + theta1 + theta2) :=
      mul_nonneg (sub_nonneg.mpr hn1) (by positivity)
    dsimp [lam]
    nlinarith [hprod]
  have heq (n : ℕ) (x : ℝ) :
      wfSelectionMutationGenerator 0 theta1 theta2 (fun z => (ep n).eval z) x =
        -lam n * (ep n).eval x := by
    rw [← wfMutationPolynomialGenerator_eval, hei n]
    simp only [eval_mul, eval_neg, eval_C]
    rfl
  have hmeanB (n : ℕ) (hn : n ≠ 0) : (∫ z, (ep n).eval z ∂beta) = 0 := by
    have hh := wfMutationPolynomialGenerator_eigenpolynomials_orthogonal
      (lam := lam n) (mu := 0) h1 h2 (ne_of_gt (hlam n hn)) (ep n) 1 (hei n)
      (by simp [wfMutationPolynomialGenerator])
    simpa only [eval_one, mul_one] using hh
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
  have hbeta : (∫ z, p.eval z ∂beta) = ∑ n ∈ c.support, c n * ∫ z, (ep n).eval z ∂beta := by
    rw [hrepr]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun n _ => (hiB (ep n)).const_mul (c n)]
    simp only [integral_const_mul]
  have hbounded (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |(ep n).eval x| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ep n).continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    have hh : |(ep n).eval x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
    exact hh.trans (le_max_left _ _)
  choose B hB0 hB using hbounded
  let K : ℝ := ∑ n ∈ c.support, |c n| * B n
  refine ⟨K, ?_, ?_⟩
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg (c n)) (hB0 n)
  · intro mu0 P hP t
    have := hP.1
    have hiP (q : ℝ[X]) (u : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) => q.eval (w u)) P := by
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (q.continuous.continuousOn (s := Icc (0 : ℝ) 1))
      refine Integrable.of_bound (C := D)
        (q.continuous.comp (continuous_eval_const u)).aestronglyMeasurable ?_
      filter_upwards [hP.2.2.1] with w hw
      exact hD _ (hw u)
    have hreg (n : ℕ) : (∫ w, (ep n).eval (w t) ∂P) =
        Real.exp (-lam n * (t : ℝ)) * ∫ w, (ep n).eval (w (0 : ℝ≥0)) ∂P := by
      have hh := hP.polynomial_eigenfunction_regression (ep n)
        (fun x _ => heq n x) 0 t (show (0 : ℝ≥0) ≤ t from zero_le) 0 Fin.elim0
        (fun j => j.elim0) (BoundedContinuousFunction.const _ (1 : ℝ))
      simpa only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
        sub_zero] using hh
    have hinit (n : ℕ) : |∫ w, (ep n).eval (w (0 : ℝ≥0)) ∂P| ≤ B n := by
      have hh := norm_integral_le_of_norm_le_const (μ := P) (C := B n)
        (f := fun w : C(ℝ≥0, ℝ) => (ep n).eval (w (0 : ℝ≥0))) (by
          filter_upwards [hP.2.2.1] with w hw
          rw [Real.norm_eq_abs]
          exact hB n _ (hw 0))
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
    have hmode (n : ℕ) :
        |(∫ w, (ep n).eval (w t) ∂P) - ∫ z, (ep n).eval z ∂beta| ≤
          B n * Real.exp (-(theta1 + theta2) * (t : ℝ) / 2) := by
      by_cases hn : n = 0
      · subst n
        have hep0 : ep 0 = 1 := eq_one_of_monic_natDegree_zero (hem 0) (hed 0)
        simp only [hep0, eval_one, integral_const, probReal_univ, one_smul,
          sub_self, abs_zero]
        exact mul_nonneg (hB0 0) (Real.exp_pos _).le
      · rw [hmeanB n hn, sub_zero, hreg n, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-lam n * (t : ℝ)) ≤
            Real.exp (-(theta1 + theta2) * (t : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have hh := mul_le_mul_of_nonneg_right (hgap n hn) t.2
          calc
            -lam n * (t : ℝ) = -(lam n * (t : ℝ)) := by ring
            _ ≤ -((theta1 + theta2) / 2 * (t : ℝ)) := neg_le_neg hh
            _ = _ := by ring
        calc
          Real.exp (-lam n * (t : ℝ)) * |∫ w, (ep n).eval (w (0 : ℝ≥0)) ∂P| ≤
              Real.exp (-lam n * (t : ℝ)) * B n :=
            mul_le_mul_of_nonneg_left (hinit n) (Real.exp_pos _).le
          _ ≤ Real.exp (-(theta1 + theta2) * (t : ℝ) / 2) * B n :=
            mul_le_mul_of_nonneg_right he (hB0 n)
          _ = _ := mul_comm _ _
    have hpath : (∫ w, p.eval (w t) ∂P) =
        ∑ n ∈ c.support, c n * ∫ w, (ep n).eval (w t) ∂P := by
      rw [hrepr]
      simp only [eval_finsetSum, eval_smul, smul_eq_mul]
      rw [integral_finsetSum _ fun n _ => (hiP (ep n) t).const_mul (c n)]
      simp only [integral_const_mul]
    change |(∫ w, p.eval (w t) ∂P) - ∫ z, p.eval z ∂beta| ≤ _
    rw [hpath, hbeta]
    calc
      |(∑ n ∈ c.support, c n * ∫ w, (ep n).eval (w t) ∂P) -
          ∑ n ∈ c.support, c n * ∫ z, (ep n).eval z ∂beta| =
        |∑ n ∈ c.support, c n *
          ((∫ w, (ep n).eval (w t) ∂P) - ∫ z, (ep n).eval z ∂beta)| := by
            rw [← Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro n _
            ring
      _ ≤ ∑ n ∈ c.support, |c n *
          ((∫ w, (ep n).eval (w t) ∂P) - ∫ z, (ep n).eval z ∂beta)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ c.support, |c n| *
          (B n * Real.exp (-(theta1 + theta2) * (t : ℝ) / 2)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmode n) (abs_nonneg (c n))
      _ = K * Real.exp (-(theta1 + theta2) * (t : ℝ) / 2) := by
        dsimp [K]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        ring

theorem wrightFisherMutation_coordinate_decay_rate_sharp
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw 0 theta1 theta2 0 P ∧
      ∀ c K : ℝ, (theta1 + theta2) / 2 < c → 0 ≤ K →
        ∃ t : ℝ≥0, K * Real.exp (-c * t) <
          |(∫ w, w t ∂P) - ∫ z, z ∂ProbabilityTheory.betaMeasure theta1 theta2| := by
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  let T : ℝ := theta1 + theta2
  let mu : ℝ := theta1 / T
  have hT : 0 < T := add_pos h1 h2
  have hmu : 0 < mu := div_pos h1 hT
  have hmeanB : (∫ z, z ∂ProbabilityTheory.betaMeasure theta1 theta2) = mu := by
    have hr := wfMutation_moment_recurrence theta1 theta2
      (betaMeasure_Icc_compl theta1 theta2)
      (integral_wfSelectionMutationGenerator_betaMeasure h1 h2) 0
    simp only [Nat.cast_zero, zero_add, pow_one, pow_zero,
      integral_const, probReal_univ, one_smul, mul_one] at hr
    apply (eq_div_iff (ne_of_gt hT)).mpr
    dsimp [T]
    nlinarith [hr]
  obtain ⟨P, hP⟩ := wrightFisherSelectionMutationDiffusionLaw_exists 0 h1.le h2.le
    (x := 0) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  refine ⟨P, hP, ?_⟩
  intro c K hc _hK
  have hdelta : 0 < c - T / 2 := by dsimp [T]; linarith
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hexp : Tendsto (fun t : ℝ≥0 => Real.exp (-(c - T / 2) * (t : ℝ))) atTop
      (nhds (0 : ℝ)) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const hdelta) using 1
    funext t
    congr 1
    ring
  have hlim : Tendsto (fun t : ℝ≥0 => K * Real.exp (-(c - T / 2) * (t : ℝ))) atTop
      (nhds (0 : ℝ)) := by simpa only [mul_zero] using hexp.const_mul K
  have hev : ∀ᶠ t : ℝ≥0 in atTop, K * Real.exp (-(c - T / 2) * (t : ℝ)) < mu :=
    (tendsto_order.1 hlim).2 mu hmu
  obtain ⟨t, htb⟩ := hev.exists
  refine ⟨t, ?_⟩
  have hmean := hP.mutation_mean h1.le h2.le
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) t
  have herror : |(∫ w, w t ∂P) - ∫ z, z ∂ProbabilityTheory.betaMeasure theta1 theta2| =
      mu * Real.exp (-T * (t : ℝ) / 2) := by
    rw [hmean, hmeanB]
    simp only [zero_mul, zero_add]
    change |mu * (1 - Real.exp (-T * (t : ℝ) / 2)) - mu| = _
    have he : mu * (1 - Real.exp (-T * (t : ℝ) / 2)) - mu =
        -(mu * Real.exp (-T * (t : ℝ) / 2)) := by ring
    rw [he, abs_neg, abs_of_pos (mul_pos hmu (Real.exp_pos _))]
  rw [herror]
  have hh := mul_lt_mul_of_pos_right htb (Real.exp_pos (-T * (t : ℝ) / 2))
  have he : K * Real.exp (-(c - T / 2) * (t : ℝ)) *
      Real.exp (-T * (t : ℝ) / 2) = K * Real.exp (-c * (t : ℝ)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he] at hh
  exact hh

end Rhone.Diffusion
