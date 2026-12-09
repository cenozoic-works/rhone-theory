/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.ExponentialRate

/-!
# Finite polynomial mutation evolution and cylinder mixing -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem wrightFisherMutation_polynomial_spectral_evolution
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ e : ℕ → ℝ[X],
      e 0 = 1 ∧
      (∀ n : ℕ, (e n).Monic ∧ (e n).natDegree = n ∧
        wfMutationPolynomialGenerator a b (e n) =
          -Polynomial.C ((n : ℝ) * ((n : ℝ) - 1 + a + b) / 2) * e n) ∧
      ∀ p : ℝ[X], ∃ c : ℕ →₀ ℝ,
        p = ∑ n ∈ c.support, Polynomial.C (c n) * e n ∧
        (∫ z, p.eval z ∂ProbabilityTheory.betaMeasure a b) = c 0 ∧
        ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
          IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P →
          ∀ s u : ℝ≥0, ∀ k : ℕ, ∀ r : Fin k → ℝ≥0,
          (∀ j, r j ≤ s) → ∀ h : (Fin k → ℝ) →ᵇ ℝ,
          (∫ w, p.eval (w (s + u)) * h (fun j => w (r j)) ∂P) =
            ∑ n ∈ c.support,
              c n * Real.exp (-((n : ℝ) * ((n : ℝ) - 1 + a + b) / 2) * u) *
                ∫ w, (e n).eval (w s) * h (fun j => w (r j)) ∂P := by
  classical
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
  have hiB (q : ℝ[X]) : Integrable (fun z => q.eval z) beta := by
    rw [← hbr]
    exact q.continuous.continuousOn.integrableOn_compact isCompact_Icc
  choose ep hem hed hei using
    (fun n : ℕ => wfMutationPolynomialGenerator_monic_eigenpolynomial_exists
      (add_pos ha hb) n)
  let lam : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2
  have hep0 : ep 0 = 1 := eq_one_of_monic_natDegree_zero (hem 0) (hed 0)
  have hmean (n : ℕ) (hn : n ≠ 0) : (∫ z, (ep n).eval z ∂beta) = 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlam : 0 < lam n := by
      exact div_pos (mul_pos hn0 (by linarith)) (by norm_num)
    have hh := wfMutationPolynomialGenerator_eigenpolynomials_orthogonal
      (lam := lam n) (mu := 0) ha hb (ne_of_gt hlam) (ep n) 1 (hei n)
      (by simp [wfMutationPolynomialGenerator])
    simpa only [eval_one, mul_one] using hh
  let S : Polynomial.Sequence ℝ :=
    { elems' := ep
      degree_eq' := fun n => by rw [degree_eq_natDegree (hem n).ne_zero, hed n] }
  have hcoeff (n : ℕ) : IsUnit (S n).leadingCoeff := by
    change IsUnit (ep n).leadingCoeff
    rw [(hem n).leadingCoeff]
    exact isUnit_one
  let basis := S.basis hcoeff
  have hbas (n : ℕ) : basis n = ep n := by
    simp only [basis, Polynomial.Sequence.basis_eq_self]
    rfl
  refine ⟨ep, hep0, fun n => ⟨hem n, hed n, hei n⟩, ?_⟩
  intro p
  let c := basis.repr p
  have hrepr : p = ∑ n ∈ c.support, Polynomial.C (c n) * ep n := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, hbas, smul_eq_C_mul] using
      (basis.linearCombination_repr p).symm
  refine ⟨c, hrepr, ?_, ?_⟩
  · change (∫ z, p.eval z ∂beta) = c 0
    rw [hrepr]
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [integral_finsetSum _ fun n _ => (hiB (ep n)).const_mul (c n)]
    simp only [integral_const_mul]
    calc
      _ = c 0 * ∫ z, (ep 0).eval z ∂beta := by
        apply Finset.sum_eq_single 0
        · intro n _ hn
          rw [hmean n hn, mul_zero]
        · intro hn
          rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = c 0 := by simp [hep0]
  · intro mu0 P hP s u k r hr h
    have := hP.1
    have hc : Continuous (fun w : C(ℝ≥0, ℝ) => h (fun j => w (r j))) :=
      h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
    have hiP (q : ℝ[X]) (v : ℝ≥0) :
        Integrable (fun w : C(ℝ≥0, ℝ) => q.eval (w v) * h (fun j => w (r j))) P := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (q.continuous.continuousOn (s := Icc (0 : ℝ) 1))
      refine Integrable.of_bound (C := B * ‖h‖)
        ((q.continuous.comp (continuous_eval_const v)).mul hc).aestronglyMeasurable ?_
      filter_upwards [hP.2.2.1] with w hw
      rw [norm_mul]
      exact mul_le_mul (hB _ (hw v)) (h.norm_coe_le_norm _) (norm_nonneg _) (by
        exact le_trans (norm_nonneg _) (hB _ (hw v)))
    have hreg (n : ℕ) :
        (∫ w, (ep n).eval (w (s + u)) * h (fun j => w (r j)) ∂P) =
          Real.exp (-lam n * (u : ℝ)) *
            ∫ w, (ep n).eval (w s) * h (fun j => w (r j)) ∂P := by
      have heq (x : ℝ) :
          wfSelectionMutationGenerator 0 a b (fun z => (ep n).eval z) x =
            -lam n * (ep n).eval x := by
        rw [← wfMutationPolynomialGenerator_eval, hei n]
        simp only [eval_mul, eval_neg, eval_C]
        rfl
      have hh := hP.polynomial_eigenfunction_regression (ep n) (fun x _ => heq x)
        s (s + u) (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ u from zero_le)) k r hr h
      simpa only [NNReal.coe_add, add_sub_cancel_left] using hh
    rw [hrepr]
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    rw [integral_finsetSum _ fun n _ => by
      simpa only [mul_assoc] using (hiP (ep n) (s + u)).const_mul (c n)]
    simp only [mul_assoc, integral_const_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [hreg n]

theorem wrightFisherMutation_polynomial_cylinder_mixing_bound
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P →
      ∀ s u : ℝ≥0, ∀ k : ℕ, ∀ r : Fin k → ℝ≥0,
      (∀ j, r j ≤ s) → ∀ h : (Fin k → ℝ) →ᵇ ℝ,
      |(∫ w, p.eval (w (s + u)) * h (fun j => w (r j)) ∂P) -
        (∫ z, p.eval z ∂ProbabilityTheory.betaMeasure a b) *
          ∫ w, h (fun j => w (r j)) ∂P| ≤
        K * ‖h‖ * Real.exp (-(a + b) * u / 2) := by
  classical
  obtain ⟨ep, hep0, he, hexpand⟩ := wrightFisherMutation_polynomial_spectral_evolution ha hb
  obtain ⟨c, _hrepr, hbeta, hpath⟩ := hexpand p
  let lam : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2
  have hgap (n : ℕ) (hn : n ≠ 0) : (a + b) / 2 ≤ lam n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hprod : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) + a + b) :=
      mul_nonneg (sub_nonneg.mpr hn1) (by positivity)
    dsimp [lam]
    nlinarith [hprod]
  have hbounded (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |(ep n).eval x| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ep n).continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    have hh : |(ep n).eval x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
    exact hh.trans (le_max_left _ _)
  choose B hB0 hB using hbounded
  let K : ℝ := ∑ n ∈ c.support, |c n| * B n
  refine ⟨K, Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (hB0 n), ?_⟩
  intro mu0 P hP s u k r hr h
  have := hP.1
  let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
  let J : ℕ → ℝ := fun n => ∫ w, (ep n).eval (w s) * H w ∂P
  let M : ℝ := ∫ w, H w ∂P
  have hinit (n : ℕ) : |J n| ≤ B n * ‖h‖ := by
    have hh := norm_integral_le_of_norm_le_const (μ := P) (C := B n * ‖h‖)
      (f := fun w : C(ℝ≥0, ℝ) => (ep n).eval (w s) * H w) (by
        filter_upwards [hP.2.2.1] with w hw
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hB n _ (hw s)) (h.norm_coe_le_norm _)
          (norm_nonneg _) (hB0 n))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  have hmode (n : ℕ) :
      |Real.exp (-lam n * (u : ℝ)) * J n - (if n = 0 then M else 0)| ≤
        B n * ‖h‖ * Real.exp (-(a + b) * (u : ℝ) / 2) := by
    by_cases hn : n = 0
    · subst n
      have hJ : J 0 = M := by simp only [J, hep0, eval_one, one_mul, M]
      simp only [lam, Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, one_mul,
        ite_true, hJ, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (hB0 0) (norm_nonneg h)) (Real.exp_pos _).le
    · simp only [hn, ite_false, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-lam n * (u : ℝ)) ≤
          Real.exp (-(a + b) * (u : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right (hgap n hn) u.2
        calc
          -lam n * (u : ℝ) = -(lam n * (u : ℝ)) := by ring
          _ ≤ -((a + b) / 2 * (u : ℝ)) := neg_le_neg hh
          _ = _ := by ring
      calc
        Real.exp (-lam n * (u : ℝ)) * |J n| ≤
            Real.exp (-lam n * (u : ℝ)) * (B n * ‖h‖) :=
          mul_le_mul_of_nonneg_left (hinit n) (Real.exp_pos _).le
        _ ≤ Real.exp (-(a + b) * (u : ℝ) / 2) * (B n * ‖h‖) :=
          mul_le_mul_of_nonneg_right he (mul_nonneg (hB0 n) (norm_nonneg _))
        _ = _ := by ring
  have hconst : (∑ n ∈ c.support, c n * (if n = 0 then M else 0)) = c 0 * M := by
    calc
      _ = c 0 * (if (0 : ℕ) = 0 then M else 0) := by
        apply Finset.sum_eq_single 0
        · intro n _ hn
          simp only [hn, ite_false, mul_zero]
        · intro hn
          rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = _ := by simp only [ite_true]
  have hsum : (∫ w, p.eval (w (s + u)) * H w ∂P) -
      (∫ z, p.eval z ∂ProbabilityTheory.betaMeasure a b) * M =
      ∑ n ∈ c.support, c n *
        (Real.exp (-lam n * (u : ℝ)) * J n - (if n = 0 then M else 0)) := by
    rw [hpath hP s u k r hr h, hbeta, ← hconst, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [lam, J, H]
    ring
  change |(∫ w, p.eval (w (s + u)) * H w ∂P) -
    (∫ z, p.eval z ∂ProbabilityTheory.betaMeasure a b) * M| ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ n ∈ c.support, |c n *
        (Real.exp (-lam n * (u : ℝ)) * J n - (if n = 0 then M else 0))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ c.support, |c n| *
        (B n * ‖h‖ * Real.exp (-(a + b) * (u : ℝ) / 2)) := by
      apply Finset.sum_le_sum
      intro n _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmode n) (abs_nonneg _)
    _ = K * ‖h‖ * Real.exp (-(a + b) * (u : ℝ) / 2) := by
      dsimp [K]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      ring

end Rhone.Diffusion
