/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialCylinderMixing

/-!
# Actual polynomial evolution contracts in Beta L2 -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem wrightFisherMutation_polynomial_evolution_L2_contraction
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    ∃ q : ℝ≥0 → ℝ[X],
      q 0 = p ∧
      (∀ u : ℝ≥0,
        (∫ z, (q u).eval z ∂ProbabilityTheory.betaMeasure a b) =
          ∫ z, p.eval z ∂ProbabilityTheory.betaMeasure a b) ∧
      (∀ u : ℝ≥0,
        (∫ z, ((q u).eval z - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
          ∂ProbabilityTheory.betaMeasure a b) ≤
          Real.exp (-(a + b) * u) *
            ∫ z, (p.eval z - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
              ∂ProbabilityTheory.betaMeasure a b) ∧
      ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P →
        ∀ s u : ℝ≥0, ∀ k : ℕ, ∀ r : Fin k → ℝ≥0,
        (∀ j, r j ≤ s) → ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, p.eval (w (s + u)) * h (fun j => w (r j)) ∂P) =
          ∫ w, (q u).eval (w s) * h (fun j => w (r j)) ∂P := by
  classical
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
  have hiB (f : ℝ → ℝ) (hf : Continuous f) : Integrable f beta := by
    rw [← hbr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨ep, hep0, he, hexpand⟩ := wrightFisherMutation_polynomial_spectral_evolution ha hb
  obtain ⟨c, hrepr, hbeta, hpath⟩ := hexpand p
  let lam : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2
  have hlam0 : lam 0 = 0 := by simp [lam]
  have hstrict {n m : ℕ} (hnm : n < m) : lam n < lam m := by
    have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt hnm
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hf : 0 < ((m : ℝ) - n) * ((m : ℝ) + n - 1 + a + b) :=
      mul_pos (sub_pos.mpr hnm') (by linarith)
    dsimp [lam]
    nlinarith [hf]
  have hne {n m : ℕ} (hnm : n ≠ m) : lam n ≠ lam m := by
    rcases lt_or_gt_of_ne hnm with h | h
    · exact ne_of_lt (hstrict h)
    · exact ne_of_gt (hstrict h)
  have hgap (n : ℕ) (hn : n ≠ 0) : (a + b) / 2 ≤ lam n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hf : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) + a + b) :=
      mul_nonneg (sub_nonneg.mpr hn1) (by positivity)
    dsimp [lam]
    nlinarith [hf]
  have horth (n m : ℕ) (hnm : n ≠ m) :
      (∫ z, (ep n).eval z * (ep m).eval z ∂beta) = 0 :=
    wfMutationPolynomialGenerator_eigenpolynomials_orthogonal ha hb (hne hnm)
      (ep n) (ep m) (he n).2.2 (he m).2.2
  have hmean (n : ℕ) (hn : n ≠ 0) : (∫ z, (ep n).eval z ∂beta) = 0 := by
    have hh := horth n 0 hn
    simpa only [hep0, eval_one, mul_one] using hh
  let d : ℝ≥0 → ℕ → ℝ := fun u n => c n * Real.exp (-lam n * (u : ℝ))
  let q : ℝ≥0 → ℝ[X] := fun u => ∑ n ∈ c.support, Polynomial.C (d u n) * ep n
  have hd0 (u : ℝ≥0) : d u 0 = c 0 := by simp [d, hlam0]
  have hdtime0 (n : ℕ) : d 0 n = c n := by simp [d]
  have hq0 : q 0 = p := by simp only [q, hdtime0]; exact hrepr.symm
  have hqe (u : ℝ≥0) (z : ℝ) :
      (q u).eval z = ∑ n ∈ c.support, d u n * (ep n).eval z := by
    simp only [q, eval_finsetSum, eval_mul, eval_C]
  have hqm (u : ℝ≥0) : (∫ z, (q u).eval z ∂beta) = c 0 := by
    simp only [q, eval_finsetSum, eval_mul, eval_C]
    rw [integral_finsetSum _ fun n _ => (hiB _ (ep n).continuous).const_mul (d u n)]
    simp only [integral_const_mul]
    calc
      _ = d u 0 * ∫ z, (ep 0).eval z ∂beta := by
        apply Finset.sum_eq_single 0
        · intro n _ hn
          rw [hmean n hn, mul_zero]
        · intro hn
          rw [hd0, Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = c 0 := by simp [hep0, hd0]
  let I := c.support.erase 0
  have hcenter (u : ℝ≥0) (z : ℝ) : (q u).eval z - c 0 =
      ∑ n ∈ I, d u n * (ep n).eval z := by
    rw [hqe]
    by_cases h0 : 0 ∈ c.support
    · have hh := Finset.sum_erase_add c.support (fun n => d u n * (ep n).eval z) h0
      rw [hep0, eval_one, mul_one, hd0] at hh
      exact sub_eq_iff_eq_add.mpr hh.symm
    · have hc : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp only [I, Finset.erase_eq_of_notMem h0, hc, sub_zero]
  let B : ℕ → ℝ := fun n => ∫ z, ((ep n).eval z) ^ 2 ∂beta
  have hB (n : ℕ) : 0 ≤ B n := integral_nonneg fun _ => sq_nonneg _
  have hnorm (v : ℕ → ℝ) :
      (∫ z, (∑ n ∈ I, v n * (ep n).eval z) ^ 2 ∂beta) =
        ∑ n ∈ I, (v n) ^ 2 * B n := by
    have hprod (n m : ℕ) : Integrable
        (fun z => (v n * (ep n).eval z) * (v m * (ep m).eval z)) beta :=
      hiB _ (by fun_prop)
    have hsquare (z : ℝ) : (∑ n ∈ I, v n * (ep n).eval z) ^ 2 =
        ∑ n ∈ I, ∑ m ∈ I, (v n * (ep n).eval z) * (v m * (ep m).eval z) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [integral_congr_ae (Filter.Eventually.of_forall hsquare)]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hprod n m]
    apply Finset.sum_congr rfl
    intro n hn
    rw [integral_finsetSum _ fun m _ => hprod n m]
    have hterm (m : ℕ) :
        (∫ z, (v n * (ep n).eval z) * (v m * (ep m).eval z) ∂beta) =
          v n * v m * ∫ z, (ep n).eval z * (ep m).eval z ∂beta := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by ring
    simp_rw [hterm]
    calc
      _ = v n * v n * ∫ z, (ep n).eval z * (ep n).eval z ∂beta := by
        apply Finset.sum_eq_single n
        · intro m _ hmn
          rw [horth n m hmn.symm, mul_zero]
        · intro hni
          exact (hni hn).elim
      _ = (v n) ^ 2 * B n := by simp only [B, pow_two]
  have henergy (u : ℝ≥0) :
      (∫ z, ((q u).eval z - c 0) ^ 2 ∂beta) =
        ∑ n ∈ I, (d u n) ^ 2 * B n := by
    simp_rw [hcenter]
    exact hnorm (d u)
  refine ⟨q, hq0, ?_, ?_, ?_⟩
  · intro u
    exact (hqm u).trans hbeta.symm
  · intro u
    rw [hbeta, henergy u]
    have hpE : (∫ z, (p.eval z - c 0) ^ 2 ∂beta) = ∑ n ∈ I, (c n) ^ 2 * B n := by
      rw [← hq0, henergy 0]
      simp only [hdtime0]
    rw [hpE, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have he : (Real.exp (-lam n * (u : ℝ))) ^ 2 ≤
        Real.exp (-(a + b) * (u : ℝ)) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right (hgap n hn0) u.2
      norm_num only [Nat.cast_ofNat]
      calc
        (2 : ℝ) * (-lam n * (u : ℝ)) = -(2 * (lam n * (u : ℝ))) := by ring
        _ ≤ -(2 * ((a + b) / 2 * (u : ℝ))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hh (by norm_num))
        _ = _ := by ring
    change (c n * Real.exp (-lam n * (u : ℝ))) ^ 2 * B n ≤ _
    rw [mul_pow]
    calc
      _ ≤ (c n) ^ 2 * Real.exp (-(a + b) * (u : ℝ)) * B n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (hB n)
      _ = _ := by ring
  · intro mu0 P hP s u k r hr h
    have := hP.1
    have hc : Continuous (fun w : C(ℝ≥0, ℝ) => h (fun j => w (r j))) :=
      h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
    have hip (n : ℕ) :
        Integrable (fun w : C(ℝ≥0, ℝ) => (ep n).eval (w s) * h (fun j => w (r j))) P := by
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((ep n).continuous.continuousOn (s := Icc (0 : ℝ) 1))
      refine Integrable.of_bound (C := D * ‖h‖)
        (((ep n).continuous.comp (continuous_eval_const s)).mul hc).aestronglyMeasurable ?_
      filter_upwards [hP.2.2.1] with w hw
      rw [norm_mul]
      exact mul_le_mul (hD _ (hw s)) (h.norm_coe_le_norm _) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hD _ (hw s)))
    rw [hpath hP s u k r hr h]
    simp only [q, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    rw [integral_finsetSum _ fun n _ => by
      simpa only [mul_assoc] using (hip n).const_mul (d u n)]
    simp only [mul_assoc, integral_const_mul]
    simp only [d, lam, mul_assoc]

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_polynomial_L2_mixing
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ v : ℝ≥0, P.map (fun w => w v) = ProbabilityTheory.betaMeasure a b)
    (p : ℝ[X]) (s u : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    let m : ℝ := ∫ z, p.eval z ∂ProbabilityTheory.betaMeasure a b
    let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
    let M : ℝ := ∫ w, H w ∂P
    |∫ w, (p.eval (w (s + u)) - m) * (H w - M) ∂P| ≤
      Real.exp (-(a + b) * u / 2) *
        Real.sqrt (∫ z, (p.eval z - m) ^ 2 ∂ProbabilityTheory.betaMeasure a b) *
        Real.sqrt (∫ w, (H w - M) ^ 2 ∂P) := by
  intro m H M
  have := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  obtain ⟨q, _hq0, _hqmean, hcontract, hreg⟩ :=
    wrightFisherMutation_polynomial_evolution_L2_contraction ha hb p
  let G : C(ℝ≥0, ℝ) → ℝ := fun w => H w - M
  let F : C(ℝ≥0, ℝ) → ℝ := fun w => (q u).eval (w s) - m
  have hHC : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hGC : Continuous G := hHC.sub continuous_const
  have hGbound (w : C(ℝ≥0, ℝ)) : ‖G w‖ ≤ ‖h‖ + |M| := by
    exact (norm_sub_le _ _).trans (add_le_add (h.norm_coe_le_norm _) (le_refl _))
  have hiG : Integrable G P :=
    Integrable.of_bound hGC.aestronglyMeasurable (‖h‖ + |M|)
      (Filter.Eventually.of_forall hGbound)
  have hGmem : MemLp G (ENNReal.ofReal 2) P :=
    MemLp.of_bound hGC.aestronglyMeasurable (‖h‖ + |M|)
      (Filter.Eventually.of_forall hGbound)
  have hbnd (g : ℝ[X]) (v : ℝ≥0) : ∃ B : ℝ,
      ∀ᵐ w ∂P, ‖g.eval (w v) - m‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((g.continuous.sub continuous_const).continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨B, ?_⟩
    filter_upwards [hP.2.2.1] with w hw
    exact hB _ (hw v)
  have hFmem : MemLp F (ENNReal.ofReal 2) P := by
    obtain ⟨B, hB⟩ := hbnd (q u) s
    exact MemLp.of_bound
      (((q u).continuous.comp (continuous_eval_const s)).sub
        continuous_const).aestronglyMeasurable B hB
  have hiProd (g : ℝ[X]) (v : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, ℝ) => g.eval (w v) * G w) P := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (g.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound (C := B * (‖h‖ + |M|))
      ((g.continuous.comp (continuous_eval_const v)).mul hGC).aestronglyMeasurable ?_
    filter_upwards [hP.2.2.1] with w hw
    rw [norm_mul]
    exact mul_le_mul (hB _ (hw v)) (hGbound w) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hB _ (hw v)))
  have hsplit (g : ℝ[X]) (v : ℝ≥0) :
      (∫ w, (g.eval (w v) - m) * G w ∂P) =
        (∫ w, g.eval (w v) * G w ∂P) - m * ∫ w, G w ∂P := by
    rw [← integral_const_mul, ← integral_sub (hiProd g v) (hiG.const_mul m)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by ring
  have hidentity :
      (∫ w, (p.eval (w (s + u)) - m) * (H w - M) ∂P) = ∫ w, F w * G w ∂P := by
    change (∫ w, (p.eval (w (s + u)) - m) * G w ∂P) =
      ∫ w, ((q u).eval (w s) - m) * G w ∂P
    rw [hsplit, hsplit]
    congr 1
    exact hreg hP s u k r hr (h - BoundedContinuousFunction.const _ M)
  have htransport :
      (∫ w, (F w) ^ 2 ∂P) = ∫ z, ((q u).eval z - m) ^ 2 ∂beta := by
    have hh := integral_map (μ := P) (f := fun z : ℝ => ((q u).eval z - m) ^ 2)
      (continuous_eval_const s).aemeasurable
      (((q u).continuous.sub continuous_const).pow 2).aestronglyMeasurable
    rw [hstat s] at hh
    exact hh.symm
  have hcs : (∫ w, ‖F w‖ * ‖G w‖ ∂P) ≤
      Real.sqrt (∫ w, (F w) ^ 2 ∂P) * Real.sqrt (∫ w, (G w) ^ 2 ∂P) := by
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hFmem hGmem
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using hh
  have hsqrtExp : Real.sqrt (Real.exp (-(a + b) * (u : ℝ))) =
      Real.exp (-(a + b) * (u : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hvar : Real.sqrt (∫ w, (F w) ^ 2 ∂P) ≤
      Real.exp (-(a + b) * (u : ℝ) / 2) *
        Real.sqrt (∫ z, (p.eval z - m) ^ 2 ∂beta) := by
    rw [htransport]
    have hh := Real.sqrt_le_sqrt (hcontract u)
    rw [Real.sqrt_mul (Real.exp_pos _).le, hsqrtExp] at hh
    exact hh
  rw [hidentity]
  calc
    _ ≤ ∫ w, ‖F w * G w‖ ∂P := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun w => F w * G w) (μ := P))
    _ = ∫ w, ‖F w‖ * ‖G w‖ ∂P := by simp only [norm_mul]
    _ ≤ Real.sqrt (∫ w, (F w) ^ 2 ∂P) * Real.sqrt (∫ w, (G w) ^ 2 ∂P) := hcs
    _ ≤ (Real.exp (-(a + b) * (u : ℝ) / 2) *
        Real.sqrt (∫ z, (p.eval z - m) ^ 2 ∂beta)) *
          Real.sqrt (∫ w, (G w) ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_right hvar (Real.sqrt_nonneg _)
    _ = _ := rfl

end Rhone.Diffusion
