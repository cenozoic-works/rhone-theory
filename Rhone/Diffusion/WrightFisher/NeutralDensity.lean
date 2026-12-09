/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.NeutralSpectralSummability
public import Rhone.Diffusion.WrightFisher.PolynomialEigenfunctionRegression
public import Rhone.Analysis.HausdorffMoment
public import Mathlib.Algebra.Polynomial.Sequence

/-! # Spectral identification of the neutral Wright–Fisher endpoint density -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Polynomial Filter ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal BoundedContinuousFunction Topology

theorem exists_neutral_spectral_summable_majorant
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℕ → ℝ[X])
    (hdeg : ∀ n, (p n).natDegree ≤ n)
    (hnorm : ∀ n, (∫ x, (p n).eval x ^ 2 ∂betaMeasure a b) = 1) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      (∀ n x, x ∈ Icc (0 : ℝ) 1 → |(p n).eval x| ≤ B n) ∧
      ∀ t > 0, Summable (fun n => Real.exp (-(wfNeutralEigenvalue a b n) * t) * B n ^ 2) := by
  obtain ⟨c, hc, hC⟩ := beta_polynomial_eval_abs_le_of_integral_sq ha hb
  let base (n : ℕ) := 4 * ((n : ℝ) + 1)
  let B (n : ℕ) := ((n : ℝ) + 1) * base n ^ n * Real.sqrt (base n / c)
  have hbase (n : ℕ) : 0 < base n := by unfold base; positivity
  refine ⟨B, fun n => by unfold B; positivity, ?_, ?_⟩
  · intro n x hx
    simpa only [B, base, hnorm n, mul_one] using hC (p n) n (hdeg n) x hx
  · intro t ht
    have hSq (n : ℕ) : B n ^ 2 ≤ base n ^ (2 * n + 3) / c := by
      have hleft : ((n : ℝ) + 1) ≤ base n := by
        unfold base
        linarith [Nat.cast_nonneg n (α := ℝ)]
      have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 1) hleft 2
      unfold B
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (hbase n).le hc.le)]
      calc
        _ ≤ base n ^ 2 * (base n ^ n) ^ 2 * (base n / c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by positivity)
        _ = _ := by
          rw [← pow_mul, mul_comm n 2, ← mul_div_assoc, ← pow_add, ← pow_succ]
          congr 2
          omega
    have hS := (summable_polynomial_basis_quadratic_weight (t := t / 4) (by positivity)).div_const c
    refine (hS.mul_left (Real.exp (t / 4))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hRate : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ wfNeutralEigenvalue a b n := by
      unfold wfNeutralEigenvalue
      nlinarith [sq_nonneg ((n : ℝ) - 1),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (add_pos ha hb).le]
    have hexp : Real.exp (-(wfNeutralEigenvalue a b n) * t) ≤
        Real.exp (t / 4) * Real.exp (-(t / 4) * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hRate ht.le])
    calc
      _ ≤ (Real.exp (t / 4) * Real.exp (-(t / 4) * (n : ℝ) ^ 2)) *
          (base n ^ (2 * n + 3) / c) :=
        mul_le_mul hexp (hSq n) (sq_nonneg _) (by positivity)
      _ = _ := by dsimp only [base]; ring

noncomputable def wfNeutralEndpointDensity (a b : ℝ) (p : ℕ → ℝ[X]) (μ : Measure ℝ)
    (t y : ℝ) : ℝ :=
  ∑' n, Real.exp (-(wfNeutralEigenvalue a b n) * t) *
    (∫ x, (p n).eval x ∂μ) * (p n).eval (clampUnit y)

private theorem toReal_ofReal_eq_max_zero (r : ℝ) :
    (ENNReal.ofReal r).toReal = max r 0 := by
  by_cases hr : 0 ≤ r
  · rw [ENNReal.toReal_ofReal hr, max_eq_left hr]
  · have hn := (lt_of_not_ge hr).le
    rw [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.toReal_zero, max_eq_right hn]

private theorem measure_eq_withDensity_of_polynomial_tests
    {ν β : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure β]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (hβ : β (Icc (0 : ℝ) 1)ᶜ = 0)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ p : ℝ[X], (∫ x, p.eval x ∂ν) = ∫ x, p.eval x * f x ∂β) :
    ν = β.withDensity (fun x => ENNReal.ofReal (f x)) ∧ ∀ᵐ x ∂β, 0 ≤ f x := by
  let dp (x : ℝ) := ENNReal.ofReal (f x)
  let dn (x : ℝ) := ENNReal.ofReal (-f x)
  let νp := β.withDensity dp
  let νn := β.withDensity dn
  have hdp : Measurable dp := hf.measurable.ennreal_ofReal
  have hdn : Measurable dn := hf.measurable.neg.ennreal_ofReal
  have hint {M : Measure ℝ} [IsFiniteMeasure M] (hM : M (Icc (0 : ℝ) 1)ᶜ = 0)
      {g : ℝ → ℝ} (hg : Continuous g) : Integrable g M :=
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hM)) ▸
      hg.continuousOn.integrableOn_compact isCompact_Icc
  let : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal (hint hβ hf).2
  let : IsFiniteMeasure νn := isFiniteMeasure_withDensity_ofReal (hint hβ hf.neg).2
  have hνp : νp (Icc (0 : ℝ) 1)ᶜ = 0 := withDensity_absolutelyContinuous _ _ hβ
  have hνn : νn (Icc (0 : ℝ) 1)ᶜ = 0 := withDensity_absolutelyContinuous _ _ hβ
  have hsum : (ν + νn) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.add_apply, hν, hνn, add_zero]
  have hparts (x : ℝ) : max (f x) 0 - max (-f x) 0 = f x := by
    by_cases hx : 0 ≤ f x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hn := (lt_of_not_ge hx).le
      simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
  have hPos (p : ℝ[X]) : (∫ x, p.eval x ∂νp) = ∫ x, p.eval x * max (f x) 0 ∂β := by
    rw [integral_withDensity_eq_integral_toReal_smul hdp
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [dp, toReal_ofReal_eq_max_zero, smul_eq_mul, mul_comm]
  have hNeg (p : ℝ[X]) : (∫ x, p.eval x ∂νn) = ∫ x, p.eval x * max (-f x) 0 ∂β := by
    rw [integral_withDensity_eq_integral_toReal_smul hdn
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [dn, toReal_ofReal_eq_max_zero, smul_eq_mul, mul_comm]
  have hEq : ν + νn = νp := by
    apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq hsum hνp
    intro n
    let p : ℝ[X] := X ^ n
    have hp : (∫ x, p.eval x ∂(ν + νn)) = ∫ x, p.eval x ∂νp := by
      rw [integral_add_measure (hint hν p.continuous) (hint hνn p.continuous), h p, hNeg, hPos]
      have hF : Integrable (fun x => p.eval x * f x) β := hint hβ (p.continuous.mul hf)
      have hN : Integrable (fun x => p.eval x * max (-f x) 0) β :=
        hint hβ (p.continuous.mul (hf.neg.sup continuous_const))
      rw [← integral_add hF hN]
      apply integral_congr_ae
      filter_upwards [] with x
      have hp' := hparts x
      change p.eval x * f x + p.eval x * max (-f x) 0 = p.eval x * max (f x) 0
      linear_combination -(p.eval x) * hp'
    simpa only [p, eval_pow, eval_X] using hp
  let A := {x : ℝ | f x < 0}
  have hApos : νp A = 0 := by
    rw [withDensity_apply_eq_zero hdp]
    have he : {x | dp x ≠ 0} ∩ A = ∅ := by
      ext x
      simp only [dp, A, mem_inter_iff, mem_ofPred_eq, ENNReal.ofReal_ne_zero_iff, notMem_empty,
        iff_false]
      exact fun hx => hx.1.not_gt hx.2
    rw [he, measure_empty]
  have hnLe : νn ≤ νp := by
    intro s
    rw [← hEq, Measure.add_apply]
    exact le_add_self
  have hAn : νn A = 0 := nonpos_iff_eq_zero.mp ((hnLe A).trans hApos.le)
  have hA : {x | dn x ≠ 0} = A := by
    ext x
    simp [dn, A]
  have hβA : β A = 0 := by
    have hh := (withDensity_apply_eq_zero hdn).mp hAn
    rwa [hA, inter_self] at hh
  have hzero : νn = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rwa [withDensity_apply_eq_zero hdn, hA, inter_univ]
  refine ⟨by simpa only [hzero, add_zero] using hEq, ?_⟩
  refine (mem_ae_iff.2 ?_ : {x | 0 ≤ f x} ∈ ae β)
  simpa only [compl_ofPred, not_le] using hβA

theorem IsWrightFisherSelectionMutationWindowLaw.neutral_endpoint_eq_spectral_density
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    {T : ℝ≥0} (hP : IsWrightFisherSelectionMutationWindowLaw 0 a b T μ P)
    (p : ℕ → ℝ[X]) (hdeg : ∀ n, (p n).natDegree = n)
    (heigen : ∀ n, wfMutationPolynomialGenerator a b (p n) =
      -C (wfNeutralEigenvalue a b n) * p n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1)
    (horth : ∀ n m, n ≠ m → (∫ y, (p n).eval y * (p m).eval y ∂betaMeasure a b) = 0)
    {t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) :
    let D := wfNeutralEndpointDensity a b p μ t
    Continuous D ∧ (∀ᵐ y ∂betaMeasure a b, 0 ≤ D y) ∧
      P.map (fun w => w t) = (betaMeasure a b).withDensity (fun y => ENNReal.ofReal (D y)) := by
  intro D
  classical
  let : IsProbabilityMeasure P := hP.1
  let β := betaMeasure a b
  let : IsProbabilityMeasure β := isProbabilityMeasureBeta ha hb
  let ν := P.map (fun w => w t)
  have heval (s : ℝ≥0) : Measurable (fun w : C(ℝ≥0, ℝ) => w s) :=
    ContinuousMap.measurable_eval s
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (heval t).aemeasurable).2 inferInstance
  have hν : ν (Icc (0 : ℝ) 1)ᶜ = 0 := by
    apply mem_ae_iff.1
    exact (ae_map_iff (heval t).aemeasurable measurableSet_Icc).2
      (hP.2.2.1.mono fun w hw => hw t)
  have hβ : β (Icc (0 : ℝ) 1)ᶜ = 0 := betaMeasure_Icc_compl a b
  have hI {M : Measure ℝ} [IsFiniteMeasure M] (hM : M (Icc (0 : ℝ) 1)ᶜ = 0)
      {g : ℝ → ℝ} (hg : Continuous g) : Integrable g M :=
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hM)) ▸
      hg.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨B, hB0, hB, hBsum⟩ := exists_neutral_spectral_summable_majorant ha hb p
    (fun n => (hdeg n).le) hnorm
  let u (n : ℕ) := Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) * B n ^ 2
  let M (n : ℕ) := ∫ x, (p n).eval x ∂μ
  let U (n : ℕ) (y : ℝ) := Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) *
    M n * (p n).eval (clampUnit y)
  have hu : Summable u := hBsum t ht
  have hM (n : ℕ) : |M n| ≤ B n := by
    have hh := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun w => (p n).eval (w (0 : ℝ≥0)))
      (hP.2.2.1.mono fun w hw => by simpa only [Real.norm_eq_abs] using hB n _ (hw 0))
    change |∫ x, (p n).eval x ∂μ| ≤ B n
    rw [← hP.2.1, integral_map (heval 0).aemeasurable (p n).continuous.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
  have hUc (n : ℕ) : Continuous (U n) :=
    continuous_const.mul ((p n).continuous.comp continuous_clampUnit)
  have hUb (n : ℕ) (y : ℝ) : ‖U n y‖ ≤ u n := by
    simp only [U, u, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    rw [mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hM n) (hB n _ (clampUnit_mem y)) (abs_nonneg _) (hB0 n))
      (Real.exp_pos _).le
  have hD : Continuous D := continuous_tsum hUc hu hUb
  have hReg (n : ℕ) :
      (∫ y, (p n).eval y ∂ν) = Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) * M n := by
    have hh := hP.polynomial_eigenfunction_regression (lam := wfNeutralEigenvalue a b n) (p n)
      (fun x _ => by rw [← wfMutationPolynomialGenerator_eval, heigen n]
                     simp only [eval_mul, eval_neg, eval_C])
      0 t zero_le htT 0 Fin.elim0 (fun j => j.elim0) (BoundedContinuousFunction.const _ (1 : ℝ))
    change (∫ y, (p n).eval y ∂ν) = Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) *
      ∫ x, (p n).eval x ∂μ
    rw [integral_map (heval t).aemeasurable (p n).continuous.aestronglyMeasurable, ← hP.2.1,
      integral_map (heval 0).aemeasurable (p n).continuous.aestronglyMeasurable]
    simpa only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero, sub_zero] using hh
  have hTest (m : ℕ) : (∫ y, (p m).eval y ∂ν) = ∫ y, (p m).eval y * D y ∂β := by
    let F (n : ℕ) (y : ℝ) := (p m).eval y * U n y
    have hFi (n : ℕ) : Integrable (F n) β := hI hβ ((p m).continuous.mul (hUc n))
    have hFs : Summable (fun n => ∫ y, ‖F n y‖ ∂β) := by
      refine (hu.mul_left (B m)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_)
      have hm : (∫ y, ‖F n y‖ ∂β) ≤ ∫ _ : ℝ, B m * u n ∂β := by
        apply integral_mono_ae (hFi n).norm (integrable_const _)
        filter_upwards [mem_ae_iff.2 hβ] with y hy
        change ‖(p m).eval y * U n y‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs ((p m).eval y)]
        exact mul_le_mul (hB m y hy) (hUb n y) (norm_nonneg _) (hB0 m)
      simpa only [integral_const, probReal_univ, one_smul] using hm
    have hSeries : (∫ y, (p m).eval y * D y ∂β) = ∑' n, ∫ y, F n y ∂β := by
      rw [MeasureTheory.integral_tsum_of_summable_integral_norm hFi hFs]
      apply integral_congr_ae
      filter_upwards [] with y
      change (p m).eval y * (∑' n, U n y) = ∑' n, (p m).eval y * U n y
      exact (tsum_mul_left).symm
    have hCoeff (n : ℕ) : (∫ y, F n y ∂β) =
        (Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) * M n) *
          ∫ y, (p n).eval y * (p m).eval y ∂β := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [mem_ae_iff.2 hβ] with y hy
      simp only [F, U, clampUnit_of_mem hy]
      ring
    rw [hReg, hSeries, tsum_eq_single m (fun n hn => by rw [hCoeff, horth n m hn, mul_zero]),
      hCoeff]
    have hnorm' : (∫ y, (p m).eval y ^ 2 ∂β) = 1 := hnorm m
    simp only [← pow_two, hnorm', mul_one]
  let S : Polynomial.Sequence ℝ := {
    elems' := p
    degree_eq' := fun n => by
      have hn : p n ≠ 0 := by
        intro hz
        have hh := hnorm n
        rw [hz] at hh
        simp at hh
      rw [degree_eq_natDegree hn, hdeg n] }
  have hUnit (n : ℕ) : IsUnit (S n).leadingCoeff :=
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero n))
  let basis := S.basis hUnit
  have hbasis (n : ℕ) : basis n = p n := by
    simp only [basis, Polynomial.Sequence.basis_eq_self]
    rfl
  have hAll (q : ℝ[X]) : (∫ y, q.eval y ∂ν) = ∫ y, q.eval y * D y ∂β := by
    let e := basis.repr q
    have hExpand : q = ∑ n ∈ e.support, e n • p n := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, hbasis] using
        (basis.linearCombination_repr q).symm
    rw [hExpand]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul]
    rw [integral_finsetSum _ (fun n _ => (hI hν (p n).continuous).const_mul (e n)),
      integral_finsetSum _ (fun n _ => ((hI hβ ((p n).continuous.mul hD)).const_mul (e n)).congr
        (ae_of_all _ fun y => (mul_assoc (e n) ((p n).eval y) (D y)).symm))]
    simp_rw [mul_assoc, integral_const_mul, hTest]
  obtain ⟨hEq, hNonneg⟩ := measure_eq_withDensity_of_polynomial_tests hν hβ hD hAll
  exact ⟨hD, hNonneg, hEq⟩

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_endpoint_eq_spectral_density
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b μ P)
    (p : ℕ → ℝ[X]) (hdeg : ∀ n, (p n).natDegree = n)
    (heigen : ∀ n, wfMutationPolynomialGenerator a b (p n) =
      -C (wfNeutralEigenvalue a b n) * p n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1)
    (horth : ∀ n m, n ≠ m → (∫ y, (p n).eval y * (p m).eval y ∂betaMeasure a b) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    let D := wfNeutralEndpointDensity a b p μ t
    Continuous D ∧ (∀ᵐ y ∂betaMeasure a b, 0 ≤ D y) ∧
      P.map (fun w => w t) = (betaMeasure a b).withDensity (fun y => ENNReal.ofReal (D y)) :=
  (hP.windowLaw t).neutral_endpoint_eq_spectral_density ha hb p hdeg heigen hnorm horth ht le_rfl

theorem neutral_window_endpoint_spectral_density_eventual_bounds
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : ℕ → ℝ[X]) (hp0 : p 0 = 1) (hdeg : ∀ n, (p n).natDegree ≤ n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      ∀ t : ℝ≥0, T ≤ t → IsWrightFisherSelectionMutationWindowLaw 0 a b t μ P → ∀ y,
        |wfNeutralEndpointDensity a b p μ t y - 1| ≤ 1 / 2 := by
  obtain ⟨B, hB0, hB, hSum⟩ := exists_neutral_spectral_summable_majorant ha hb p hdeg hnorm
  let gap := (a + b) / 2
  have hg : 0 < gap := by unfold gap; positivity
  let U (n : ℕ) := Real.exp (-(wfNeutralEigenvalue a b n)) * B n ^ 2
  have hU : Summable U := by simpa only [U, mul_one] using hSum 1 zero_lt_one
  have hTail : Summable (fun n => U (n + 1)) := (summable_nat_add_iff 1).2 hU
  let C := ∑' n, U (n + 1)
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by unfold U; positivity)
  let T := (1 + 2 * C / gap).toNNReal
  have hT0 : 0 < 1 + 2 * C / gap := by positivity
  have hT : 0 < T := Real.toNNReal_pos.mpr hT0
  refine ⟨T, hT, ?_⟩
  intro μ P t ht hP y
  let : IsProbabilityMeasure P := hP.1
  have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w (0 : ℝ≥0)) :=
    ContinuousMap.measurable_eval _
  let : IsProbabilityMeasure μ := hP.2.1 ▸
    (Measure.isProbabilityMeasure_map_iff heval.aemeasurable).2 inferInstance
  have ht' : 1 + 2 * C / gap ≤ (t : ℝ) := by
    have hh : (T : ℝ) ≤ (t : ℝ) := ht
    rwa [Real.coe_toNNReal _ hT0.le] at hh
  have ht1 : (1 : ℝ) ≤ t := (le_add_of_nonneg_right (by positivity)).trans ht'
  let M (n : ℕ) := ∫ x, (p n).eval x ∂μ
  let A (n : ℕ) := Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) *
    M n * (p n).eval (clampUnit y)
  have hM (n : ℕ) : |M n| ≤ B n := by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun w => (p n).eval (w (0 : ℝ≥0)))
      (hP.2.2.1.mono fun w hw => by simpa only [Real.norm_eq_abs] using hB n _ (hw 0))
    change |∫ x, (p n).eval x ∂μ| ≤ B n
    rw [← hP.2.1, integral_map heval.aemeasurable (p n).continuous.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  have hA (n : ℕ) :
      ‖A n‖ ≤ Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) * B n ^ 2 := by
    simp only [A, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    rw [mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hM n) (hB n _ (clampUnit_mem y)) (abs_nonneg _) (hB0 n))
      (Real.exp_pos _).le
  have hAs : Summable A := (hSum t (hT.trans_le ht)).of_norm_bounded hA
  have hA0 : A 0 = 1 := by
    simp [A, M, hp0, wfNeutralEigenvalue]
  have hTailBound (n : ℕ) :
      ‖A (n + 1)‖ ≤ Real.exp (-gap * ((t : ℝ) - 1)) * U (n + 1) := by
    have hRate : gap ≤ wfNeutralEigenvalue a b (n + 1) := by
      have h := (strictMono_wfNeutralEigenvalue (add_pos ha hb)).monotone
        (show 1 ≤ n + 1 by omega)
      simpa [gap, wfNeutralEigenvalue] using h
    refine (hA (n + 1)).trans ?_
    unfold U
    rw [← mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hRate (sub_nonneg.mpr ht1)
    linarith
  have hEnd : Real.exp (-gap * ((t : ℝ) - 1)) * C ≤ 1 / 2 := by
    have htC : 2 * C ≤ gap * ((t : ℝ) - 1) := by
      have h := (div_le_iff₀ hg).mp (show 2 * C / gap ≤ (t : ℝ) - 1 by linarith)
      simpa only [mul_comm] using h
    have hh := Real.add_one_le_exp (gap * ((t : ℝ) - 1))
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hTailS : Summable (fun n => ‖A (n + 1)‖) :=
    (hTail.mul_left (Real.exp (-gap * ((t : ℝ) - 1)))).of_nonneg_of_le
      (fun _ => norm_nonneg _) hTailBound
  calc
    _ = ‖∑' n, A (n + 1)‖ := by
      change |(∑' n, A n) - 1| = _
      rw [hAs.tsum_eq_zero_add, hA0, add_sub_cancel_left, Real.norm_eq_abs]
    _ ≤ ∑' n, ‖A (n + 1)‖ := norm_tsum_le_tsum_norm hTailS
    _ ≤ ∑' n, Real.exp (-gap * ((t : ℝ) - 1)) * U (n + 1) :=
      hTailS.tsum_le_tsum hTailBound (hTail.mul_left _)
    _ = Real.exp (-gap * ((t : ℝ) - 1)) * C := tsum_mul_left
    _ ≤ _ := hEnd

theorem neutral_endpoint_spectral_density_eventual_bounds
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : ℕ → ℝ[X]) (hp0 : p 0 = 1) (hdeg : ∀ n, (p n).natDegree ≤ n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 a b μ P →
      ∀ t : ℝ≥0, T ≤ t → ∀ y,
        |wfNeutralEndpointDensity a b p μ t y - 1| ≤ 1 / 2 := by
  obtain ⟨T, hT, hB⟩ :=
    neutral_window_endpoint_spectral_density_eventual_bounds ha hb p hp0 hdeg hnorm
  exact ⟨T, hT, fun hP t ht => hB t ht (hP.windowLaw t)⟩

theorem neutral_window_endpoint_eventual_minorization
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      ∀ t : ℝ≥0, T ≤ t → IsWrightFisherSelectionMutationWindowLaw 0 a b t μ P →
        ENNReal.ofReal (1 / 2) • betaMeasure a b ≤ P.map (fun w => w t) ∧
          P.map (fun w => w t) ≤ ENNReal.ofReal (3 / 2) • betaMeasure a b := by
  obtain ⟨p, hp0, h, horth⟩ := exists_neutral_normalized_eigenpolynomial_family ha hb
  have hdeg (n : ℕ) : (p n).natDegree = n := (h n).1
  have heigen (n : ℕ) := (h n).2.1
  have hnorm (n : ℕ) := (h n).2.2
  obtain ⟨T, hT, hbound⟩ := neutral_window_endpoint_spectral_density_eventual_bounds ha hb p hp0
    (fun n => (hdeg n).le) hnorm
  refine ⟨T, hT, ?_⟩
  intro μ P t ht hP
  obtain ⟨_, _, hDensity⟩ :=
    hP.neutral_endpoint_eq_spectral_density ha hb p hdeg heigen hnorm horth (hT.trans_le ht) le_rfl
  rw [hDensity]
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have h := (abs_le.mp (hbound t ht hP y)).1
      linarith)
  · rw [← withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have h := (abs_le.mp (hbound t ht hP y)).2
      linarith)

theorem neutral_endpoint_eventual_minorization
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 a b μ P →
      ∀ t : ℝ≥0, T ≤ t →
        ENNReal.ofReal (1 / 2) • betaMeasure a b ≤ P.map (fun w => w t) ∧
          P.map (fun w => w t) ≤ ENNReal.ofReal (3 / 2) • betaMeasure a b := by
  obtain ⟨T, hT, hB⟩ := neutral_window_endpoint_eventual_minorization ha hb
  exact ⟨T, hT, fun hP t ht => hB t ht (hP.windowLaw t)⟩

theorem IsWrightFisherSelectionMutationDiffusionLaw.neutral_transition_eq_spectral_density
    {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 a b x P)
    (p : ℕ → ℝ[X]) (hdeg : ∀ n, (p n).natDegree = n)
    (heigen : ∀ n, wfMutationPolynomialGenerator a b (p n) =
      -C (wfNeutralEigenvalue a b n) * p n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1)
    (horth : ∀ n m, n ≠ m → (∫ y, (p n).eval y * (p m).eval y ∂betaMeasure a b) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    let K (y : ℝ) := ∑' n, Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) *
      (p n).eval x * (p n).eval (clampUnit y)
    Continuous K ∧ (∀ᵐ y ∂betaMeasure a b, 0 ≤ K y) ∧
      P.map (fun w => w t) = (betaMeasure a b).withDensity (fun y => ENNReal.ofReal (K y)) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hInit : IsWrightFisherSelectionMutationInitialLaw 0 a b (Measure.dirac x) P := by
    refine ⟨inferInstance, ?_, hP.mem, hP.martingale⟩
    rw [Measure.map_congr hP.start, Measure.map_const, measure_univ, one_smul]
  intro K
  have hK : wfNeutralEndpointDensity a b p (Measure.dirac x) t = K := by
    funext y
    simp only [wfNeutralEndpointDensity, K, integral_dirac]
  have h := hInit.neutral_endpoint_eq_spectral_density ha hb p hdeg heigen hnorm horth ht
  change Continuous (wfNeutralEndpointDensity a b p (Measure.dirac x) t) ∧ _ at h
  simpa only [hK] using h

end Rhone.Diffusion
