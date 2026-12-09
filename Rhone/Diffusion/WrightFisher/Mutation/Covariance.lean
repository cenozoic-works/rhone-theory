/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.Relaxation
public import Rhone.Diffusion.WrightFisher.StationaryPathLaw
public import Rhone.Diffusion.WrightFisher.Mutation.Stationary

/-!
# Stationary neutral-mutation path covariance

Source: durrett2008, 7.5, eq. (7.3), p. 254. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set Probability
open scoped NNReal

theorem wfMutation_initialLaw_histMoment_relaxation
    {theta1 theta2 : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {a : ℝ≥0}
    (hS : ∀ u ∈ S, u ≤ a) {t : ℝ} (ht : (a : ℝ) ≤ t) :
    wfHistMoment P S e 1 t =
      wfHistMoment P S e 1 a * Real.exp (-(theta1 + theta2) * (t - a) / 2) +
        theta1 / (theta1 + theta2) * wfHistMoment P S e 0 a *
          (1 - Real.exp (-(theta1 + theta2) * (t - a) / 2)) := by
  have := hP.1
  let M : ℝ → ℝ := wfHistMoment P S e 1
  let c : ℝ := wfHistMoment P S e 0 a
  let B : ℝ := (theta1 + theta2) / 2
  let q : ℝ := theta1 / (theta1 + theta2) * c
  have hM : Continuous M := continuous_wfHistMoment P S e 1
  have hzero (u : ℝ) : wfHistMoment P S e 0 u = c := by
    simp only [wfHistMoment, pow_zero, one_mul, c]
  have hq : B * q = theta1 / 2 * c := by
    by_cases hz : theta1 + theta2 = 0
    · have hz1 : theta1 = 0 := by linarith
      simp [B, q, hz1]
    · dsimp [B, q]
      field_simp
  let G : ℝ → ℝ := fun u => theta1 / 2 * (c - M u) - theta2 / 2 * M u
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hint (u : ℝ) (hu : (a : ℝ) ≤ u) : M u = M a + ∫ v in (a : ℝ)..u, G v := by
    simpa [M, G, hzero, wfMomentRate] using
      wfHistMoment_integral_eq_initialLaw hP S e hS 1 hu
  have hderiv (u : ℝ) (hu : (a : ℝ) ≤ u) :
      HasDerivWithinAt M (B * (q - M u)) (Ici u) u := by
    have hd : HasDerivWithinAt (fun z => M a + ∫ v in (a : ℝ)..z, G v)
        (G u) (Ici u) u :=
      ((hGc.integral_hasStrictDerivAt a u).hasDerivAt.const_add (M a)).hasDerivWithinAt
    have he : G u = B * (q - M u) := by dsimp [G, B] at *; nlinarith [hq]
    rw [← he]
    exact hd.congr_of_mem (fun z hz => hint z (hu.trans hz)) self_mem_Ici
  let g : ℝ → ℝ := fun u =>
    M a * Real.exp (-B * (u - a)) + q * (1 - Real.exp (-B * (u - a)))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgderiv (u : ℝ) : HasDerivAt g (B * (q - g u)) u := by
    have hd := (((hasDerivAt_id u).sub_const (a : ℝ)).const_mul (-B)).exp
    convert (hd.const_mul (M a)).add ((hd.const_sub 1).const_mul q) using 1
    · rfl
    · dsimp [g]; ring_nf
  let f : ℝ → ℝ := fun u => M u - g u
  have hf : Continuous f := hM.sub hg
  have hfderiv (u : ℝ) (hu : u ∈ Ico (a : ℝ) t) :
      HasDerivWithinAt f (-B * f u) (Ici u) u := by
    convert (hderiv u hu.1).sub (hgderiv u).hasDerivWithinAt using 1
    dsimp [f]
    ring_nf
  have hfzero : f a = 0 := by simp [f, g]
  have hbound (u : ℝ) (_hu : u ∈ Ico (a : ℝ) t) :
      ‖-B * f u‖ ≤ |B| * ‖f u‖ := by
    simp only [norm_mul, norm_neg, Real.norm_eq_abs]
    exact le_rfl
  have heq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf.continuousOn hfderiv hfzero hbound t ⟨ht, le_rfl⟩
  have hfinal : M t = g t := sub_eq_zero.mp heq
  convert hfinal using 1
  dsimp [M, g, B, q, c]
  ring_nf

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_covariance
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ u : ℝ≥0, P.map (fun w => w u) = mu0)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ w, (w s - theta1 / (theta1 + theta2)) *
      (w t - theta1 / (theta1 + theta2)) ∂P) =
      theta1 * theta2 / ((theta1 + theta2) ^ 2 * (1 + theta1 + theta2)) *
        Real.exp (-(theta1 + theta2) * ((t : ℝ) - s) / 2) := by
  have := hP.1
  let T : ℝ := theta1 + theta2
  let mu : ℝ := theta1 / T
  let M : ℕ → ℝ → ℝ := wfHistMoment P ∅ (fun _ => 0)
  have hT : 0 < T := add_pos h1 h2
  have hB : 0 < 1 + T := by linarith
  have hmarg (n : ℕ) (u : ℝ) :
      M n u = ∫ z, clampUnit z ^ n ∂mu0 := by
    dsimp [M, wfHistMoment]
    simp only [mul_one]
    rw [← hstat u.toNNReal, integral_map (f := fun z : ℝ => clampUnit z ^ n)
      (continuous_eval_const u.toNNReal).aemeasurable
      (continuous_clampUnit.pow n).aestronglyMeasurable]
  have hmoment (n : ℕ) (u : ℝ) : M n u = M n 0 := (hmarg n u).trans (hmarg n 0).symm
  have hzero : M 0 0 = 1 := by simp [M, wfHistMoment]
  have hrec (n : ℕ) :
      (wfMomentRate n + (n : ℝ) * theta1 / 2) * (M (n - 1) 0 - M n 0) -
        (n : ℝ) * theta2 / 2 * M n 0 = 0 := by
    have hr := wfHistMoment_integral_eq_initialLaw hP ∅ (fun _ => 0)
      (u0 := 0) (by simp) n (t := 1) (by norm_num)
    change M n 1 = M n 0 + ∫ u in (0 : ℝ)..1,
      (wfMomentRate n + (n : ℝ) * theta1 / 2) * (M (n - 1) u - M n u) +
        (-0) * (n : ℝ) * (M (n + 1) u - M n u) -
        (n : ℝ) * theta2 / 2 * M n u at hr
    simp only [hmoment, neg_zero, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_zero, one_smul] at hr
    linarith
  have hmean : M 1 0 = mu := by
    have hr := hrec 1
    norm_num [wfMomentRate, hzero] at hr
    apply (eq_div_iff (ne_of_gt hT)).mpr
    dsimp [T]
    nlinarith
  have hsecond : (1 + T) * M 2 0 = (1 + theta1) * M 1 0 := by
    have hr := hrec 2
    norm_num [wfMomentRate] at hr
    dsimp [T]
    nlinarith
  have hvar : M 2 0 - mu ^ 2 = theta1 * theta2 / (T ^ 2 * (1 + T)) := by
    have hm2 : M 2 0 = (1 + theta1) * mu / (1 + T) := by
      apply (eq_div_iff (ne_of_gt hB)).mpr
      rw [← hmean]
      nlinarith [hsecond]
    rw [hm2]
    dsimp [mu]
    field_simp [ne_of_gt hT, ne_of_gt hB]
    dsimp [T]
    ring
  have hcross := wfMutation_initialLaw_histMoment_relaxation h1.le h2.le hP
    {s} (fun _ => 1) (a := s) (by simp) (t := (t : ℝ))
    (NNReal.coe_le_coe.mpr hst)
  have hcross' :
      (∫ w, clampUnit (w t) * clampUnit (w s) ∂P) =
        M 2 0 * Real.exp (-T * ((t : ℝ) - s) / 2) +
          mu * M 1 0 * (1 - Real.exp (-T * ((t : ℝ) - s) / 2)) := by
    have hs2 : wfHistMoment P {s} (fun _ => 1) 1 s = M 2 s := by
      simp only [M, wfHistMoment, Finset.prod_singleton, Finset.prod_empty,
        pow_one, mul_one, Real.toNNReal_coe]
      congr 1; funext w; ring
    have hs1 : wfHistMoment P {s} (fun _ => 1) 0 s = M 1 s := by
      simp [M, wfHistMoment]
    rw [hs2, hs1] at hcross
    simp only [hmoment] at hcross
    simpa only [wfHistMoment, Finset.prod_singleton, pow_one, Real.toNNReal_coe]
      using hcross
  have hi (u : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) => clampUnit (w u)) P := by
    refine Integrable.of_bound (C := 1)
      (continuous_clampUnit.comp (continuous_eval_const u)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (clampUnit_mem _).1]
    exact (clampUnit_mem _).2
  have hiprod : Integrable (fun w : C(ℝ≥0, ℝ) =>
      clampUnit (w t) * clampUnit (w s)) P := by
    refine Integrable.of_bound (C := 1)
      (((continuous_clampUnit.comp (continuous_eval_const t)).mul
        (continuous_clampUnit.comp (continuous_eval_const s))).aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (clampUnit_mem _).1 (clampUnit_mem _).1)]
    calc clampUnit (w t) * clampUnit (w s) ≤ 1 * 1 :=
        mul_le_mul (clampUnit_mem _).2 (clampUnit_mem _).2
          (clampUnit_mem _).1 zero_le_one
      _ = 1 := one_mul 1
  have hact : (∫ w, (w s - mu) * (w t - mu) ∂P) =
      (∫ w, clampUnit (w t) * clampUnit (w s) ∂P) -
        mu * M 1 s - mu * M 1 t + mu ^ 2 := by
    have he : ∀ᵐ w ∂P, (w s - mu) * (w t - mu) =
        clampUnit (w t) * clampUnit (w s) - mu * clampUnit (w s) -
          mu * clampUnit (w t) + mu ^ 2 := by
      filter_upwards [hP.2.2.1] with w hw
      rw [clampUnit_of_mem (hw s), clampUnit_of_mem (hw t)]
      ring
    have hsi : Integrable (fun w => mu * clampUnit (w s)) P := (hi s).const_mul mu
    have hti : Integrable (fun w => mu * clampUnit (w t)) P := (hi t).const_mul mu
    have hsubi : Integrable (fun w => clampUnit (w t) * clampUnit (w s) -
        mu * clampUnit (w s)) P := hiprod.sub hsi
    have hdifi : Integrable (fun w => clampUnit (w t) * clampUnit (w s) -
        mu * clampUnit (w s) - mu * clampUnit (w t)) P := hsubi.sub hti
    rw [integral_congr_ae he]
    rw [integral_add (μ := P) (f := fun w : C(ℝ≥0, ℝ) => clampUnit (w t) * clampUnit (w s) -
        mu * clampUnit (w s) - mu * clampUnit (w t)) (g := fun _ : C(ℝ≥0, ℝ) => mu ^ 2)
      hdifi (integrable_const (μ := P) (mu ^ 2))]
    rw [integral_sub (μ := P) (f := fun w : C(ℝ≥0, ℝ) => clampUnit (w t) * clampUnit (w s) -
        mu * clampUnit (w s)) (g := fun w : C(ℝ≥0, ℝ) => mu * clampUnit (w t)) hsubi hti]
    rw [integral_sub (μ := P) (f := fun w : C(ℝ≥0, ℝ) => clampUnit (w t) * clampUnit (w s))
      (g := fun w : C(ℝ≥0, ℝ) => mu * clampUnit (w s)) hiprod hsi,
      integral_const_mul, integral_const_mul]
    simp [M, wfHistMoment]
  change (∫ w, (w s - mu) * (w t - mu) ∂P) = _
  rw [hact, hcross']
  simp only [hmoment, hmean]
  calc
    M 2 0 * Real.exp (-T * ((t : ℝ) - s) / 2) +
        mu * mu * (1 - Real.exp (-T * ((t : ℝ) - s) / 2)) -
        mu * mu - mu * mu + mu ^ 2 =
      (M 2 0 - mu ^ 2) * Real.exp (-T * ((t : ℝ) - s) / 2) := by ring
    _ = _ := by rw [hvar]; dsimp [T]; ring

theorem wrightFisherMutation_stationaryCovarianceLaw_exists
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2
        (ProbabilityTheory.betaMeasure theta1 theta2) P ∧
      (∀ u : ℝ≥0, P.map (fun w => w u) =
        ProbabilityTheory.betaMeasure theta1 theta2) ∧
      (∀ a : ℝ≥0, P.map (wfSMShiftPath a) = P) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        (∫ w, (w s - theta1 / (theta1 + theta2)) *
          (w t - theta1 / (theta1 + theta2)) ∂P) =
          theta1 * theta2 / ((theta1 + theta2) ^ 2 * (1 + theta1 + theta2)) *
            Real.exp (-(theta1 + theta2) * ((t : ℝ) - s) / 2) := by
  obtain ⟨P, hprob, hmem, hmart, hmarg⟩ := wrightFisherMutation_betaMarginalLaw_exists h1 h2
  have hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2
      (ProbabilityTheory.betaMeasure theta1 theta2) P := by
    refine ⟨hprob, hmarg 0, hmem, ?_⟩
    rintro f ⟨p, rfl⟩ s t hst k r hr h
    exact hmart p s t hst k r hr h
  refine ⟨P, hP, hmarg, ?_, fun s t hst =>
    hP.mutation_stationary_covariance h1 h2 hmarg s t hst⟩
  intro a
  have hshift := hP.shift a
  rw [hmarg a] at hshift
  exact IsWrightFisherSelectionMutationInitialLaw.unique h1.le h2.le hshift hP

end Rhone.Diffusion
