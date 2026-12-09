/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.Covariance
public import Rhone.Diffusion.Polynomial.StationarySerialMeanGeometry

/-! # Actual stationary serial-sample mean-square error and effective sampling variance. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_serial_mean_error
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0)
    (delta : ℝ≥0) (hdelta : 0 < delta) (n : ℕ) (hn : 1 ≤ n) :
    let theta : ℝ := theta1 + theta2
    let m : ℝ := theta1 / theta
    let V : ℝ := theta1 * theta2 / (theta ^ 2 * (theta + 1))
    let r : ℝ := Real.exp (-theta * (delta : ℝ) / 2)
    let A : C(ℝ≥0, ℝ) → ℝ := fun w =>
      (1 / (n : ℝ)) * ∑ j : Fin n, w (((j : ℕ) : ℝ≥0) * delta)
    Integrable A P ∧ (∫ w, A w ∂P) = m ∧
      Integrable (fun w => (A w - m) ^ 2) P ∧
      (∫ w, (A w - m) ^ 2 ∂P) =
        V * ((n : ℝ) * (1 + r) / (1 - r) -
          2 * r * (1 - r ^ n) / (1 - r) ^ 2) / (n : ℝ) ^ 2 ∧
      (∫ w, (A w - m) ^ 2 ∂P) ≤
        V * (1 + r) / ((1 - r) * (n : ℝ)) := by
  intro theta m V r A
  classical
  have : IsProbabilityMeasure P := hP.1
  have htheta : 0 < theta := add_pos h1 h2
  have hm0 : 0 < m := div_pos h1 htheta
  have hm1 : m < 1 := (div_lt_one htheta).mpr (by dsimp only [theta]; linarith)
  have hV : 0 < V := div_pos (mul_pos h1 h2)
    (mul_pos (pow_pos htheta 2) (by linarith))
  have hd : 0 < (delta : ℝ) := by exact_mod_cast hdelta
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos htheta) hd)
      (by norm_num))
  have hrne : r ≠ 1 := ne_of_lt hr1
  have hD : 0 < 1-r := sub_pos.mpr hr1
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let M : ℕ → ℝ → ℝ := wfHistMoment P ∅ (fun _ => 0)
  have hmarg (k : ℕ) (u : ℝ) : M k u = ∫ z, clampUnit z ^ k ∂mu0 := by
    dsimp [M,wfHistMoment]
    simp only [mul_one]
    rw [← hstat u.toNNReal,integral_map (f := fun z : ℝ => clampUnit z ^ k)
      (continuous_eval_const u.toNNReal).aemeasurable
      (continuous_clampUnit.pow k).aestronglyMeasurable]
  have hmoment (k : ℕ) (u : ℝ) : M k u = M k 0 :=
    (hmarg k u).trans (hmarg k 0).symm
  have hzero : M 0 0 = 1 := by simp [M,wfHistMoment]
  have hrec (k : ℕ) :
      (wfMomentRate k+(k : ℝ)*theta1/2)*(M (k-1) 0-M k 0)-
        (k : ℝ)*theta2/2*M k 0 = 0 := by
    have h := wfHistMoment_integral_eq_initialLaw hP ∅ (fun _ => 0)
      (u0 := 0) (by simp) k (t := 1) (by norm_num)
    change M k 1 = M k 0+∫ u in (0 : ℝ)..1,
      (wfMomentRate k+(k : ℝ)*theta1/2)*(M (k-1) u-M k u)+
        (-0)*(k : ℝ)*(M (k+1) u-M k u)-(k : ℝ)*theta2/2*M k u at h
    simp only [hmoment,neg_zero,zero_mul,add_zero,
      intervalIntegral.integral_const,sub_zero,one_smul] at h
    linarith
  have hmean : M 1 0 = m := by
    have h := hrec 1
    norm_num [wfMomentRate,hzero] at h
    apply (eq_div_iff htheta.ne').mpr
    dsimp only [theta]
    nlinarith
  have hRawMean (t : ℝ≥0) : (∫ w, w t ∂P) = m := by
    have h : M 1 (t : ℝ) = m := (hmoment 1 _).trans hmean
    have hc : (∫ w, clampUnit (w t) ∂P) = m := by
      simpa only [M,wfHistMoment,Finset.prod_empty,pow_one,mul_one,Real.toNNReal_coe] using h
    rw [← hc]
    apply integral_congr_ae
    filter_upwards [hP.2.2.1] with w hw
    exact (clampUnit_of_mem (hw t)).symm
  have hEvalInt (t : ℝ≥0) : Integrable (fun w : C(ℝ≥0,ℝ) => w t) P := by
    apply Integrable.of_bound (continuous_eval_const t).aestronglyMeasurable 1
    filter_upwards [hP.2.2.1] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (hw t).1]
    exact (hw t).2
  let time : Fin n → ℝ≥0 := fun j => ((j : ℕ) : ℝ≥0)*delta
  let Z : Fin n → C(ℝ≥0,ℝ) → ℝ := fun j w => w (time j)-m
  have hAcont : Continuous A := by dsimp only [A]; fun_prop
  have hArange : ∀ᵐ w ∂P, A w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hP.2.2.1] with w hw
    have hsum0 : 0 ≤ ∑ j : Fin n, w (time j) :=
      Finset.sum_nonneg fun j _ => (hw _).1
    have hsum1 : (∑ j : Fin n, w (time j)) ≤ (n : ℝ) := by
      have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
        (hw (time j)).2)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h
    change (1/(n : ℝ))*(∑ j : Fin n, w (time j)) ∈ Icc (0 : ℝ) 1
    constructor
    · positivity
    · rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_one hN).mpr hsum1
  have hAint : Integrable A P := by
    apply Integrable.of_bound hAcont.aestronglyMeasurable 1
    filter_upwards [hArange] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact hw.2
  have hAmean : (∫ w, A w ∂P) = m := by
    change (∫ w, (1/(n : ℝ))*(∑ j : Fin n, w (time j)) ∂P) = m
    rw [integral_const_mul,integral_finsetSum Finset.univ
      (fun j _ => hEvalInt (time j))]
    simp only [hRawMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hN.ne']
  have hSInt : Integrable (fun w => (A w-m)^2) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hArange] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have habs : |A w-m| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) habs (n := 2)
  have hZbound (j : Fin n) : ∀ᵐ w ∂P, ‖Z j w‖ ≤ 1 := by
    filter_upwards [hP.2.2.1] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [Z]; linarith [(hw (time j)).1],
      by dsimp only [Z]; linarith [(hw (time j)).2]⟩
  have hProdInt (i j : Fin n) : Integrable (fun w => Z i w*Z j w) P := by
    apply Integrable.of_bound (by dsimp only [Z]; fun_prop) 1
    filter_upwards [hZbound i,hZbound j] with w hi hj
    rw [norm_mul]
    nlinarith [norm_nonneg (Z i w),norm_nonneg (Z j w)]
  have hCovOrdered (i j : Fin n) (hij : (i : ℕ) ≤ (j : ℕ)) :
      (∫ w, Z i w*Z j w ∂P) = V*r^Nat.dist (i : ℕ) (j : ℕ) := by
    have ht : time i ≤ time j := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) delta.coe_nonneg
    have h := hP.mutation_stationary_covariance h1 h2 hstat (time i) (time j) ht
    have hCoeff : theta1*theta2/((theta1+theta2)^2*(1+theta1+theta2)) = V := by
      dsimp only [V,theta]
      congr 1
      ring_nf
    have h' : (∫ w, Z i w*Z j w ∂P) =
        V*Real.exp (-theta*((time j : ℝ)-(time i : ℝ))/2) := by
      simpa only [Z,m,theta,hCoeff] using h
    have hTime : (time j : ℝ)-(time i : ℝ) =
        (((j : ℕ)-(i : ℕ) : ℕ) : ℝ)*(delta : ℝ) := by
      simp only [time,NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_sub hij]
      ring_nf
    have hExp : Real.exp (-theta*((time j : ℝ)-(time i : ℝ))/2) =
        r^Nat.dist (i : ℕ) (j : ℕ) := by
      rw [Nat.dist_eq_sub_of_le hij]
      dsimp only [r]
      rw [← Real.exp_nat_mul,hTime]
      congr 1
      ring_nf
    rw [hExp] at h'
    exact h'
  have hCov (i j : Fin n) : (∫ w, Z i w*Z j w ∂P) =
      V*r^Nat.dist (i : ℕ) (j : ℕ) := by
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · exact hCovOrdered i j hij
    · have h := hCovOrdered j i (le_of_not_ge hij)
      rw [Nat.dist_comm] at h
      convert h using 1
      congr 1
      funext w
      ring_nf
  have hCenter (w : C(ℝ≥0,ℝ)) : A w-m = (1/(n : ℝ))*∑ j : Fin n, Z j w := by
    change (1/(n : ℝ))*(∑ j : Fin n, w (time j))-m =
      (1/(n : ℝ))*∑ j : Fin n, (w (time j)-m)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hN.ne']
  have hSquare (w : C(ℝ≥0,ℝ)) : (A w-m)^2 =
      (1/(n : ℝ)^2)*(∑ i : Fin n, ∑ j : Fin n, Z i w*Z j w) := by
    rw [hCenter,mul_pow,one_div_pow,pow_two (∑ j : Fin n, Z j w),Fintype.sum_mul_sum]
  have hSumInt (i : Fin n) : Integrable (fun w => ∑ j : Fin n, Z i w*Z j w) P :=
    integrable_finsetSum Finset.univ (fun j _ => hProdInt i j)
  have hIntSum : (∫ w, (∑ i : Fin n, ∑ j : Fin n, Z i w*Z j w) ∂P) =
      ∑ i : Fin n, ∑ j : Fin n, ∫ w, Z i w*Z j w ∂P := by
    rw [integral_finsetSum Finset.univ (fun i _ => hSumInt i)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum Finset.univ (fun j _ => hProdInt i j)
  have hFullSum : (∑ i : Fin n, ∑ j : Fin n, V*r^Nat.dist (i : ℕ) (j : ℕ)) =
      V*(∑ i : Fin n, ∑ j : Fin n, r^Nat.dist (i : ℕ) (j : ℕ)) := by
    simp only [Finset.mul_sum]
  have hMSE : (∫ w, (A w-m)^2 ∂P) =
      V*((n : ℝ)*(1+r)/(1-r)-2*r*(1-r^n)/(1-r)^2)/(n : ℝ)^2 := by
    rw [integral_congr_ae (Eventually.of_forall hSquare),integral_const_mul,hIntSum]
    simp_rw [hCov]
    rw [hFullSum,sum_geometric_natDist_eq n r hrne]
    ring_nf
  refine ⟨hAint,hAmean,hSInt,hMSE,?_⟩
  have hRem : 0 ≤ 2*r*(1-r^n)/(1-r)^2 := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0.le)
      (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))) (sq_nonneg _)
  rw [hMSE]
  calc
    _ ≤ (V*((n : ℝ)*(1+r)/(1-r)))/(n : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    _ = V*(1+r)/((1-r)*(n : ℝ)) := by
      field_simp [hN.ne',hD.ne']

theorem wrightFisherMutation_stationarySerialMeanLaw_exists
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2
        (ProbabilityTheory.betaMeasure theta1 theta2) P ∧
      (∀ t : ℝ≥0, P.map (fun w => w t) =
        ProbabilityTheory.betaMeasure theta1 theta2) ∧
      (∀ a : ℝ≥0, P.map (wfSMShiftPath a) = P) ∧
      ∀ delta : ℝ≥0, 0 < delta →
        let theta : ℝ := theta1 + theta2
        let m : ℝ := theta1 / theta
        let V : ℝ := theta1 * theta2 / (theta ^ 2 * (theta + 1))
        let r : ℝ := Real.exp (-theta * (delta : ℝ) / 2)
        let A : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n w =>
          (1 / (n : ℝ)) * ∑ j : Fin n, w (((j : ℕ) : ℝ≥0) * delta)
        (∀ n : ℕ, 1 ≤ n →
          Integrable (A n) P ∧ (∫ w, A n w ∂P) = m ∧
          Integrable (fun w => (A n w - m) ^ 2) P ∧
          (∫ w, (A n w - m) ^ 2 ∂P) =
            V * ((n : ℝ) * (1 + r) / (1 - r) -
              2 * r * (1 - r ^ n) / (1 - r) ^ 2) / (n : ℝ) ^ 2 ∧
          (∫ w, (A n w - m) ^ 2 ∂P) ≤
            V * (1 + r) / ((1 - r) * (n : ℝ))) ∧
        Filter.Tendsto
          (fun n : ℕ => (n : ℝ) * (∫ w, (A n w - m) ^ 2 ∂P))
          Filter.atTop (nhds (V * (1 + r) / (1 - r))) ∧
        0 < V * (1 + r) / (1 - r) := by
  obtain ⟨P,hP,hmarg,hshift,_⟩ := wrightFisherMutation_stationaryCovarianceLaw_exists h1 h2
  refine ⟨P,hP,hmarg,hshift,?_⟩
  intro delta hdelta theta m V r A
  have htheta : 0 < theta := add_pos h1 h2
  have hV : 0 < V := div_pos (mul_pos h1 h2)
    (mul_pos (pow_pos htheta 2) (by linarith))
  have hd : 0 < (delta : ℝ) := by exact_mod_cast hdelta
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos htheta) hd)
      (by norm_num))
  have hD : 0 < 1-r := sub_pos.mpr hr1
  have hE (n : ℕ) (hn : 1 ≤ n) :=
    hP.mutation_stationary_serial_mean_error h1 h2 hmarg delta hdelta n hn
  refine ⟨fun n hn => hE n hn,?_,by positivity⟩
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hNat
  have hRem : Tendsto (fun n : ℕ => (2*r*(1-r^n)/(1-r)^2)*(n : ℝ)⁻¹)
      atTop (nhds (0 : ℝ)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hPow).const_mul (2*r)).div_const
      ((1-r)^2)
    simpa only [mul_zero] using h.mul hInv
  have hMain : Tendsto (fun n : ℕ =>
      V*((1+r)/(1-r)-(2*r*(1-r^n)/(1-r)^2)*(n : ℝ)⁻¹)) atTop
      (nhds (V*(1+r)/(1-r))) := by
    simpa only [sub_zero,mul_div_assoc] using
      ((tendsto_const_nhds (x := (1+r)/(1-r))).sub hRem).const_mul V
  apply hMain.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have heq := (hE n hn).2.2.2.1
  change (∫ w, (A n w-m)^2 ∂P) =
    V*((n : ℝ)*(1+r)/(1-r)-2*r*(1-r^n)/(1-r)^2)/(n : ℝ)^2 at heq
  rw [heq]
  field_simp [hn0,hD.ne']

end Rhone.Diffusion
