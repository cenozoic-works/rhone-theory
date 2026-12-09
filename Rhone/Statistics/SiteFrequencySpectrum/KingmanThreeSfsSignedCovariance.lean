/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Coalescent.KingmanClockMoments
public import Rhone.Coalescent.VariableSizeCoalescent
public import Rhone.Statistics.Identifiability.PoissonRandomField.VariableSizeSfsCovariance
public import Rhone.Statistics.SiteFrequencySpectrum.KingmanThreeSfsTopology

/-! # A negative covariance witness from a short first epoch and small final size -/

@[expose] public section
namespace Rhone.Statistics

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem covariance_perturbed_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R E B : Ω → ℝ}
    (hR : MemLp R 2 μ) (hE : MemLp E 2 μ) (hB : MemLp B 2 μ)
    (hpos : 0 < variance R μ)
    (hEv : variance E μ ≤ variance R μ / 100)
    (hBv : variance B μ ≤ variance R μ / 100) (c : ℝ) :
    cov[fun x => c + (-2 * R x + B x), fun x => R x + E x; μ] < 0 := by
  have h₁ := variance_nonneg (fun x => R x + 10 * E x) μ
  rw [variance_fun_add hR (hE.const_mul 10), variance_const_mul, covariance_const_mul_right] at h₁
  have h₂ := variance_nonneg (fun x => R x - 10 * B x) μ
  rw [variance_fun_sub hR (hB.const_mul 10), variance_const_mul, covariance_const_mul_right,
    covariance_comm R] at h₂
  have h₃ := variance_nonneg (fun x => B x - E x) μ
  rw [variance_fun_sub hB hE] at h₃
  have hneg : MemLp (fun x => -2 * R x) 2 μ := hR.const_mul (-2)
  have hsum := (hneg.add hB).integrable (by norm_num)
  change cov[fun x => c + ((fun y => -2 * R y) + B) x, R + E; μ] < 0
  rw [covariance_const_add_left hsum, covariance_add_left hneg hB (hR.add hE),
    covariance_add_right hneg hR hE, covariance_add_right hB hR hE,
    covariance_const_mul_left, covariance_const_mul_left, covariance_self hR.aemeasurable]
  norm_num at h₁ h₂
  linarith

private noncomputable def s : ℝ := 1 / 10000
private noncomputable def δ : ℝ := 1 / 10000000000
private noncomputable def μexp : Measure ℝ := expMeasure 1
private noncomputable def μ : Measure (ℝ × ℝ) := μexp.prod μexp
private local instance : IsProbabilityMeasure μexp := isProbabilityMeasure_expMeasure one_pos
private local instance : IsProbabilityMeasure μ :=
  show IsProbabilityMeasure (μexp.prod μexp) from inferInstance

private noncomputable def U (x : ℝ × ℝ) : ℝ := x.1 / 3
private def V (x : ℝ × ℝ) : ℝ := x.2
private noncomputable def R (x : ℝ × ℝ) : ℝ := max 0 (s - U x)
private noncomputable def C (x : ℝ × ℝ) : ℝ := max 0 (R x - V x)
private noncomputable def W (x : ℝ × ℝ) : ℝ := max 0 (V x - R x)
private noncomputable def E (x : ℝ × ℝ) : ℝ := -C x + δ * W x
private noncomputable def B (x : ℝ × ℝ) : ℝ := E x + 3 * δ * max 0 (U x - s)

private theorem ae_exp_nonneg : ∀ᵐ t ∂μexp, 0 ≤ t := by
  have h := measure_eq_zero_iff_ae_notMem.mp Rhone.Coalescent.expMeasure_one_Iio_zero
  filter_upwards [h] with t ht
  exact le_of_not_gt ht

private theorem ae_UV_nonneg : ∀ᵐ x ∂μ, 0 ≤ U x ∧ 0 ≤ V x := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_exp_nonneg,
    Measure.quasiMeasurePreserving_snd.ae ae_exp_nonneg] with x hx hy
  exact ⟨div_nonneg hx (by norm_num), hy⟩

private theorem exp_integrable_sq : Integrable (fun t : ℝ => t ^ 2) μexp := by
  refine ⟨(by fun_prop : Measurable (fun t : ℝ => t ^ 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ = ∫⁻ t, (ENNReal.ofReal t) ^ 2 ∂μexp := by
      apply lintegral_congr_ae
      filter_upwards [ae_exp_nonneg] with t ht
      rw [Real.enorm_eq_ofReal (sq_nonneg t), ENNReal.ofReal_pow ht]
    _ < ∞ := by
      unfold μexp
      rw [Rhone.Coalescent.lintegral_ofReal_expMeasure_one_sq]
      norm_num

private theorem exp_integral_sq : ∫ t : ℝ, t ^ 2 ∂μexp = 2 := by
  have h : ENNReal.ofReal (∫ t : ℝ, t ^ 2 ∂μexp) = 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal exp_integrable_sq
      (Filter.Eventually.of_forall (fun t : ℝ => sq_nonneg t))]
    calc
      _ = ∫⁻ t, (ENNReal.ofReal t) ^ 2 ∂μexp := by
        apply lintegral_congr_ae
        filter_upwards [ae_exp_nonneg] with t ht
        exact ENNReal.ofReal_pow ht 2
      _ = _ := Rhone.Coalescent.lintegral_ofReal_expMeasure_one_sq
  have hz := integral_nonneg (μ := μexp) (fun t : ℝ => sq_nonneg t)
  simpa [ENNReal.toReal_ofReal hz] using congrArg ENNReal.toReal h

private theorem integral_indicator_rect (a b k : ℝ) :
    (∫ x, (Iic a ×ˢ Iic b).indicator (fun _ : ℝ × ℝ => k) x ∂μ) =
      (μexp (Iic a)).toReal * (μexp (Iic b)).toReal * k := by
  rw [integral_indicator_const k (measurableSet_Iic.prod measurableSet_Iic),
    smul_eq_mul, measureReal_def, μ, Measure.prod_prod, ENNReal.toReal_mul]

private theorem integral_indicator_fst (a k : ℝ) :
    (∫ x, (Iic a ×ˢ (univ : Set ℝ)).indicator (fun _ : ℝ × ℝ => k) x ∂μ) =
      (μexp (Iic a)).toReal * k := by
  rw [integral_indicator_const k (measurableSet_Iic.prod MeasurableSet.univ),
    smul_eq_mul, measureReal_def, μ, Measure.prod_prod, measure_univ, mul_one]

private theorem exp_Iic (t : ℝ) :
    expMeasure 1 (Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-t) else 0) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp

private theorem exp_probability_le {t : ℝ} (ht : 0 ≤ t) :
    (μexp (Iic t)).toReal ≤ t := by
  rw [μexp, exp_Iic, ite_eq_left ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-t)]

private theorem exp_probability_ge {t : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    t / 2 ≤ (μexp (Iic t)).toReal := by
  rw [μexp, exp_Iic, ite_eq_left ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  have h := Real.add_one_le_exp t
  have he : Real.exp (-t) * (1 + t) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (show 1 + t ≤ Real.exp t by linarith)
      (Real.exp_pos (-t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    exact hm
  have hl : 0 ≤ (1 - t) * t := mul_nonneg (sub_nonneg.mpr h₁) ht
  nlinarith

private theorem memLp_U : MemLp U 2 μ := by
  have h := (memLp_two_iff_integrable_sq
    (measurable_id.aestronglyMeasurable (μ := μexp))).mpr exp_integrable_sq
  change MemLp (fun x : ℝ × ℝ => x.1 * 3⁻¹) 2 (μexp.prod μexp)
  simpa only [id, mul_comm] using (h.comp_fst μexp).const_mul (3⁻¹ : ℝ)

private theorem memLp_V : MemLp V 2 μ :=
  ((memLp_two_iff_integrable_sq
    (measurable_id.aestronglyMeasurable (μ := μexp))).mpr exp_integrable_sq).comp_snd μexp

private theorem integral_V_sq : ∫ x, V x ^ 2 ∂μ = 2 := by
  have hm : Measurable (fun y : ℝ => y ^ 2) := by fun_prop
  have h := integral_map (μ := μ) (φ := Prod.snd) (f := fun y : ℝ => y ^ 2)
    measurable_snd.aemeasurable hm.aestronglyMeasurable
  rw [show μ.map Prod.snd = μexp by
    unfold μ
    simp [Measure.map_snd_prod]] at h
  exact h.symm.trans exp_integral_sq

private theorem integral_U_sq : ∫ x, U x ^ 2 ∂μ = 2 / 9 := by
  have hm : Measurable (fun y : ℝ => y ^ 2) := by fun_prop
  have hf : (fun x => U x ^ 2) = fun x : ℝ × ℝ => (1 / 9 : ℝ) * x.1 ^ 2 := by
    funext x
    unfold U
    ring
  have h := integral_map (μ := μ) (φ := Prod.fst) (f := fun y : ℝ => y ^ 2)
    measurable_fst.aemeasurable hm.aestronglyMeasurable
  rw [show μ.map Prod.fst = μexp by
    unfold μ
    simp [Measure.map_fst_prod]] at h
  rw [hf, integral_const_mul, ← h, exp_integral_sq]
  norm_num

private theorem R_le (x : ℝ × ℝ) (hx : 0 ≤ U x) : 0 ≤ R x ∧ R x ≤ s := by
  unfold R
  exact ⟨le_max_left _ _, max_le (by norm_num [s]) (by linarith)⟩

private theorem memLp_R : MemLp R 2 μ := by
  apply (memLp_const s).mono' ((by unfold R U; fun_prop : Measurable R).aestronglyMeasurable)
  filter_upwards [ae_UV_nonneg] with x hx
  obtain ⟨h, h'⟩ := R_le x hx.1
  rwa [Real.norm_of_nonneg h]

private theorem memLp_C : MemLp C 2 μ := by
  apply memLp_R.mono' ((by unfold C R U V; fun_prop : Measurable C).aestronglyMeasurable)
  filter_upwards [ae_UV_nonneg] with x hx
  unfold C
  rw [Real.norm_of_nonneg (le_max_left 0 (R x - V x))]
  exact max_le (le_max_left _ _) (sub_le_self _ hx.2)

private theorem memLp_W : MemLp W 2 μ := by
  apply memLp_V.mono' ((by unfold W R U V; fun_prop : Measurable W).aestronglyMeasurable)
  filter_upwards [ae_UV_nonneg] with x hx
  unfold W
  rw [Real.norm_of_nonneg (le_max_left 0 (V x - R x))]
  exact max_le hx.2 (sub_le_self _ (le_max_left _ _))

private theorem memLp_U_excess : MemLp (fun x => max 0 (U x - s)) 2 μ := by
  apply memLp_U.mono' ((by unfold U; fun_prop :
    Measurable (fun x => max 0 (U x - s))).aestronglyMeasurable)
  filter_upwards [ae_UV_nonneg] with x hx
  rw [Real.norm_of_nonneg (le_max_left 0 (U x - s))]
  exact max_le hx.1 (sub_le_self _ (by norm_num [s]))

private theorem memLp_E : MemLp E 2 μ :=
  memLp_C.neg.add (memLp_W.const_mul δ)

private theorem memLp_B : MemLp B 2 μ :=
  memLp_E.add (memLp_U_excess.const_mul (3 * δ))

private theorem integral_sq_of_memLp {f : ℝ × ℝ → ℝ} (h : MemLp f 2 μ) :
    Integrable (fun x => f x ^ 2) μ :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

private theorem mean_R_bounds : 0 ≤ (∫ x, R x ∂μ) ∧ (∫ x, R x ∂μ) ≤ 3 * s ^ 2 := by
  refine ⟨integral_nonneg (fun _ => le_max_left _ _), ?_⟩
  let T : Set (ℝ × ℝ) := Iic (3 * s) ×ˢ (univ : Set ℝ)
  have hT : MeasurableSet T := measurableSet_Iic.prod MeasurableSet.univ
  have hpoint : R ≤ᵐ[μ] T.indicator (fun _ => s) := by
    filter_upwards [ae_UV_nonneg] with x hx
    by_cases h : x ∈ T
    · rw [indicator_of_mem h]
      exact (R_le x hx.1).2
    · rw [indicator_of_notMem h]
      have hx' : s ≤ U x := by
        simp only [T, mem_prod, mem_Iic, mem_univ, and_true] at h
        unfold U
        linarith
      exact max_le le_rfl (sub_nonpos.mpr hx')
  calc
    _ ≤ ∫ x, T.indicator (fun _ => s) x ∂μ := integral_mono_ae
      (memLp_R.integrable (by norm_num)) ((integrable_const _).indicator hT) hpoint
    _ = (μexp (Iic (3 * s))).toReal * s := integral_indicator_fst _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (exp_probability_le (by norm_num [s] : 0 ≤ 3 * s))
        (by norm_num [s] : 0 ≤ s)
      linarith [h]

private theorem second_R_lower : 3 * s ^ 3 / 16 ≤ ∫ x, R x ^ 2 ∂μ := by
  let T : Set (ℝ × ℝ) := Iic (3 * (s / 2)) ×ˢ (univ : Set ℝ)
  have hT : MeasurableSet T := measurableSet_Iic.prod MeasurableSet.univ
  have hpoint : T.indicator (fun _ => (s / 2) ^ 2) ≤ᵐ[μ] (fun x => R x ^ 2) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases h : x ∈ T
    · rw [indicator_of_mem h]
      have hx : s / 2 ≤ R x := by
        have hx' : x.1 ≤ 3 * (s / 2) := h.1
        apply le_trans _ (le_max_right 0 (s - U x))
        unfold U
        linarith
      exact pow_le_pow_left₀ (by norm_num [s]) hx 2
    · rw [indicator_of_notMem h]
      positivity
  calc
    _ ≤ (μexp (Iic (3 * (s / 2)))).toReal * (s / 2) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (exp_probability_ge (by norm_num [s] : 0 ≤ 3 * (s / 2)) (by norm_num [s]))
        (sq_nonneg (s / 2))
      linarith [h]
    _ = ∫ x, T.indicator (fun _ => (s / 2) ^ 2) x ∂μ := (integral_indicator_fst _ _).symm
    _ ≤ _ := integral_mono_ae ((integrable_const _).indicator hT)
      (integral_sq_of_memLp memLp_R) hpoint

private theorem variance_R_lower : s ^ 3 / 8 ≤ variance R μ := by
  rw [variance_eq_sub memLp_R]
  change s ^ 3 / 8 ≤ (∫ x, R x ^ 2 ∂μ) - (∫ x, R x ∂μ) ^ 2
  have h := pow_le_pow_left₀ mean_R_bounds.1 mean_R_bounds.2 2
  have he := second_R_lower
  norm_num [s] at h he ⊢
  linarith

private theorem second_C_upper : (∫ x, C x ^ 2 ∂μ) ≤ 3 * s ^ 4 := by
  let T : Set (ℝ × ℝ) := Iic (3 * s) ×ˢ Iic s
  have hT : MeasurableSet T := measurableSet_Iic.prod measurableSet_Iic
  have hpoint : (fun x => C x ^ 2) ≤ᵐ[μ] T.indicator (fun _ => s ^ 2) := by
    filter_upwards [ae_UV_nonneg] with x hx
    by_cases h : x ∈ T
    · rw [indicator_of_mem h]
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le (by norm_num [s]) (le_trans (sub_le_self _ hx.2) (R_le x hx.1).2)
    · rw [indicator_of_notMem h]
      have hC : C x = 0 := by
        apply max_eq_left
        apply sub_nonpos.mpr
        by_contra! hbad
        apply h
        constructor
        · change x.1 ≤ 3 * s
          by_contra! hlate
          have he : R x = 0 := max_eq_left (by unfold U; linarith)
          linarith
        · exact hbad.le.trans (R_le x hx.1).2
      rw [hC]
      norm_num
  have h1 := exp_probability_le (by norm_num [s] : 0 ≤ 3 * s)
  have h2 := exp_probability_le (by norm_num [s] : 0 ≤ s)
  have h12 := mul_le_mul h1 h2 (by positivity : 0 ≤ (μexp (Iic s)).toReal)
    (by norm_num [s] : 0 ≤ 3 * s)
  calc
    _ ≤ ∫ x, T.indicator (fun _ => s ^ 2) x ∂μ := integral_mono_ae
      (integral_sq_of_memLp memLp_C) ((integrable_const _).indicator hT) hpoint
    _ = (μexp (Iic (3 * s))).toReal * (μexp (Iic s)).toReal * s ^ 2 :=
      integral_indicator_rect _ _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg s)]

private theorem second_E_upper : (∫ x, E x ^ 2 ∂μ) ≤ 3 * s ^ 4 + 2 * δ ^ 2 := by
  have h₁ := integral_sq_of_memLp memLp_C
  have h₂ := (integral_sq_of_memLp memLp_V).const_mul (δ ^ 2)
  have hpoint : (fun x => E x ^ 2) ≤ᵐ[μ] fun x => C x ^ 2 + δ ^ 2 * V x ^ 2 := by
    filter_upwards [ae_UV_nonneg] with x hx
    have hr : 0 ≤ R x := le_max_left _ _
    unfold E C W
    rcases le_total (R x) (V x) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), neg_zero, zero_add,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hr) 2) (sq_nonneg _)
    · rw [max_eq_left (sub_nonpos.mpr h), mul_zero, add_zero, neg_sq]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∫ x, C x ^ 2 + δ ^ 2 * V x ^ 2 ∂μ := integral_mono_ae
      (integral_sq_of_memLp memLp_E) (h₁.add h₂) hpoint
    _ ≤ _ := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_V_sq]
      linarith [second_C_upper]

private theorem second_B_upper : (∫ x, B x ^ 2 ∂μ) ≤ 6 * s ^ 4 + 8 * δ ^ 2 := by
  have h₁ := (integral_sq_of_memLp memLp_E).const_mul 2
  have h₂ := (integral_sq_of_memLp memLp_U).const_mul (18 * δ ^ 2)
  have hpoint : (fun x => B x ^ 2) ≤ᵐ[μ] fun x => 2 * E x ^ 2 + (18 * δ ^ 2) * U x ^ 2 := by
    filter_upwards [ae_UV_nonneg] with x hx
    have hbound : max 0 (U x - s) ≤ U x :=
      max_le hx.1 (sub_le_self _ (by norm_num [s]))
    have hsquare := pow_le_pow_left₀ (le_max_left 0 (U x - s)) hbound 2
    have hscale := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 18 * δ ^ 2 by positivity)
    unfold B
    nlinarith [sq_nonneg (E x - 3 * δ * max 0 (U x - s))]
  calc
    _ ≤ ∫ x, 2 * E x ^ 2 + (18 * δ ^ 2) * U x ^ 2 ∂μ := integral_mono_ae
      (integral_sq_of_memLp memLp_B) (h₁.add h₂) hpoint
    _ ≤ _ := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_U_sq]
      nlinarith [second_E_upper]

private theorem variance_le_second {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 μ) :
    variance f μ ≤ ∫ x, f x ^ 2 ∂μ := by
  rw [variance_eq_sub hf]
  exact sub_le_self _ (sq_nonneg _)

/-- Source: griffiths_tavare1994, sec. 2. -/
noncomputable def threeCovarianceSignInverseClock (t : ℝ) : ℝ :=
  min t (1 / 10000) + (1 / 10000000000) * max 0 (t - 1 / 10000)

private theorem inverseClock_pair (x : ℝ × ℝ) (hv : 0 ≤ V x) :
    let A := threeCovarianceSignInverseClock (U x)
    let D := threeCovarianceSignInverseClock (U x + V x) - A
    D = R x + E x ∧ 3 * A + D = 3 * s + (-2 * R x + B x) := by
  dsimp only
  simp only [show ∀ t, threeCovarianceSignInverseClock t = min t s + δ * max 0 (t - s)
    from fun _ => rfl]
  unfold B E C W R
  rcases le_total (U x) s with hU | hU
  · rcases le_total (U x + V x) s with hUV | hUV
    · have hR : 0 ≤ s - U x := sub_nonneg.mpr hU
      have hUV' : U x + V x - s ≤ 0 := sub_nonpos.mpr hUV
      have hUC : 0 ≤ s - U x - V x := by linarith
      have hUW : V x - (s - U x) ≤ 0 := by linarith
      simp only [min_eq_left hU, min_eq_left hUV, max_eq_right hR,
        max_eq_left (sub_nonpos.mpr hU), max_eq_left hUV', max_eq_right hUC, max_eq_left hUW]
      constructor <;> ring
    · have hUW : 0 ≤ V x - (s - U x) := by linarith
      have hUC : s - U x - V x ≤ 0 := by linarith
      simp only [min_eq_left hU, min_eq_right hUV, max_eq_right (sub_nonneg.mpr hU),
        max_eq_left (sub_nonpos.mpr hU), max_eq_right (sub_nonneg.mpr hUV),
        max_eq_left hUC, max_eq_right hUW]
      constructor <;> ring
  · have hUV : s ≤ U x + V x := by linarith
    simp only [min_eq_right hU, min_eq_right hUV, max_eq_left (sub_nonpos.mpr hU),
      max_eq_right (sub_nonneg.mpr hU), max_eq_right (sub_nonneg.mpr hUV), zero_sub,
      max_eq_left (neg_nonpos.mpr hv), sub_zero, max_eq_right hv]
    constructor <;> ring

/-- Source: kingman1982, sec. 1; griffiths_tavare1994, sec. 2. -/
theorem threeCovarianceSign_clockPair_negative :
    let A (x : ℝ × ℝ) := threeCovarianceSignInverseClock (x.1 / 3)
    let D (x : ℝ × ℝ) := threeCovarianceSignInverseClock (x.1 / 3 + x.2) - A x
    cov[fun x => 3 * A x + D x, D; (expMeasure 1).prod (expMeasure 1)] < 0 := by
  let A (x : ℝ × ℝ) := threeCovarianceSignInverseClock (U x)
  let D (x : ℝ × ℝ) := threeCovarianceSignInverseClock (U x + V x) - A x
  change cov[fun x => 3 * A x + D x, D; μ] < 0
  have hpos := variance_R_lower
  have hl : 0 < variance R μ := (by norm_num [s] : 0 < s ^ 3 / 8).trans_le hpos
  have hEv : variance E μ ≤ variance R μ / 100 := by
    have h := (variance_le_second memLp_E).trans second_E_upper
    norm_num [s, δ] at h hpos
    linarith
  have hBv : variance B μ ≤ variance R μ / 100 := by
    have h := (variance_le_second memLp_B).trans second_B_upper
    norm_num [s, δ] at h hpos
    linarith
  have h := covariance_perturbed_neg memLp_R memLp_E memLp_B hl hEv hBv (3 * s)
  have he : D =ᵐ[μ] fun x => R x + E x := by
    filter_upwards [ae_UV_nonneg] with x hx
    exact (inverseClock_pair x hx.2).1
  have hb : (fun x => 3 * A x + D x) =ᵐ[μ] fun x => 3 * s + (-2 * R x + B x) := by
    filter_upwards [ae_UV_nonneg] with x hx
    exact (inverseClock_pair x hx.2).2
  unfold covariance at h ⊢
  rw [integral_congr_ae hb, integral_congr_ae he]
  refine lt_of_eq_of_lt ?_ h
  apply integral_congr_ae
  filter_upwards [hb, he] with x hbx hex
  rw [hbx, hex]

end Rhone.Statistics

namespace Rhone.Statistics

open Coalescent MeasureTheory MarkovChain ProbabilityTheory Set
open Identifiability
open scoped NNReal

/-- Source: griffiths_tavare1994, sec. 2. -/
noncomputable def threeCovarianceSignChanges (i : ℕ) : ℝ :=
  if i = 0 then 0 else 1 / 10000

/-- Source: griffiths_tavare1994, sec. 2. -/
noncomputable def threeCovarianceSignSizes (i : ℕ) : ℝ :=
  if i = 0 then 1 else 1 / 10000000000

/-- Source: griffiths_tavare1994, sec. 2. -/
theorem threeCovarianceSign_schedule :
    IsEpochSchedule 1 threeCovarianceSignChanges threeCovarianceSignSizes := by
  constructor
  · simp [threeCovarianceSignChanges]
  · intro e he
    obtain rfl : e = 0 := by omega
    norm_num [threeCovarianceSignChanges]
  · intro e he
    unfold threeCovarianceSignSizes
    split_ifs <;> norm_num

private theorem threeCovarianceSign_inverse (t : ℝ) (ht : 0 ≤ t) :
    cumIntensityInv (piecewiseSize 1 threeCovarianceSignChanges threeCovarianceSignSizes) t =
      threeCovarianceSignInverseClock t := by
  let c := threeCovarianceSignChanges
  let a := threeCovarianceSignSizes
  let ν := piecewiseSize 1 c a
  let x := threeCovarianceSignInverseClock t
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize threeCovarianceSign_schedule
  have hx : 0 ≤ x := by
    unfold x threeCovarianceSignInverseClock
    positivity
  have hc0 : c 0 = 0 := rfl
  have ha0 : a 0 = 1 := rfl
  have hc1 : c 1 = 1 / 10000 := rfl
  have ha1 : a 1 = 1 / 10000000000 := rfl
  have hE0 : epochIntensity c a 0 = 0 := by simp [epochIntensity]
  have hE1 : epochIntensity c a 1 = 1 / 10000 := by
    simp [epochIntensity, hc0, hc1, ha0]
  have hI : cumIntensity ν x = t := by
    rcases le_total t (1 / 10000) with h | h
    · have hxt : x = t := by
        unfold x threeCovarianceSignInverseClock
        rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), mul_zero, add_zero]
      have hxmem : x ∈ Icc (c 0) (c 1) := ⟨by simpa [hc0] using hx, by rw [hxt, hc1]; exact h⟩
      rw [show ν = piecewiseSize 1 c a from rfl,
        cumIntensity_piecewiseSize_of_mem_Icc threeCovarianceSign_schedule (by decide) hxmem,
        hE0]
      change 0 + (x - c 0) / a 0 = t
      rw [hc0, ha0, hxt]
      ring
    · have hxt : x = 1 / 10000 + (1 / 10000000000) * (t - 1 / 10000) := by
        unfold x threeCovarianceSignInverseClock
        rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      have htx : c 1 ≤ x := by rw [hc1, hxt]; linarith [sub_nonneg.mpr h]
      rw [show ν = piecewiseSize 1 c a from rfl,
        cumIntensity_piecewiseSize_of_le threeCovarianceSign_schedule htx,
        hE1]
      change 1 / 10000 + (x - c 1) / a 1 = t
      rw [hc1, ha1, hxt]
      ring
  calc
    cumIntensityInv ν t = cumIntensityInv ν (cumIntensity ν x) := congrArg _ hI.symm
    _ = x := hν.cumIntensityInv_cumIntensity hx

private theorem clockLaw_first_two :
    clockLaw.map (fun e : ℕ → ℝ => (e 0, e 1)) = (expMeasure 1).prod (expMeasure 1) := by
  have hind : iIndepFun (fun k (e : ℕ → ℝ) => e k) clockLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id)
      (fun _ => measurable_id)
  rw [(indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable).mp
    (hind.indepFun (by decide : (0 : ℕ) ≠ 1))]
  unfold clockLaw
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private theorem covariance_eq_of_ae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g f' g' : Ω → ℝ} (hf : f =ᵐ[ν] f') (hg : g =ᵐ[ν] g') :
    cov[f, g; ν] = cov[f', g'; ν] := by
  unfold covariance
  rw [integral_congr_ae hf, integral_congr_ae hg]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]

private theorem binExposure_eq_weighted (i : ℕ) (θ : ℝ≥0) (q : VariableSizePath 3) :
    variableSizeBinExposure 3 i θ q =
      ∑ b : KingmanMutationBranch 3,
        (if b.2.card = i then (1 : ℝ) else 0) * variableSizeBranchMutationRate 3 θ q b := by
  rw [variableSizeBinExposure, kingmanMutationBranchesInBin, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

/-- Source: kingman1982, sec. 1; griffiths_tavare1994, sec. 2. -/
theorem variableSizeMarkedThreeSfs_negative_covariance (θ : ℝ≥0) (hθ : 0 < θ) :
    cov[markedKingmanSfs 3 1, markedKingmanSfs 3 2;
      variableSizeMarkedLaw 3 (piecewiseSize 1 threeCovarianceSignChanges threeCovarianceSignSizes)
        θ] < 0 := by
  let h := threeCovarianceSign_schedule
  let ν := piecewiseSize 1 threeCovarianceSignChanges threeCovarianceSignSizes
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  rw [variableSizeMarkedSfs_covariance_offDiagonal hν 3 (by decide) θ
    (integrable_variableSizeMutationExposure_sq_piecewise (by decide) h θ)]
  let F (p : ℝ × ℝ) := 3 * p.1 + (p.2 - p.1)
  let G (p : ℝ × ℝ) := p.2 - p.1
  let T (q : VariableSizePath 3) := (q.2 1, q.2 2)
  let J (p : ℝ × ℝ) :=
    (threeCovarianceSignInverseClock (p.1 / 3), threeCovarianceSignInverseClock (p.1 / 3 + p.2))
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  have hJ : Measurable J := by unfold J threeCovarianceSignInverseClock; fun_prop
  have hpos : 0 < (θ : ℝ) / 2 := by
    have hθ' : 0 < (θ : ℝ) := by exact_mod_cast hθ
    positivity
  have he₁ : variableSizeBinExposure 3 1 θ =ᵐ[variableSizeLaw 3 ν]
      fun q => (θ : ℝ) / 2 * F (T q) := by
    filter_upwards [ae_variableSizeThreeSfs_exposures hν θ] with q hq
    rw [binExposure_eq_weighted]
    exact hq.1
  have he₂ : variableSizeBinExposure 3 2 θ =ᵐ[variableSizeLaw 3 ν]
      fun q => (θ : ℝ) / 2 * G (T q) := by
    filter_upwards [ae_variableSizeThreeSfs_exposures hν θ] with q hq
    rw [binExposure_eq_weighted]
    exact hq.2
  rw [covariance_eq_of_ae he₁ he₂, covariance_const_mul_left, covariance_const_mul_right]
  apply mul_neg_of_pos_of_neg hpos
  apply mul_neg_of_pos_of_neg hpos
  rw [← covariance_map_fun hF.aestronglyMeasurable hG.aestronglyMeasurable
    hT.aemeasurable, variableSizeLaw_three_clock_pair hν]
  have hclock : clockLaw.map (fun e : ℕ → ℝ =>
      (cumIntensityInv ν (e 0 / 3), cumIntensityInv ν (e 0 / 3 + e 1))) =
      ((expMeasure 1).prod (expMeasure 1)).map J := by
    rw [← clockLaw_first_two, Measure.map_map hJ (by fun_prop)]
    apply Measure.map_congr
    filter_upwards [ae_clockLaw_nonneg] with e he
    have he₀ : 0 ≤ e 0 / 3 := div_nonneg (he 0) (by norm_num)
    rw [threeCovarianceSign_inverse _ he₀, threeCovarianceSign_inverse _ (add_nonneg he₀ (he 1))]
    rfl
  rw [hclock, covariance_map_fun hF.aestronglyMeasurable hG.aestronglyMeasurable hJ.aemeasurable]
  exact threeCovarianceSign_clockPair_negative

end Rhone.Statistics
