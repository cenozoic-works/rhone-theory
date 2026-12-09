/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.IslandPairAllelicIdentity
public import Rhone.Statistics.SiteFrequencySpectrum.VariableSizeWatterson
public import Rhone.Coalescent.ContinuousTimeGenealogy.Marks

/-! # Two-tip infinite-alleles identity under a two-epoch size history -/

@[expose] public section
namespace Rhone.Statistics.VariableSizePairAllelicIdentity

open MeasureTheory ProbabilityTheory Coalescent Set
open VariableSizeWatterson IslandPairAllelicIdentity Coalescent.ContinuousTimeGenealogy
open scoped ENNReal NNReal

noncomputable def branchKernel (θ : ℝ≥0) : Kernel (VariableSizePath 2) ℕ where
  toFun p := poissonMeasure ((θ / 2) * Real.toNNReal (p.2 1))
  measurable' := Rhone.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul ((measurable_pi_apply 1).comp measurable_snd).real_toNNReal)

instance (θ : ℝ≥0) : IsMarkovKernel (branchKernel θ) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

noncomputable def markedPairLaw (ν : ℝ → ℝ) (θ : ℝ≥0) :
    Measure (VariableSizePath 2 × (ℕ × ℕ)) :=
  variableSizeLaw 2 ν ⊗ₘ (branchKernel θ).prod (branchKernel θ)

noncomputable def identityMass (ν : ℝ → ℝ) (θ : ℝ≥0) : ℝ≥0∞ :=
  markedPairLaw ν θ {z | sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2}

private theorem ae_pairTime_nonneg {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    ∀ᵐ p ∂variableSizeLaw 2 ν, 0 ≤ p.2 1 := by
  have hm : MeasurableSet {p : VariableSizePath 2 | 0 ≤ p.2 1} :=
    measurableSet_le measurable_const ((measurable_pi_apply 1).comp measurable_snd)
  rw [variableSizeLaw, ae_map_iff (measurable_variableSizePath 2 hν).aemeasurable hm]
  exact Filter.Eventually.of_forall fun p => cumIntensityInv_nonneg ν _

theorem identityMass_eq_laplace {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    identityMass ν θ =
      ∫⁻ p, ENNReal.ofReal (Real.exp (-(θ : ℝ) * p.2 1)) ∂variableSizeLaw 2 ν := by
  let _ := isProbabilityMeasure_variableSizeLaw 2 hν
  have he : {z : VariableSizePath 2 × (ℕ × ℕ) |
      sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2} = univ ×ˢ ({0} ×ˢ {0}) := by
    ext z
    rcases z with ⟨p,u,v⟩
    simp [sampleLabel_identity_iff]
  unfold identityMass markedPairLaw
  rw [he, Measure.compProd_apply_prod MeasurableSet.univ
    ((measurableSet_singleton _).prod (measurableSet_singleton _)), Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [ae_pairTime_nonneg hν] with p hp
  rw [Kernel.prod_apply_prod]
  change poissonMeasure ((θ / 2) * Real.toNNReal (p.2 1)) {0} *
    poissonMeasure ((θ / 2) * Real.toNNReal (p.2 1)) {0} = _
  rw [poissonMeasure_singleton]
  norm_num [Real.coe_toNNReal _ hp]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem identityMass_add_survival {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    identityMass ν θ +
      (∫⁻ t, ENNReal.ofReal (Real.exp (-(cumIntensity ν (max 0 t)))) ∂expMeasure (θ : ℝ)) = 1 := by
  let ρ := variableSizeLaw 2 ν
  let η := expMeasure (θ : ℝ)
  have hθr : (0 : ℝ) < θ := by exact_mod_cast hθ
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_variableSizeLaw 2 hν
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_expMeasure hθr
  let _ : NullSingletonClass η := by
    dsimp [η]
    rw [expMeasure_eq_withDensity]
    infer_instance
  let A : Set (VariableSizePath 2 × ℝ) := {z | z.1.2 1 ≤ z.2}
  have hA : MeasurableSet A :=
    measurableSet_le (((measurable_pi_apply 1).comp measurable_snd).comp measurable_fst)
      measurable_snd
  have hAprob : ρ.prod η A = identityMass ν θ := by
    rw [Measure.prod_apply hA, identityMass_eq_laplace hν θ]
    apply lintegral_congr_ae
    filter_upwards [ae_pairTime_nonneg hν] with p hp
    change η (Ici (p.2 1)) = _
    rw [measure_congr (Ioi_ae_eq_Ici (μ := η)).symm, expMeasure_Ioi hθr hp]
    ring_nf
  have hAcompl : ρ.prod η Aᶜ =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(cumIntensity ν (max 0 t)))) ∂η := by
    rw [Measure.prod_apply_symm hA.compl]
    have hη' : ∀ᵐ t ∂η, t ∈ Ioi (0 : ℝ) := by
      apply (ae_mem_iff_measure_eq measurableSet_Ioi.nullMeasurableSet).mpr
      rw [measure_univ]
      change expMeasure (θ : ℝ) (Ioi 0) = 1
      rw [expMeasure_Ioi hθr le_rfl]
      simp
    have hη : ∀ᵐ t ∂η, 0 ≤ t := hη'.mono fun t ht => (mem_Ioi.mp ht).le
    apply lintegral_congr_ae
    filter_upwards [hη] with t ht
    have he : (fun p : VariableSizePath 2 => (p,t)) ⁻¹' Aᶜ = {p | t < p.2 1} := by
      ext p
      change ¬ p.2 1 ≤ t ↔ t < p.2 1
      exact not_le
    rw [he]
    change variableSizeLaw 2 ν {p | t < p.2 1} = _
    rw [variableSizeLaw_first_coalescence 2 hν (by omega) ht, max_eq_right ht]
    norm_num [coalRate]
  rw [← hAprob, ← hAcompl, measure_add_measure_compl hA, measure_univ]

noncomputable def twoEpochSize (τ u v : ℝ) : ℝ → ℝ :=
  piecewiseSize 1 (changeTimes τ) (epochSizes u v)

private theorem twoEpoch_intensity_recent {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : cumIntensity (twoEpochSize τ u v) t = t / u := by
  have hmem : t ∈ Icc (changeTimes τ 0) (changeTimes τ (0 + 1)) := by
    simpa [changeTimes] using ht
  rw [twoEpochSize, cumIntensity_piecewiseSize_of_mem_Icc (two_epoch_schedule hτ hu hv)
    (by decide : 0 < 1) hmem]
  simp [epochIntensity, changeTimes, epochSizes]

private theorem twoEpoch_intensity_ancestral {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u)
    (hv : 0 < v) {t : ℝ} (ht : τ ≤ t) :
    cumIntensity (twoEpochSize τ u v) t = τ / u + (t - τ) / v := by
  have ht' : changeTimes τ 1 ≤ t := by simpa [changeTimes] using ht
  rw [twoEpochSize, cumIntensity_piecewiseSize_of_le (two_epoch_schedule hτ hu hv) ht']
  simp [epochIntensity, changeTimes, epochSizes]

private theorem twoEpoch_tilt {τ u v θ : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    cumIntensity (twoEpochSize τ (θ + 1 / u)⁻¹ (θ + 1 / v)⁻¹) t =
      θ * t + cumIntensity (twoEpochSize τ u v) t := by
  have hu' : 0 < (θ + 1 / u)⁻¹ := by positivity
  have hv' : 0 < (θ + 1 / v)⁻¹ := by positivity
  by_cases h : t ≤ τ
  · rw [twoEpoch_intensity_recent hτ hu hv ⟨ht,h⟩,
      twoEpoch_intensity_recent hτ hu' hv' ⟨ht,h⟩]
    rw [div_inv_eq_mul]
    ring
  · rw [twoEpoch_intensity_ancestral hτ hu hv (le_of_not_ge h),
      twoEpoch_intensity_ancestral hτ hu' hv' (le_of_not_ge h)]
    simp only [div_inv_eq_mul]
    ring

theorem twoEpoch_identity {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    (identityMass (twoEpochSize τ u v) θ).toReal =
      1 - (θ : ℝ) * ((1 - Real.exp (-(τ * ((θ : ℝ) + 1 / u)))) / ((θ : ℝ) + 1 / u) +
        Real.exp (-(τ * ((θ : ℝ) + 1 / u))) / ((θ : ℝ) + 1 / v)) := by
  let ν := twoEpochSize τ u v
  let u' : ℝ := ((θ : ℝ) + 1 / u)⁻¹
  let v' : ℝ := ((θ : ℝ) + 1 / v)⁻¹
  let ν' := twoEpochSize τ u' v'
  let f : ℝ → ℝ := fun t => Real.exp (-(cumIntensity ν' t))
  have hθr : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hu' : 0 < u' := by dsimp [u']; positivity
  have hv' : 0 < v' := by dsimp [v']; positivity
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize (two_epoch_schedule hτ hu hv)
  obtain ⟨hi,hint⟩ := integral_exp_neg_cumIntensity_piecewiseSize (two_epoch_schedule hτ hu' hv')
    (r := 1) one_pos
  have hi' : IntegrableOn f (Ioi 0) := by simpa [f, ν', twoEpochSize] using hi
  have hint' : (∫ t in Ioi 0, f t) =
      u' * (1 - Real.exp (-(τ / u'))) + v' * Real.exp (-(τ / u')) := by
    simpa [f, ν', twoEpochSize, epochIntensity, changeTimes, epochSizes] using hint
  have hmiss : (∫⁻ t, ENNReal.ofReal (Real.exp (-(cumIntensity ν (max 0 t))))
      ∂expMeasure (θ : ℝ)) = ENNReal.ofReal ((θ : ℝ) * ∫ t in Ioi 0, f t) := by
    have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp
        (-(cumIntensity ν (max 0 t))))) :=
      (Real.continuous_exp.measurable.comp hν.measurable_cumIntensity_max.neg).ennreal_ofReal
    rw [lintegral_expMeasure _ hmeas]
    have he (t : ℝ) : exponentialPDF (θ : ℝ) t *
        ENNReal.ofReal (Real.exp (-(cumIntensity ν (max 0 t)))) =
      (Ici 0).indicator (fun t => ENNReal.ofReal ((θ : ℝ) * f t)) t := by
      by_cases ht : 0 ≤ t
      · rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), max_eq_right ht,
          exponentialPDF_of_nonneg ht, ← ENNReal.ofReal_mul (mul_nonneg hθr.le (Real.exp_nonneg _))]
        congr 1
        rw [mul_assoc, ← Real.exp_add]
        dsimp [f, ν']
        rw [twoEpoch_tilt hτ hu hv hθr ht]
        dsimp [ν]
        congr 1
        ring_nf
      · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht),
          exponentialPDF_of_neg (lt_of_not_ge ht), zero_mul]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal (hi'.const_mul _)
        (Filter.Eventually.of_forall fun t => mul_nonneg hθr.le (Real.exp_nonneg _)),
      integral_const_mul]
  have hs := identityMass_add_survival hν θ hθ
  rw [hmiss] at hs
  have hmass : identityMass ν θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (hs ▸ le_self_add)
  have hreal := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add hmass ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (mul_nonneg hθr.le (integral_nonneg fun t => Real.exp_nonneg _)),
    hint'] at hreal
  change (identityMass ν θ).toReal = _
  dsimp [u',v'] at hreal
  rw [div_inv_eq_mul] at hreal
  rw [eq_sub_of_add_eq hreal]
  simp only [div_eq_mul_inv]
  ring

theorem recent_rate_two :
    (identityMass (twoEpochSize (2 * Real.log 2) (1 / 2) 1) 1).toReal = 85 / 128 := by
  rw [twoEpoch_identity (by positivity) (by norm_num) (by norm_num) _ (by norm_num)]
  norm_num
  have h : Real.exp (-(2 * Real.log 2 * 3)) = 1 / 64 := by
    rw [show -(2 * Real.log 2 * 3) = -(6 : ℕ) * Real.log 2 by ring, neg_mul, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h]
  norm_num

theorem recent_rate_half :
    (identityMass (twoEpochSize (2 * Real.log 2) 2 1) 2).toReal = 49 / 240 := by
  rw [twoEpoch_identity (by positivity) (by norm_num) (by norm_num) _ (by norm_num)]
  norm_num
  have h : Real.exp (-(2 * Real.log 2 * (5 / 2))) = 1 / 32 := by
    rw [show -(2 * Real.log 2 * (5 / 2)) = -(5 : ℕ) * Real.log 2 by ring, neg_mul, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h]
  norm_num

theorem fixed_ancestral_theta_counterexample :
    (identityMass (twoEpochSize (2 * Real.log 2) (1 / 2) 1) 1).toReal ≠ 1 / (1 + 1) := by
  rw [recent_rate_two]
  norm_num

theorem fit_ewens_pair {p : ℝ} (hp : 0 < p) (h₁ : p ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ p = 1 / (1 + θ) := by
  refine ⟨1 / p - 1, sub_nonneg.mpr (by rw [le_div_iff₀ hp]; simpa), ?_⟩
  rw [show 1 + (1 / p - 1) = 1 / p by ring, div_div_eq_mul_div]
  simp

end Rhone.Statistics.VariableSizePairAllelicIdentity
