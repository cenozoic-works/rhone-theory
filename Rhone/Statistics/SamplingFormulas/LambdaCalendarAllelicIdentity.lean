/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.MultipleMergerCalendarPairwise
public import Rhone.Statistics.SamplingFormulas.IslandPairAllelicIdentity
public import Rhone.Analysis.ExpLaplace
public import Rhone.Coalescent.Cannings.FiniteNotEwens

/-! # Infinite-alleles pair agreement under a changing multiple-merger clock -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.LambdaCalendarAllelicIdentity

open MeasureTheory ProbabilityTheory Coalescent Set Filter
open Rhone.MarkovChain MultipleMergerCalendarPairwise IslandPairAllelicIdentity
open IslandPairCalendarMarks PartitionPairExposure Coalescent.ExchangeablePartition
open scoped NNReal ENNReal
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

/-- Independently mark each labelled branch until the actual calendar merger. -/
def agreement (R : RateChain (Parts 2)) (θ : ℝ≥0) : ℝ≥0∞ :=
  ((calendarMRCA R) ⊗ₘ terminalMarks θ)
    {z : ℝ × ℕ × ℕ | sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2}

def discount (θ : ℝ≥0) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(max 0 ((θ:ℝ)*s))))

theorem measurable_discount (θ : ℝ≥0) : Measurable (discount θ) := by
  unfold discount
  fun_prop

theorem agreement_eq_integral (R : RateChain (Parts 2)) (hr : R.rate ⊥ = 1) (θ : ℝ≥0) :
    agreement R θ = ∫⁻ s, discount θ (cumIntensityInv size s) ∂expMeasure 1 := by
  let _ : IsProbabilityMeasure (calendarMRCA R) := by
    rw [calendarMRCA_eq R hr]
    exact (Measure.isProbabilityMeasure_map_iff
      isSizeFunction_size.measurable_cumIntensityInv.aemeasurable).2 inferInstance
  have hset : {z : ℝ × ℕ × ℕ | sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2} =
      univ ×ˢ ({0} ×ˢ {0}) := by
    ext ⟨s,a,b⟩
    simp [sampleLabel_identity_iff]
  have mark (s : ℝ) : terminalMarks θ s ({0} ×ˢ {0}) = discount θ s := by
    rw [terminalMarks, Kernel.prod_apply_prod]
    change poissonMeasure ((θ/2) * Real.toNNReal s) {0} *
      poissonMeasure ((θ/2) * Real.toNNReal s) {0} = _
    rw [poissonMeasure_singleton]
    norm_num [discount]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    change -((θ:ℝ) / 2 * max s 0) + -((θ:ℝ) / 2 * max s 0) = -(max 0 ((θ:ℝ) * s))
    by_cases hs : 0 ≤ s
    · have hz : max 0 ((θ:ℝ)*s) = (θ:ℝ)*s := max_eq_right (mul_nonneg θ.property hs)
      rw [max_eq_left hs, hz]
      ring
    · have hz : max 0 ((θ:ℝ)*s) = 0 :=
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos θ.property (le_of_not_ge hs))
      rw [max_eq_right (le_of_not_ge hs), hz]
      ring
  rw [agreement, hset, Measure.compProd_apply_prod MeasurableSet.univ
    ((measurableSet_singleton _).prod (measurableSet_singleton _)), Measure.restrict_univ]
  simp_rw [mark]
  rw [calendarMRCA_eq R hr, lintegral_map (measurable_discount θ)
    isSizeFunction_size.measurable_cumIntensityInv]

private theorem younger {s : ℝ} (hs : 0 < s) : cumIntensityInv size s < s := by
  have he := isSizeFunction_size.cumIntensity_cumIntensityInv hs.le
  rw [cumIntensity_size] at he
  by_contra! h
  nlinarith [sq_pos_of_pos (hs.trans_le h)]

/-- With merger rate 1+t the transformed positive exponential waiting time is
strictly smaller on every realization, while calendar-time mutation stays fixed. -/
theorem agreement_gt_ewens (R : RateChain (Parts 2)) (hr : R.rate ⊥ = 1)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    ENNReal.ofReal (1+(θ:ℝ))⁻¹ < agreement R θ := by
  have hp : (0:ℝ) < θ := by exact_mod_cast hθ
  have hf : (∫⁻ t, discount θ t ∂expMeasure 1) = ENNReal.ofReal (1+(θ:ℝ))⁻¹ :=
    Rhone.Analysis.ExpLaplace.lintegral_exp_neg_expMeasure_one θ.property
  rw [agreement_eq_integral R hr, ← hf]
  apply lintegral_strict_mono (IsProbabilityMeasure.ne_zero _)
    ((measurable_discount θ).comp isSizeFunction_size.measurable_cumIntensityInv).aemeasurable
    (by rw [hf]; exact ENNReal.ofReal_ne_top)
  have hpos : ∀ᵐ s ∂expMeasure 1, 0 < s := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_Ioi (a := (0:ℝ)))).mpr
    simp [Rhone.Probability.expMeasure_Ioi one_pos]
  filter_upwards [hpos] with s hs
  change ENNReal.ofReal (Real.exp (-(max 0 ((θ:ℝ)*s)))) <
    ENNReal.ofReal (Real.exp (-(max 0 ((θ:ℝ)*cumIntensityInv size s))))
  have h1 : max 0 ((θ:ℝ)*s) = (θ:ℝ)*s := max_eq_right (mul_nonneg θ.property hs.le)
  have h2 : max 0 ((θ:ℝ)*cumIntensityInv size s) = (θ:ℝ)*cumIntensityInv size s :=
    max_eq_right (mul_nonneg θ.property (cumIntensityInv_nonneg size s))
  rw [h1,h2]
  apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left (younger hs) hp))

theorem normalized_lambda_counterexample (Λ : Measure ℝ) (hΛ : Λ (Icc 0 1) = 1)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    let hf : Λ (Icc 0 1) ≠ ⊤ := by rw [hΛ]; exact ENNReal.one_ne_top
    let R := (PartitionRateFamily.ofLambda Λ hf).chains 2
    (∀ᵐ p ∂R.jumpHoldLaw ⊥, p.1 1 = ⊤) ∧
      ENNReal.ofReal (CanningsFiniteEwens.ewensOneBlockMass (θ:ℝ) 2) < agreement R θ := by
  dsimp only
  have hf : Λ (Icc 0 1) ≠ ⊤ := by rw [hΛ]; exact ENNReal.one_ne_top
  let _ := isFiniteMeasure_lambdaRankedMeasure Λ hf
  rw [← xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda Λ hf]
  let Ξ := lambdaRankedMeasure Λ
  have hΞ : Ξ univ = 1 := by
    rw [show Ξ = lambdaRankedMeasure Λ by rfl, lambdaRankedMeasure_univ, hΛ]
  have hr : (xiPartitionChain (α := Fin 2) Ξ).rate ⊥ = 1 := by
    rw [← xiBlockChain_rate_eq, xiBlockChain_pair_rate]
    · simp [measureReal_def, hΞ]
    · simp [coe_xiBlockCount]
  refine ⟨ae_firstJump_merger _ hr ?_, ?_⟩
  · change (xiPartitionChain (α := Fin 2) Ξ).Q ⊥ ⊤ = 1
    simp [xiPartitionChain_two_pair_eq_mass, measureReal_def, hΞ]
  · rw [CanningsFiniteEwens.ewensOneBlockMass_pair _ (by exact_mod_cast hθ), one_div]
    exact agreement_gt_ewens _ hr θ hθ

end Rhone.Statistics.LambdaCalendarAllelicIdentity
