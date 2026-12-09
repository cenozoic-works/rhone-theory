/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.VariableSizeClock
public import Rhone.MarkovChain.JumpProcesses.QuietSetTrace
public import Rhone.Probability.ExponentialTails
public import Rhone.Statistics.SiteFrequencySpectrum.MultipleMergerPairwise
public import Rhone.Statistics.Structured.IslandPairCalendarMarks
public import Rhone.Coalescent.ContinuousTimeGenealogy.Exp

/-! # Pairwise differences in multiple-merger genealogies under a calendar clock -/

@[expose] public section
namespace Rhone.Statistics.MultipleMergerCalendarPairwise

open MeasureTheory ProbabilityTheory Coalescent Coalescent.ExchangeablePartition Set Filter
open Rhone.MarkovChain Rhone.Statistics.IslandPairCalendarMarks PartitionPairExposure
open scoped ENNReal NNReal Topology
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

noncomputable def size (t : ℝ) : ℝ := (1 + t)⁻¹

theorem cumIntensity_size (t : ℝ) : cumIntensity size t = t + t ^ 2 / 2 := by
  unfold cumIntensity size
  simp only [inv_inv]
  have hi : IntervalIntegrable (fun s : ℝ => s) volume 0 t :=
    continuous_id.intervalIntegrable 0 t
  rw [intervalIntegral.integral_add intervalIntegrable_const hi]
  simp [intervalIntegral.integral_const, integral_id]

theorem isSizeFunction_size : IsSizeFunction size := by
  refine ⟨fun t ht => inv_pos.mpr (by linarith), fun t _ => ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => 1 + s) := continuous_const.add continuous_id
    simpa [size] using hc.intervalIntegrable 0 t
  · apply tendsto_atTop_mono _ tendsto_id
    intro t
    change t ≤ cumIntensity size t
    rw [cumIntensity_size]
    linarith [sq_nonneg t]

private theorem inverse_lt {s : ℝ} (hs : 0 < s) : cumIntensityInv size s < s := by
  by_contra! h
  have hmono := isSizeFunction_size.strictMonoOn.monotoneOn
    (mem_Ici.mpr hs.le) (mem_Ici.mpr (cumIntensityInv_nonneg size s)) h
  rw [isSizeFunction_size.cumIntensity_cumIntensityInv hs.le, cumIntensity_size] at hmono
  nlinarith [sq_pos_of_pos hs]

noncomputable def calendarMRCA (R : RateChain (Parts 2)) : Measure ℝ :=
  (R.jumpHoldLaw ⊥).map (fun p => cumIntensityInv size (R.holdTime p 0))

noncomputable def markedPairLaw (R : RateChain (Parts 2)) (θ : ℝ≥0) : Measure (ℝ × ℕ) :=
  calendarMRCA R ⊗ₘ countKernel θ

private theorem ae_start (R : RateChain (Parts 2)) :
    ∀ᵐ p ∂R.jumpHoldLaw ⊥, p.1 0 = ⊥ := by
  suffices h : ∀ᵐ p ∂R.jumpChain.pathLaw ⊥, p 0 = ⊥ by
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hf : Measurable (fun p : ℕ → Parts 2 => p 0) := measurable_pi_apply 0
  apply (ae_map_iff hf.aemeasurable (measurableSet_singleton (⊥ : Parts 2))).1
  change ∀ᵐ z ∂(R.jumpChain.toProcess.pathLaw ⊥).map (fun p => p 0), z ∈ ({⊥} : Set (Parts 2))
  rw [R.jumpChain.toProcess.map_eval_zero]
  exact (ae_dirac_iff (measurableSet_singleton (⊥ : Parts 2))).2 rfl

theorem ae_firstJump_merger (R : RateChain (Parts 2))
    (hr : R.rate ⊥ = 1) (hQ : R.Q ⊥ ⊤ = 1) : ∀ᵐ p ∂R.jumpHoldLaw ⊥, p.1 1 = ⊤ := by
  have hne : (⊥ : Parts 2) ≠ ⊤ := by
    intro he
    have h := Finset.card_le_card (Finpartition.parts_top_subset (Finset.univ : Finset (Fin 2)))
    rw [← he, Finpartition.card_bot, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin] at h
    omega
  let E : Set (ℕ → Parts 2) := (fun p => p 1) ⁻¹' {⊤}
  have hE : MeasurableSet E := (measurable_pi_apply 1) (measurableSet_singleton _)
  have hRate : R.rate ⊥ ≠ 0 := by rw [hr]; exact one_ne_zero
  have hp : (R.jumpChain.pathLaw ⊥).real E = 1 := by
    change (R.jumpChain.toProcess.pathLaw ⊥).real
      ((fun p : ℕ → Parts 2 => p 1) ⁻¹' {⊤}) = _
    rw [R.jumpChain.toProcess.pathLaw_real_eval_one_preimage _ (measurableSet_singleton _)]
    change (R.jumpChain.kernel ⊥).real {⊤} = 1
    rw [R.jumpChain.kernel_real_singleton, R.jumpChain_P_of_ne hRate hne, hr, hQ]
    norm_num
  have hprob : (R.jumpChain.pathLaw ⊥) E = 1 := by
    rw [← ofReal_measureReal (measure_ne_top _ _), hp, ENNReal.ofReal_one]
  exact Measure.quasiMeasurePreserving_fst.ae ((mem_ae_iff_prob_eq_one hE).2 hprob)

theorem calendarMRCA_eq (R : RateChain (Parts 2)) (hr : R.rate ⊥ = 1) :
    calendarMRCA R = (expMeasure 1).map (cumIntensityInv size) := by
  unfold calendarMRCA
  calc
    _ = (R.jumpHoldLaw ⊥).map (fun p => cumIntensityInv size (p.2 0)) := by
      apply Measure.map_congr
      filter_upwards [ae_start R] with p hp
      simp [RateChain.holdTime, hp, hr]
    _ = _ := by
      change Measure.map ((cumIntensityInv size ∘ fun e : ℕ → ℝ => e 0) ∘ Prod.snd)
        ((R.jumpChain.pathLaw ⊥).prod clockLaw) = _
      rw [← Measure.map_map
          (isSizeFunction_size.measurable_cumIntensityInv.comp (measurable_pi_apply 0))
          measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_map isSizeFunction_size.measurable_cumIntensityInv (measurable_pi_apply 0),
        clockLaw, Measure.infinitePi_map_eval]

theorem markedPairLaw_eq_branch_sum (R : RateChain (Parts 2))
    (hr : R.rate ⊥ = 1) (θ : ℝ≥0) :
    ((calendarMRCA R) ⊗ₘ terminalMarks θ).map (Prod.map id fun p => p.1 + p.2) =
      markedPairLaw R θ := by
  have : IsProbabilityMeasure (calendarMRCA R) := by
    rw [calendarMRCA_eq R hr]
    exact (Measure.isProbabilityMeasure_map_iff
      isSizeFunction_size.measurable_cumIntensityInv.aemeasurable).2 inferInstance
  rw [markedPairLaw, ← Measure.compProd_map (by fun_prop), terminal_sum]

theorem calendarMRCA_survival (R : RateChain (Parts 2)) (hr : R.rate ⊥ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    calendarMRCA R (Ioi t) = ENNReal.ofReal (Real.exp (-(t + t ^ 2 / 2))) := by
  rw [calendarMRCA_eq R hr, Measure.map_apply isSizeFunction_size.measurable_cumIntensityInv
    measurableSet_Ioi, show cumIntensityInv size ⁻¹' Ioi t = Ioi (cumIntensity size t) by
      ext s
      exact isSizeFunction_size.lt_cumIntensityInv_iff ht s,
    Rhone.Probability.expMeasure_Ioi one_pos (isSizeFunction_size.cumIntensity_nonneg ht),
    cumIntensity_size, one_mul]

theorem mean_markedPair_lt (R : RateChain (Parts 2)) (hr : R.rate ⊥ = 1)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂markedPairLaw R θ) < (θ : ℝ) := by
  let μ := expMeasure 1
  let f := cumIntensityInv size
  have hpos : ∀ᵐ s ∂μ, 0 ≤ s := ContinuousTimeGenealogy.ae_nonneg_expMeasure one_pos
  have hmean : (∫ s, s ∂μ) = 1 := by
    calc
      _ = ∫ s, (ENNReal.ofReal s).toReal ∂μ :=
        integral_congr_ae (hpos.mono fun s hs => (ENNReal.toReal_ofReal hs).symm)
      _ = _ := by
        rw [integral_toReal ENNReal.measurable_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
          lintegral_ofReal_expMeasure_one, ENNReal.toReal_one]
  have hi : Integrable (fun s : ℝ => s) μ := by
    by_contra h
    have hz := integral_undef h
    change (∫ s, s ∂μ) = 0 at hz
    linarith
  have hf : Integrable f μ := by
    apply hi.mono' isSizeFunction_size.measurable_cumIntensityInv.aestronglyMeasurable
    filter_upwards [hpos] with s hs
    rw [Real.norm_of_nonneg (cumIntensityInv_nonneg size s)]
    rcases hs.eq_or_lt with h | h
    · simp [← h, cumIntensityInv_of_nonpos]
    · exact (inverse_lt h).le
  have hdiff : 0 < ∫ s, s - f s ∂μ := by
    have hnonneg : 0 ≤ᵐ[μ] fun s => s - f s := by
      filter_upwards [hpos] with s hs
      rcases hs.eq_or_lt with h | h
      · simp [← h, f, cumIntensityInv_of_nonpos]
      · exact sub_nonneg.mpr (inverse_lt h).le
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg (hi.sub hf)).mpr
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun s => s - f s) := by
      intro s hs
      exact (sub_pos.mpr (inverse_lt hs)).ne'
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [show μ (Ioi 0) = 1 by simp [μ, Rhone.Probability.expMeasure_Ioi one_pos]]
    exact zero_lt_one
  unfold markedPairLaw
  rw [calendarMRCA_eq R hr, pair_count_integral _ θ]
  · have hmap : (∫ t, t ∂μ.map f) = ∫ s, f s ∂μ := by
      exact integral_map isSizeFunction_size.measurable_cumIntensityInv.aemeasurable
        measurable_id.aestronglyMeasurable
    rw [hmap]
    rw [integral_sub hi hf, hmean] at hdiff
    exact mul_lt_of_lt_one_right (by exact_mod_cast hθ) (by linarith)
  · exact (ae_map_iff isSizeFunction_size.measurable_cumIntensityInv.aemeasurable
      (measurableSet_Ici (a := (0 : ℝ)))).mpr
      (Eventually.of_forall (cumIntensityInv_nonneg size))
  · rw [integrable_map_measure measurable_id.aestronglyMeasurable
      isSizeFunction_size.measurable_cumIntensityInv.aemeasurable]
    exact hf

private theorem xi_rate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ univ = 1) :
    (xiPartitionChain (α := Fin 2) Ξ).rate ⊥ = 1 := by
  rw [← xiBlockChain_rate_eq, xiBlockChain_pair_rate]
  · simp [measureReal_def, hΞ]
  · simp [coe_xiBlockCount]

theorem xi_counterexample (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ univ = 1) :
    let R := xiPartitionChain (α := Fin 2) Ξ
    (∀ᵐ p ∂R.jumpHoldLaw ⊥, p.1 1 = ⊤) ∧
      (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂markedPairLaw R 1) < 1 := by
  refine ⟨ae_firstJump_merger _ (xi_rate Ξ hΞ) ?_, ?_⟩
  · simp [xiPartitionChain_two_pair_eq_mass, measureReal_def, hΞ]
  · simpa using mean_markedPair_lt _ (xi_rate Ξ hΞ) 1 one_pos

theorem lambda_counterexample (Λ : Measure ℝ) (hΛ : Λ (Icc 0 1) = 1) :
    let hf : Λ (Icc 0 1) ≠ ⊤ := by rw [hΛ]; exact ENNReal.one_ne_top
    let R := (PartitionRateFamily.ofLambda Λ hf).chains 2
    (∀ᵐ p ∂R.jumpHoldLaw ⊥, p.1 1 = ⊤) ∧
      (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂markedPairLaw R 1) < 1 := by
  dsimp only
  let hf : Λ (Icc 0 1) ≠ ⊤ := by rw [hΛ]; exact ENNReal.one_ne_top
  let := isFiniteMeasure_lambdaRankedMeasure Λ hf
  rw [← xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda Λ hf]
  exact xi_counterexample _ (by rw [lambdaRankedMeasure_univ, hΛ])

end Rhone.Statistics.MultipleMergerCalendarPairwise
