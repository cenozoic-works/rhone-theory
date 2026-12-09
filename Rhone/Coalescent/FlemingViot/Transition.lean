/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.BlockColour
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Measurable frequency transitions from arbitrary finite Λ -/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial Filter Set
open Rhone.MarkovChain
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Rhone.Coalescent

local notation "I" => Set.Icc (0 : ℝ) 1

variable {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)

noncomputable def lambdaFVProbability (t : ℝ≥0) (x : I) : ProbabilityMeasure ℝ :=
  let h := (existsUnique_lambdaFVMoment_probability hΛ t x.property).exists
  ⟨h.choose, h.choose_spec.1⟩

theorem lambdaFVProbability_support (t : ℝ≥0) (x : I) :
    (lambdaFVProbability hΛ t x : Measure ℝ) Iᶜ = 0 :=
  (existsUnique_lambdaFVMoment_probability hΛ t x.property).exists.choose_spec.2.1

theorem integral_lambdaFVProbability_pow (t : ℝ≥0) (x : I) (n : ℕ) :
    (∫ y, y ^ n ∂(lambdaFVProbability hΛ t x : Measure ℝ)) = lambdaFVMoment Λ t x n :=
  ((existsUnique_lambdaFVMoment_probability hΛ t x.property).exists.choose_spec.2.2 n).symm

theorem continuous_lambdaFVMoment (Λ : Measure ℝ) (n : ℕ) :
    Continuous (fun z : ℝ≥0 × I => lambdaFVMoment Λ z.1 z.2 n) := by
  let R := lambdaPartitionChain (Fin n) Λ
  have h (z : ℝ≥0 × I) :
      lambdaFVMoment Λ z.1 z.2 n =
        ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
          R.semigroup z.1 ⊥ π * (z.2 : ℝ) ^ π.parts.card := by
    unfold lambdaFVMoment
    rw [integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro π _
    rw [smul_eq_mul, measureReal_def, FinChain.kernel_apply_singleton]
    exact congrArg (fun a => a * (z.2 : ℝ) ^ π.parts.card)
      (ENNReal.toReal_ofReal (R.semigroup_nonneg z.1.coe_nonneg ⊥ π))
  simp_rw [h]
  apply continuous_finsetSum
  intro π _
  have ht : Continuous (fun t : ℝ => R.semigroup t ⊥ π) := by
    rw [continuous_iff_continuousAt]
    exact fun t => (R.hasDerivAt_semigroup t ⊥ π).continuousAt
  exact (ht.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_subtype_val.comp continuous_snd).pow _)

private theorem integrable_lambdaFVProbability_polynomial (z : ℝ≥0 × I) (p : ℝ[X]) :
    Integrable (fun y => p.eval y) (lambdaFVProbability hΛ z.1 z.2 : Measure ℝ) := by
  rw [← Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.mpr (lambdaFVProbability_support hΛ z.1 z.2))]
  exact p.continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem continuous_lambdaFVProbability_integral_polynomial (p : ℝ[X]) :
    Continuous (fun z : ℝ≥0 × I =>
      ∫ y, p.eval y ∂(lambdaFVProbability hΛ z.1 z.2 : Measure ℝ)) := by
  have h (z : ℝ≥0 × I) :
      (∫ y, p.eval y ∂(lambdaFVProbability hΛ z.1 z.2 : Measure ℝ)) =
        ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * lambdaFVMoment Λ z.1 z.2 n := by
    rw [show (fun y : ℝ => p.eval y) =
      (fun y : ℝ => ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * y ^ n) by
        funext y; exact Polynomial.eval_eq_sum_range y]
    rw [integral_finsetSum _]
    · simp_rw [integral_const_mul, integral_lambdaFVProbability_pow]
    · intro n _
      rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr
        (lambdaFVProbability_support hΛ z.1 z.2))]
      exact (continuous_const.mul (continuous_id.pow n)).continuousOn.integrableOn_compact
        isCompact_Icc
  simp_rw [h]
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_lambdaFVMoment Λ n)

private theorem lambdaFVProbability_polynomial_approx (f : ℝ →ᵇ ℝ) (p : ℝ[X])
    {δ : ℝ} (h : ∀ y ∈ I, |f y - p.eval y| < δ) (z : ℝ≥0 × I) :
    dist (∫ y, f y ∂(lambdaFVProbability hΛ z.1 z.2 : Measure ℝ))
      (∫ y, p.eval y ∂(lambdaFVProbability hΛ z.1 z.2 : Measure ℝ)) ≤ δ := by
  let μ := (lambdaFVProbability hΛ z.1 z.2 : Measure ℝ)
  have hμ : μ.restrict I = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (lambdaFVProbability_support hΛ z.1 z.2))
  rw [Real.dist_eq, ← integral_sub (f.integrable μ)
    (integrable_lambdaFVProbability_polynomial hΛ z p)]
  change |∫ y, f y - p.eval y ∂μ| ≤ δ
  rw [← hμ, ← Real.norm_eq_abs]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := I) (C := δ)
    (measure_lt_top μ _) (f := fun y => f y - p.eval y) fun y hy => by
      rw [Real.norm_eq_abs]
      exact (h y hy).le
  have huniv : μ.real I = 1 := by
    rw [measureReal_def, ← Measure.restrict_apply_univ, hμ, measure_univ, ENNReal.toReal_one]
  simpa [huniv] using hb

theorem continuous_lambdaFVProbability :
    Continuous (fun z : ℝ≥0 × I => lambdaFVProbability hΛ z.1 z.2) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr ?_
  intro f
  rw [Metric.continuous_iff]
  intro z ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f
    f.continuous.continuousOn (ε / 3) (by positivity)
  have hp' : ∀ y ∈ I, |f y - p.eval y| < ε / 3 := fun y hy => by
    rw [abs_sub_comm]
    exact hp y hy
  let F (w : ℝ≥0 × I) := ∫ y, f y ∂(lambdaFVProbability hΛ w.1 w.2 : Measure ℝ)
  let G (w : ℝ≥0 × I) := ∫ y, p.eval y ∂(lambdaFVProbability hΛ w.1 w.2 : Measure ℝ)
  have hG : Continuous G := continuous_lambdaFVProbability_integral_polynomial hΛ p
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuous_iff.mp hG z (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  change dist (F w) (F z) < ε
  have hFw : dist (F w) (G w) ≤ ε / 3 := lambdaFVProbability_polynomial_approx hΛ f p hp' w
  have hFz : dist (G z) (F z) ≤ ε / 3 := by
    rw [dist_comm]
    exact lambdaFVProbability_polynomial_approx hΛ f p hp' z
  have hd := dist_triangle4 (F w) (G w) (G z) (F z)
  linarith [hGδ w hw]

theorem measurable_lambdaFVProbability_toMeasure :
    Measurable (fun z : ℝ≥0 × I => (lambdaFVProbability hΛ z.1 z.2 : Measure ℝ)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hgen : (MeasurableSpace.generateFrom {S : Set ℝ | IsClosed S}) =
      (inferInstance : MeasurableSpace ℝ) :=
    borel_eq_generateFrom_isClosed.symm.trans (BorelSpace.measurable_eq (α := ℝ)).symm
  refine MeasurableSpace.induction_on_inter hgen.symm isPiSystem_isClosed (by simp) ?_ ?_ ?_ S hS
  · intro C hC
    have hc : IsClosed C := hC
    apply measurable_of_tendsto_metrizable (f := fun n (z : ℝ≥0 × I) =>
      ∫⁻ y, hc.apprSeq n y ∂(lambdaFVProbability hΛ z.1 z.2 : Measure ℝ))
    · exact fun n => ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (hc.apprSeq n)).comp (continuous_lambdaFVProbability hΛ)).measurable
    · exact tendsto_pi_nhds.mpr fun z => HasOuterApproxClosed.tendsto_lintegral_apprSeq hc _
  · intro C hC h
    simp_rw [measure_compl hC (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub h
  · intro C hd hC h
    simp_rw [measure_iUnion hd hC]
    exact Measurable.tsum h

noncomputable def lambdaFVJointTransition : Kernel (ℝ≥0 × I) ℝ :=
  ⟨fun z : ℝ≥0 × I => (lambdaFVProbability hΛ z.1 z.2 : Measure ℝ),
    measurable_lambdaFVProbability_toMeasure hΛ⟩

noncomputable def lambdaFVTransition (t : ℝ≥0) : Kernel I ℝ :=
  (lambdaFVJointTransition hΛ).comap (fun x : I => (t, x))
    (measurable_const.prodMk measurable_id)

instance (t : ℝ≥0) : IsMarkovKernel (lambdaFVTransition hΛ t) where
  isProbabilityMeasure x := (lambdaFVProbability hΛ t x).property

noncomputable def lambdaFVIntervalTransition (t : ℝ≥0) : Kernel I I :=
  (lambdaFVTransition hΛ t).comapRight (MeasurableEmbedding.subtype_coe measurableSet_Icc)

theorem map_lambdaFVIntervalTransition (t : ℝ≥0) (x : I) :
    (lambdaFVIntervalTransition hΛ t x).map Subtype.val = lambdaFVTransition hΛ t x := by
  change ((lambdaFVTransition hΛ t x).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.mpr (lambdaFVProbability_support hΛ t x))

instance (t : ℝ≥0) : IsMarkovKernel (lambdaFVIntervalTransition hΛ t) where
  isProbabilityMeasure x := by
    have h := Measure.isProbabilityMeasure_map_iff (μ := lambdaFVIntervalTransition hΛ t x)
      measurable_subtype_coe.aemeasurable
    rw [map_lambdaFVIntervalTransition hΛ t x] at h
    exact h.mp inferInstance

theorem integral_lambdaFVIntervalTransition_pow (t : ℝ≥0) (x : I) (n : ℕ) :
    (∫ y : I, (y : ℝ) ^ n ∂(lambdaFVIntervalTransition hΛ t x)) = lambdaFVMoment Λ t x n := by
  rw [← (MeasurableEmbedding.subtype_coe (s := I) measurableSet_Icc).integral_map
      (fun y : ℝ => y ^ n),
    map_lambdaFVIntervalTransition]
  exact integral_lambdaFVProbability_pow hΛ t x n

end Rhone.Coalescent
