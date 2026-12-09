/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.CadlagLaw
public import Rhone.Probability.Kernel.KernelCoordinateMarkov
public import Rhone.MarkovChain.JumpProcesses.ContinuousStateStopping
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Strong Markov conditioning for càdlàg neutral Λ-Fleming–Viot laws -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Rhone.Probability Rhone.MarkovChain Filter Topology
open scoped NNReal ENNReal Matrix

local notation "I" => Set.Icc (0 : ℝ) 1

abbrev LambdaFVCadlagPath := {g : ℝ≥0 → I // IsCadlag g}

def lambdaFVCadlagEval (t : ℝ≥0) (ω : LambdaFVCadlagPath) : I := ω.val t

theorem measurable_lambdaFVCadlagEval (t : ℝ≥0) : Measurable (lambdaFVCadlagEval t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

noncomputable def lambdaFVCadlagFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace LambdaFVCadlagPath) :=
  Filtration.natural lambdaFVCadlagEval
    (fun t => (measurable_lambdaFVCadlagEval t).stronglyMeasurable)

theorem measurable_lambdaFVCadlagEval_adapted (t : ℝ≥0) :
    Measurable[lambdaFVCadlagFiltration t] (lambdaFVCadlagEval t) :=
  (Filtration.stronglyAdapted_natural
    (fun t => (measurable_lambdaFVCadlagEval t).stronglyMeasurable) t).measurable

private theorem continuous_lambdaFVMoment_fixedElapsed (Λ : Measure ℝ) (d : ℝ≥0) (n : ℕ) :
    Continuous (fun y : I => lambdaFVMoment Λ d y n) := by
  let pick : I → ℝ≥0 × I := fun y => (d, y)
  let F (p : ℝ≥0 × I) := lambdaFVMoment Λ p.1 p.2 n
  have hF : Continuous F := continuous_lambdaFVMoment Λ n
  have hp : Continuous pick := continuous_const.prodMk continuous_id
  change Continuous (F ∘ pick)
  exact hF.comp hp

set_option maxHeartbeats 800000 in
theorem setIntegral_lambdaFVCadlag_stopping_pow {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤) (x : I)
    (ν : Measure LambdaFVCadlagPath) [IsProbabilityMeasure ν]
    (hν : ν.map Subtype.val = lambdaFVCoordinateLaw hΛ x)
    {τ : LambdaFVCadlagPath → ℝ≥0}
    (hτ : IsStoppingTime lambdaFVCadlagFiltration (fun ω => (τ ω : WithTop ℝ≥0)))
    (d : ℝ≥0) (n : ℕ) {A : Set LambdaFVCadlagPath} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ ω in A, lambdaFVMoment Λ d (lambdaFVCadlagEval (τ ω) ω) n ∂ν) =
      ∫ ω in A, (lambdaFVCadlagEval (τ ω + d) ω : ℝ) ^ n ∂ν := by
  let g (y : I) := (y : ℝ) ^ n
  let k (y : I) := lambdaFVMoment Λ d y n
  have hg : Continuous g := continuous_subtype_val.pow n
  have hk : Continuous k := continuous_lambdaFVMoment_fixedElapsed Λ d n
  have hg₀ (y : I) : 0 ≤ g y := pow_nonneg y.property.1 n
  have hgC (y : I) : ‖g y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg₀ y)]
    exact pow_le_one₀ y.property.1 y.property.2
  have hkC (y : I) : ‖k y‖ ≤ 1 := by
    change ‖lambdaFVMoment Λ d y n‖ ≤ 1
    rw [← integral_lambdaFVIntervalTransition_pow hΛ d y n]
    have hb := norm_integral_le_of_norm_le_const (μ := lambdaFVIntervalTransition hΛ d y)
      (f := g) (C := 1) (ae_of_all _ hgC)
    simpa [g, measureReal_def] using hb
  refine setIntegral_stopped_of_continuous_payoffs measurable_lambdaFVCadlagEval_adapted
    g k hgC hkC d hg hk (ae_of_all _ fun ω => ω.property.isRightContinuous) ?_ hτ hA
  intro s B hB
  rcases eq_or_lt_of_le d.property with he | hd
  · have he' : d = 0 := Subtype.ext he.symm
    subst d
    simp [k, g, lambdaFVMoment_at_zero]
  · have hd' : 0 < d := hd
    have hPast : Integrable (fun ω => k (lambdaFVCadlagEval s ω)) ν :=
      Integrable.of_bound (hk.measurable.comp
        (measurable_lambdaFVCadlagEval s)).aestronglyMeasurable 1 (ae_of_all _ fun _ => hkC _)
    have hFuture : Integrable (fun ω => g (lambdaFVCadlagEval (s + d) ω)) ν :=
      Integrable.of_bound (hg.measurable.comp
        (measurable_lambdaFVCadlagEval (s + d))).aestronglyMeasurable 1 (ae_of_all _ fun _ => hgC _)
    have hPast' : Integrable (fun ω => ∫ y, g y ∂lambdaFVIntervalTransition hΛ d
        (lambdaFVCadlagEval s ω)) ν := by
      simpa only [g, integral_lambdaFVIntervalTransition_pow] using hPast
    have h := setIntegral_future_of_kernelCoordinateLaw (lambdaFVIntervalTransition hΛ) x
      (lambdaFVCoordinateLaw_projective hΛ x) lambdaFVCadlagEval
      (fun t => (measurable_lambdaFVCadlagEval t).stronglyMeasurable) hν hd' hg.measurable hg₀
      (fun _ => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hPast' hFuture hB
    simpa only [g, integral_lambdaFVIntervalTransition_pow] using h

private theorem measurable_lambdaFVCadlag_stopped_future
    {τ : LambdaFVCadlagPath → ℝ≥0}
    (hτ : IsStoppingTime lambdaFVCadlagFiltration (fun ω => (τ ω : WithTop ℝ≥0))) (d : ℝ≥0) :
    Measurable (fun ω => lambdaFVCadlagEval (τ ω + d) ω) := by
  refine measurable_of_tendsto_metrizable (f := fun m ω =>
    lambdaFVCadlagEval (dyadicCeilTime m (τ ω) + d) ω) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro m
    refine measurable_stoppingTime_comp_of_countable_range (isStoppingTime_dyadicCeilTime hτ m)
      ((countable_range_dyadicCeilTime m).mono ?_) (fun t => measurable_lambdaFVCadlagEval (t + d))
    rintro _ ⟨ω, rfl⟩
    exact ⟨τ ω, rfl⟩
  · intro ω
    apply tendsto_comp_of_rightContinuous_of_eventually_ge ω.property.isRightContinuous
      ((tendsto_dyadicCeilTime (τ ω)).add_const d)
      (Eventually.of_forall fun m => add_le_add_left (le_dyadicCeilTime m (τ ω)) d)

/-- Source: bertoin_le_gall2003, §5.1, p. 278, §5.3, p. 283. -/
theorem lambdaFVCadlag_stopping_transition {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤) (x : I)
    (ν : Measure LambdaFVCadlagPath) [IsProbabilityMeasure ν]
    (hν : ν.map Subtype.val = lambdaFVCoordinateLaw hΛ x)
    {τ : LambdaFVCadlagPath → ℝ≥0}
    (hτ : IsStoppingTime lambdaFVCadlagFiltration (fun ω => (τ ω : WithTop ℝ≥0))) (d : ℝ≥0)
    {A : Set LambdaFVCadlagPath} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (ν.restrict A).map (fun ω => lambdaFVCadlagEval (τ ω + d) ω) =
      lambdaFVIntervalTransition hΛ d ∘ₘ
        (ν.restrict A).map (fun ω => lambdaFVCadlagEval (τ ω) ω) := by
  let f (ω : LambdaFVCadlagPath) := lambdaFVCadlagEval (τ ω + d) ω
  let h (ω : LambdaFVCadlagPath) := lambdaFVCadlagEval (τ ω) ω
  have hf : Measurable f := measurable_lambdaFVCadlag_stopped_future hτ d
  have hh : Measurable h :=
    (measurable_stopped_of_rightContinuous measurable_lambdaFVCadlagEval_adapted
      (fun ω => ω.property.isRightContinuous) hτ).mono hτ.measurableSpace_le le_rfl
  let K := lambdaFVIntervalTransition hΛ d
  let μ := ν.restrict A
  let L := μ.map f
  let M := K ∘ₘ μ.map h
  have : IsFiniteMeasure L := inferInstanceAs (IsFiniteMeasure (μ.map f))
  have : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure (K ∘ₘ μ.map h))
  change L = M
  have he := MeasurableEmbedding.subtype_coe (s := I) measurableSet_Icc
  apply he.map_injective
  apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq
  · rw [he.map_apply, show Subtype.val ⁻¹' Iᶜ = (∅ : Set I) by ext y; simp, measure_empty]
  · rw [he.map_apply, show Subtype.val ⁻¹' Iᶜ = (∅ : Set I) by ext y; simp, measure_empty]
  intro n
  rw [he.integral_map, he.integral_map]
  have hc : Continuous (fun y : I => (y : ℝ) ^ n) := continuous_subtype_val.pow n
  change (∫ y : I, (y : ℝ) ^ n ∂μ.map f) = ∫ y : I, (y : ℝ) ^ n ∂K ∘ₘ μ.map h
  rw [integral_map hf.aemeasurable hc.measurable.aestronglyMeasurable,
    Measure.comp_eq_comp_const_apply, Kernel.integral_comp
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    Kernel.const_apply]
  change (∫ ω, (f ω : ℝ) ^ n ∂μ) = ∫ y : I,
    (∫ z : I, (z : ℝ) ^ n ∂lambdaFVIntervalTransition hΛ d y) ∂μ.map h
  simp_rw [integral_lambdaFVIntervalTransition_pow]
  have hm : Measurable (fun y : I => lambdaFVMoment Λ d y n) :=
    (continuous_lambdaFVMoment_fixedElapsed Λ d n).measurable
  rw [integral_map hh.aemeasurable hm.aestronglyMeasurable]
  exact (setIntegral_lambdaFVCadlag_stopping_pow hΛ x ν hν hτ d n hA).symm

/-- Source: bertoin_le_gall2003, §5.2, Thm 3, eq. (18), pp. 280–282. -/
theorem lambdaFVCadlagLaw_blockCountDuality {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤) (x : I)
    (ν : Measure LambdaFVCadlagPath)
    (hν : ν.map Subtype.val = lambdaFVCoordinateLaw hΛ x) (t : ℝ≥0) (n : ℕ) :
    (∫ ω, (lambdaFVCadlagEval t ω : ℝ) ^ n ∂ν) =
      ((lambdaBlockChain Λ n).semigroup t *ᵥ (fun j => (x : ℝ) ^ j.val)) (Fin.last n) := by
  have he : Measurable (fun ω : ℝ≥0 → I => (ω t : ℝ) ^ n) :=
    (continuous_subtype_val.pow n).measurable.comp (measurable_pi_apply t)
  have hi := integral_map (μ := ν) (φ := Subtype.val)
    (f := fun ω : ℝ≥0 → I => (ω t : ℝ) ^ n)
    measurable_subtype_coe.aemeasurable he.aestronglyMeasurable
  rw [hν, lambdaFVCoordinateLaw_momentDuality, lambdaFVMoment_eq_blockCountOperator] at hi
  exact hi.symm

theorem lambdaFVCadlagLaw_blockCountDuality_commonClock {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤) (x : I)
    (ν : Measure LambdaFVCadlagPath)
    (hν : ν.map Subtype.val = lambdaFVCoordinateLaw hΛ x)
    (R : ℝ≥0 → ℝ≥0) (t : ℝ≥0) (n : ℕ) :
    (∫ ω, (lambdaFVCadlagEval (R t) ω : ℝ) ^ n ∂ν) =
      ((lambdaBlockChain Λ n).semigroup (R t) *ᵥ (fun j => (x : ℝ) ^ j.val)) (Fin.last n) :=
  lambdaFVCadlagLaw_blockCountDuality hΛ x ν hν (R t) n

end Rhone.Coalescent
