/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FinitePoissonCounts
public import Rhone.Probability.WeakConvergence.CountableLawConvergence
public import Rhone.Probability.WeakConvergence.WeakProbabilityEventTransfer

/-! # Weak and uniform event convergence of finite Poisson mixtures -/

@[expose] public section

namespace Rhone.Probability

open Filter Finset MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped NNReal ENNReal Topology

variable {ι : Type*} [Fintype ι]

noncomputable def independentPoissonCountRow (rate : ℝ≥0) (x : ι → ℝ) : Measure (ι → ℕ) :=
  Measure.pi (fun i => poissonMeasure (rate * Real.toNNReal (x i)))

instance independentPoissonCountRow_isProbability (rate : ℝ≥0) (x : ι → ℝ) :
    IsProbabilityMeasure (independentPoissonCountRow rate x) := by
  unfold independentPoissonCountRow
  infer_instance

private theorem continuous_independentPoissonCountRow_real_singleton (rate : ℝ≥0) (k : ι → ℕ) :
    Continuous (fun x => (independentPoissonCountRow rate x).real {k}) := by
  have he (x : ι → ℝ) : (independentPoissonCountRow rate x).real {k} =
      ∏ i, (poissonMeasure (rate * Real.toNNReal (x i))).real {k i} := by
    rw [measureReal_def, independentPoissonCountRow, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  simp_rw [he, poissonMeasure_real_singleton, NNReal.coe_mul, Real.coe_toNNReal']
  refine continuous_finsetProd _ (fun i _ => ?_)
  let f (x : ι → ℝ) := (rate : ℝ) * max (x i) 0
  have hf : Continuous f := continuous_const.mul ((continuous_apply i).max continuous_const)
  exact ((Real.continuous_exp.comp hf.neg).mul (hf.pow _)).div_const _

theorem measurable_independentPoissonCountRow (rate : ℝ≥0) :
    Measurable (independentPoissonCountRow (ι := ι) rate) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have he (x : ι → ℝ) : independentPoissonCountRow rate x A =
      ∑' k, A.indicator (fun k => independentPoissonCountRow rate x {k}) k :=
    (Measure.tsum_indicator_apply_singleton _ _ hA).symm
  simp_rw [he]
  apply Measurable.tsum
  intro k
  by_cases hk : k ∈ A
  · simp only [Set.indicator_of_mem hk]
    have he' (x : ι → ℝ) : independentPoissonCountRow rate x {k} =
        ENNReal.ofReal ((independentPoissonCountRow rate x).real {k}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [he']
    exact ENNReal.measurable_ofReal.comp
      (continuous_independentPoissonCountRow_real_singleton rate k).measurable
  · simpa only [Set.indicator_of_notMem hk] using
      (measurable_const : Measurable (fun _ : ι → ℝ => (0 : ℝ≥0∞)))

noncomputable def finitePoissonCountKernel (rate : ℝ≥0) : Kernel (ι → ℝ) (ι → ℕ) where
  toFun := independentPoissonCountRow rate
  measurable' := measurable_independentPoissonCountRow rate

instance finitePoissonCountKernel_isMarkov (rate : ℝ≥0) :
    IsMarkovKernel (finitePoissonCountKernel (ι := ι) rate) := by
  constructor
  intro x
  change IsProbabilityMeasure (independentPoissonCountRow rate x)
  infer_instance

noncomputable def finitePoissonCountMixture (rate : ℝ≥0)
    (μ : ProbabilityMeasure (ι → ℝ)) : ProbabilityMeasure (ι → ℕ) :=
  ⟨finitePoissonCountKernel rate ∘ₘ (μ : Measure (ι → ℝ)), inferInstance⟩

private noncomputable def boundedPoissonCell (rate : ℝ≥0) (k : ι → ℕ) :
    BoundedContinuousFunction (ι → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (independentPoissonCountRow rate x).real {k},
      continuous_independentPoissonCountRow_real_singleton rate k⟩ 1
    (by
      intro x y
      change dist ((independentPoissonCountRow rate x).real {k})
        ((independentPoissonCountRow rate y).real {k}) ≤ 1
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [measureReal_nonneg (μ := independentPoissonCountRow rate x) (s := {k}),
        measureReal_le_one (μ := independentPoissonCountRow rate y) (s := {k})],
        by linarith [measureReal_nonneg (μ := independentPoissonCountRow rate y) (s := {k}),
        measureReal_le_one (μ := independentPoissonCountRow rate x) (s := {k})]⟩)

theorem tendsto_finitePoissonCountMixture_real_singleton (rate : ℝ≥0)
    {μ : ℕ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (h : Tendsto μ atTop (𝓝 ν)) (k : ι → ℕ) :
    Tendsto (fun N => (finitePoissonCountMixture rate (μ N)).toMeasure.real {k}) atTop
      (𝓝 ((finitePoissonCountMixture rate ν).toMeasure.real {k})) := by
  let K := finitePoissonCountKernel (ι := ι) rate
  have he (m : ProbabilityMeasure (ι → ℝ)) :
      (finitePoissonCountMixture rate m).toMeasure.real {k} =
        ∫ x, boundedPoissonCell rate k x ∂m.toMeasure := by
    change ((K ∘ₘ m.toMeasure) {k}).toReal = ∫ x, ((K x) {k}).toReal ∂m.toMeasure
    rw [Measure.bind_apply (measurableSet_singleton _) K.aemeasurable]
    exact (integral_toReal (K.measurable_coe (measurableSet_singleton _)).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top (K x) _)).symm
  simp only [he]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (boundedPoissonCell rate k)

theorem eventually_uniform_event_finitePoissonCountMixture (rate : ℝ≥0)
    {μ : ℕ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (h : Tendsto μ atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set (ι → ℕ),
      |(finitePoissonCountMixture rate (μ n)).toMeasure.real A -
        (finitePoissonCountMixture rate ν).toMeasure.real A| < ε :=
  eventually_uniform_event_of_tendsto_singleton _ _
    (Eventually.of_forall fun _ => inferInstance)
    (tendsto_finitePoissonCountMixture_real_singleton rate h) hε

theorem tendsto_finitePoissonCountMixture (rate : ℝ≥0)
    {μ : ℕ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun N => finitePoissonCountMixture rate (μ N)) atTop
      (𝓝 (finitePoissonCountMixture rate ν)) := by
  refine tendsto_probabilityMeasure_of_event_difference (μ := fun _ => finitePoissonCountMixture
    rate ν) tendsto_const_nhds ?_
  intro A _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_event_finitePoissonCountMixture rate h hε] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
  exact hN A

end Rhone.Probability
