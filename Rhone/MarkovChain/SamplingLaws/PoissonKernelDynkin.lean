/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.PoissonKernel
public import Rhone.Probability.PoissonSeriesDerivative
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Dynkin's equation for Poissonized measurable-state kernels -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.Probability
open scoped NNReal Topology

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

noncomputable def unitJumpDrift (K : Kernel S S) (f : S → ℝ) (x : S) : ℝ :=
  (∫ y, f y ∂K x) - f x

theorem measurable_unitJumpDrift (K : Kernel S S) [IsMarkovKernel K] {f : S → ℝ}
    (hf : Measurable f) : Measurable (unitJumpDrift K f) :=
  (hf.stronglyMeasurable.integral_kernel).measurable.sub hf

private theorem integral_markov_abs_le (K : Kernel S S) [IsMarkovKernel K]
    {f : S → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : S) :
    |∫ y, f y ∂K x| ≤ C := by
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := K x)
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hC y)))

theorem unitJumpDrift_abs_le (K : Kernel S S) [IsMarkovKernel K] {f : S → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : S) : |unitJumpDrift K f x| ≤ 2 * C := by
  unfold unitJumpDrift
  exact (abs_sub _ _).trans (by linarith [integral_markov_abs_le K hC x, hC x])

private theorem integral_poissonized_power (K : Kernel S S) [IsMarkovKernel K] {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (r : ℝ≥0) (x : S) :
    (∫ y, f y ∂poissonizedKernel K r x) = ∫ n, (∫ y, f y ∂(K ^ n) x) ∂poissonMeasure r := by
  rw [poissonizedKernel_apply]
  have hi : Integrable f (kernelPowerAt K x ∘ₘ poissonMeasure r) := by
    have h := Integrable.of_bound (μ := poissonizedKernel K r x) hf.aestronglyMeasurable C
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hC y))
    exact h
  have h := Kernel.integral_comp (η := kernelPowerAt K x)
    (κ := Kernel.const Unit (poissonMeasure r)) (a := ())
    (by simpa only [Kernel.comp_apply, Kernel.const_apply] using hi)
  simpa only [Kernel.comp_apply, Kernel.const_apply, kernelPowerAt, Kernel.coe_mk] using h

private theorem integral_power_drifts (K : Kernel S S) [IsMarkovKernel K] {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : S) (n : ℕ) :
    (∫ y, unitJumpDrift K f y ∂(K ^ n) x) =
      (∫ y, f y ∂(K ^ (n + 1)) x) - ∫ y, f y ∂(K ^ n) x := by
  have hI {K' : Kernel S S} [IsMarkovKernel K'] (h : S → ℝ) (hm : Measurable h)
      (hb : ∀ y, |h y| ≤ C) : Integrable h (K' x) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hb y))
  unfold unitJumpDrift
  rw [integral_sub
    (hI (K' := K ^ n) _ (hf.stronglyMeasurable.integral_kernel).measurable (integral_markov_abs_le K hC))
    (hI (K' := K ^ n) _ hf hC)]
  rw [pow_succ']
  have he : K * K ^ n = K ∘ₖ (K ^ n) := rfl
  rw [he, Kernel.integral_comp (hI (K' := K ∘ₖ (K ^ n)) _ hf hC)]

theorem poissonizedKernel_dynkin (K : Kernel S S) [IsMarkovKernel K] {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : S) (t : ℝ≥0) :
    (∫ y, f y ∂poissonizedKernel K t x) - f x =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ y, unitJumpDrift K f y ∂poissonizedKernel K u.toNNReal x := by
  let a (n : ℕ) := ∫ y, f y ∂(K ^ n) x
  let b (n : ℕ) := a (n + 1)
  have ha (n : ℕ) : |a n| ≤ C := integral_markov_abs_le (K ^ n) hC x
  have hb (n : ℕ) : |b n| ≤ C := ha (n + 1)
  have hc : Continuous (fun u ↦ poissonSeries b u - poissonSeries a u) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_poissonSeries hb u).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_poissonSeries ha u).continuousAt)
  have hft : ∀ r : ℝ≥0, poissonSeries a (r : ℝ) = ∫ y, f y ∂poissonizedKernel K r x := by
    intro r
    rw [poissonSeries_eq_integral ha r, integral_poissonized_power K hf hC r x]
  rw [← hft t, show f x = poissonSeries a 0 by
    have h := hft 0
    rw [poissonizedKernel_zero, Kernel.id_apply, integral_dirac' _ _ hf.stronglyMeasurable] at h
    exact h.symm]
  calc
    _ = ∫ u in (0 : ℝ)..(t : ℝ), poissonSeries b u - poissonSeries a u := by
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · exact fun u _ ↦ hasDerivAt_poissonSeries ha u
      · exact hc.intervalIntegrable _ _
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le t.coe_nonneg] at hu
        exact hu.1
      change poissonSeries b u - poissonSeries a u =
        ∫ y, unitJumpDrift K f y ∂poissonizedKernel K u.toNNReal x
      conv_lhs => rw [← Real.coe_toNNReal _ hu0]
      rw [poissonSeries_eq_integral ha u.toNNReal,
        poissonSeries_eq_integral hb u.toNNReal,
        integral_poissonized_power K (measurable_unitJumpDrift K hf) (unitJumpDrift_abs_le K hC)]
      have hi (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ C) :
          Integrable c (poissonMeasure u.toNNReal) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
          (Eventually.of_forall fun n ↦ (Real.norm_eq_abs _).trans_le (hc n))
      rw [← integral_sub (hi b hb) (hi a ha)]
      exact integral_congr_ae (Eventually.of_forall fun n ↦ (integral_power_drifts K hf hC x n).symm)

theorem continuous_poissonizedKernel_integral (K : Kernel S S) [IsMarkovKernel K] (x : S)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Continuous (fun u : ℝ ↦ ∫ y, f y ∂poissonizedKernel K u.toNNReal x) := by
  let a (n : ℕ) := ∫ y, f y ∂(K ^ n) x
  have ha (n : ℕ) : |a n| ≤ C := integral_markov_abs_le (K ^ n) hC x
  have he : (fun u : ℝ ↦ ∫ y, f y ∂poissonizedKernel K u.toNNReal x) =
      fun u ↦ poissonSeries a (u.toNNReal : ℝ) := by
    funext u
    rw [poissonSeries_eq_integral ha, integral_poissonized_power K hf hC]
  rw [he]
  have hs : Continuous (poissonSeries a) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_poissonSeries ha u).continuousAt
  exact hs.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)

def BoundedDynkinSolution (K : Kernel S S) (Q : ℝ≥0 → Kernel S S) : Prop :=
  ∀ (f : S → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ x (t : ℝ≥0),
    IntervalIntegrable (fun u : ℝ ↦ ∫ y, unitJumpDrift K f y ∂Q u.toNNReal x) volume 0 t ∧
      ((∫ y, f y ∂Q t x) - f x =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ y, unitJumpDrift K f y ∂Q u.toNNReal x)

theorem boundedDynkinSolution_poissonized (K : Kernel S S) [IsMarkovKernel K] :
    BoundedDynkinSolution K (poissonizedKernel K) := by
  intro f hf ⟨C, hC⟩ x t
  refine ⟨?_, poissonizedKernel_dynkin K hf hC x t⟩
  exact (continuous_poissonizedKernel_integral K x (measurable_unitJumpDrift K hf)
    (unitJumpDrift_abs_le K hC)).intervalIntegrable _ _

theorem boundedDynkinSolution_eq_small (K : Kernel S S) [IsMarkovKernel K]
    (P Q : ℝ≥0 → Kernel S S) [∀ t, IsMarkovKernel (P t)] [∀ t, IsMarkovKernel (Q t)]
    (hP : BoundedDynkinSolution K P) (hQ : BoundedDynkinSolution K Q) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ 1 / 4) : P t = Q t := by
  have bound (n : ℕ) (f : S → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
      (x : S) (s : ℝ≥0) (hs : (s : ℝ) ≤ 1 / 4) :
      |(∫ y, f y ∂P s x) - (∫ y, f y ∂Q s x)| ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
    induction n generalizing f C x s with
    | zero =>
      rw [pow_zero, mul_one]
      have hp := integral_markov_abs_le (P s) hC x
      have hq := integral_markov_abs_le (Q s) hC x
      exact (abs_sub _ _).trans (by linarith)
    | succ n ih =>
      obtain ⟨hiP, heP⟩ := hP f hf ⟨C, hC⟩ x s
      obtain ⟨hiQ, heQ⟩ := hQ f hf ⟨C, hC⟩ x s
      have he :
          (∫ y, f y ∂P s x) - (∫ y, f y ∂Q s x) =
            ∫ u in (0 : ℝ)..(s : ℝ),
              (∫ y, unitJumpDrift K f y ∂P u.toNNReal x) -
                (∫ y, unitJumpDrift K f y ∂Q u.toNNReal x) := by
        rw [intervalIntegral.integral_sub hiP hiQ]
        linarith
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (s : ℝ)) (C := 2 * (2 * C) * (1 / 2 : ℝ) ^ n) (f :=
          fun u : ℝ ↦ (∫ y, unitJumpDrift K f y ∂P u.toNNReal x) -
            (∫ y, unitJumpDrift K f y ∂Q u.toNNReal x)) (fun u hu ↦ by
              rw [Set.uIoc_of_le s.coe_nonneg] at hu
              rw [Real.norm_eq_abs]
              apply ih _ (measurable_unitJumpDrift K hf) _ (unitJumpDrift_abs_le K hC) x
              rw [Real.coe_toNNReal _ hu.1.le]
              exact hu.2.trans hs)
      rw [he]
      have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
      simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg s.coe_nonneg] at hbound
      refine hbound.trans ?_
      rw [pow_succ]
      calc
        2 * (2 * C) * (1 / 2 : ℝ) ^ n * (s : ℝ) ≤
            2 * (2 * C) * (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) := by gcongr
        _ = _ := by ring
  ext x A hA
  let f : S → ℝ := A.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hf1 (y : S) : |f y| ≤ 1 := by by_cases h : y ∈ A <;> simp [f, h]
  have hzero : |(∫ y, f y ∂P t x) - (∫ y, f y ∂Q t x)| ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (2 * (1 : ℝ))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n ↦ bound n f hf 1 hf1 x t ht)
  have he : (∫ y, f y ∂P t x) = ∫ y, f y ∂Q t x :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  simp only [f, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem boundedDynkinSolution_semigroup_unique (K : Kernel S S) [IsMarkovKernel K]
    (P : ℝ≥0 → Kernel S S) [∀ t, IsMarkovKernel (P t)]
    (hP : BoundedDynkinSolution K P)
    (hadd : ∀ s t, P (s + t) = P t ∘ₖ P s) (t : ℝ≥0) :
    P t = poissonizedKernel K t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (t : ℝ))
  have hn0 : (n : ℝ≥0) ≠ 0 := by
    have : (0 : ℝ) < n := (mul_nonneg (by norm_num) t.coe_nonneg).trans_lt hn
    exact_mod_cast this.ne'
  let u : ℝ≥0 := t / n
  have hu : (u : ℝ) ≤ 1 / 4 := by
    rw [show (u : ℝ) = (t : ℝ) / n by simp [u], div_le_iff₀ (by exact_mod_cast pos_of_ne_zero hn0)]
    linarith
  have hsingle := boundedDynkinSolution_eq_small K P (poissonizedKernel K) hP
    (boundedDynkinSolution_poissonized K) u hu
  have hmultiple (k : ℕ) : P ((k : ℝ≥0) * u) = poissonizedKernel K ((k : ℝ≥0) * u) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact boundedDynkinSolution_eq_small K P (poissonizedKernel K) hP
        (boundedDynkinSolution_poissonized K) 0 (by norm_num)
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd, poissonizedKernel_add, hsingle, ih]
  have he : (n : ℝ≥0) * u = t := by dsimp [u]; rw [mul_comm, div_mul_cancel₀ _ hn0]
  simpa only [he] using hmultiple n

end Rhone.MarkovChain
