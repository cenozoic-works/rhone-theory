/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.PoissonKernelDynkin

/-! # Uniqueness of bounded forward equations for finite jump processes -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.Probability
open scoped NNReal Topology

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

def BoundedForwardEquation (K : Kernel S S) (M : ℝ≥0 → Measure S) : Prop :=
  ∀ (f : S → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ s (t : ℝ≥0),
    IntervalIntegrable (fun u : ℝ ↦ ∫ y, unitJumpDrift K f y ∂M (s + u.toNNReal)) volume 0 t ∧
      ((∫ y, f y ∂M (s + t)) - (∫ y, f y ∂M s) =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ y, unitJumpDrift K f y ∂M (s + u.toNNReal))

private theorem integral_subprob_abs_le (M : Measure S) [IsFiniteMeasure M]
    (hM : M Set.univ ≤ 1) {f : S → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C) :
    |∫ y, f y ∂M| ≤ C := by
  have h := (norm_integral_le_of_norm_le_const (μ := M)
    (Eventually.of_forall fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hC y)))
  rw [Real.norm_eq_abs] at h
  exact h.trans (by
    have h₁ : M.real Set.univ ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hM
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ hC0)

theorem boundedForwardEquation_eq_small (K : Kernel S S) [IsMarkovKernel K]
    (P Q : ℝ≥0 → Measure S) [∀ t, IsFiniteMeasure (P t)] [∀ t, IsFiniteMeasure (Q t)]
    (hP : BoundedForwardEquation K P) (hQ : BoundedForwardEquation K Q)
    (hPm : ∀ t, P t Set.univ ≤ 1) (hQm : ∀ t, Q t Set.univ ≤ 1)
    (a t : ℝ≥0) (hinit : P a = Q a) (ht : (t : ℝ) ≤ 1 / 4) :
    P (a + t) = Q (a + t) := by
  have bound (n : ℕ) (f : S → ℝ) (hf : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
      (hC : ∀ x, |f x| ≤ C) (s : ℝ≥0) (hs : (s : ℝ) ≤ 1 / 4) :
      |(∫ y, f y ∂P (a + s)) - (∫ y, f y ∂Q (a + s))| ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
    induction n generalizing f C s with
    | zero =>
      rw [pow_zero, mul_one]
      have hp := integral_subprob_abs_le (P (a + s)) (hPm _) hC0 hC
      have hq := integral_subprob_abs_le (Q (a + s)) (hQm _) hC0 hC
      exact (abs_sub _ _).trans (by linarith)
    | succ n ih =>
      obtain ⟨hiP, heP⟩ := hP f hf ⟨C, hC⟩ a s
      obtain ⟨hiQ, heQ⟩ := hQ f hf ⟨C, hC⟩ a s
      have he :
          (∫ y, f y ∂P (a + s)) - (∫ y, f y ∂Q (a + s)) =
            ∫ u in (0 : ℝ)..(s : ℝ),
              (∫ y, unitJumpDrift K f y ∂P (a + u.toNNReal)) -
                (∫ y, unitJumpDrift K f y ∂Q (a + u.toNNReal)) := by
        rw [intervalIntegral.integral_sub hiP hiQ]
        rw [hinit] at heP
        linarith
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (s : ℝ)) (C := 2 * (2 * C) * (1 / 2 : ℝ) ^ n) (f :=
          fun u : ℝ ↦ (∫ y, unitJumpDrift K f y ∂P (a + u.toNNReal)) -
            (∫ y, unitJumpDrift K f y ∂Q (a + u.toNNReal))) (fun u hu ↦ by
              rw [Set.uIoc_of_le s.coe_nonneg] at hu
              rw [Real.norm_eq_abs]
              apply ih _ (measurable_unitJumpDrift K hf) _ (by positivity) (unitJumpDrift_abs_le K hC)
              rw [Real.coe_toNNReal _ hu.1.le]
              exact hu.2.trans hs)
      rw [he]
      simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg s.coe_nonneg] at hbound
      refine hbound.trans ?_
      rw [pow_succ]
      calc
        2 * (2 * C) * (1 / 2 : ℝ) ^ n * (s : ℝ) ≤
            2 * (2 * C) * (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) := by gcongr
        _ = _ := by ring
  ext A hA
  let f : S → ℝ := A.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hf1 (y : S) : |f y| ≤ 1 := by by_cases h : y ∈ A <;> simp [f, h]
  have hzero : |(∫ y, f y ∂P (a + t)) - (∫ y, f y ∂Q (a + t))| ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (2 * (1 : ℝ))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n ↦ bound n f hf 1 zero_le_one hf1 t ht)
  have he : (∫ y, f y ∂P (a + t)) = ∫ y, f y ∂Q (a + t) :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  simp only [f, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem boundedForwardEquation_unique (K : Kernel S S) [IsMarkovKernel K]
    (P Q : ℝ≥0 → Measure S) [∀ t, IsFiniteMeasure (P t)] [∀ t, IsFiniteMeasure (Q t)]
    (hP : BoundedForwardEquation K P) (hQ : BoundedForwardEquation K Q)
    (hPm : ∀ t, P t Set.univ ≤ 1) (hQm : ∀ t, Q t Set.univ ≤ 1)
    (h0 : P 0 = Q 0) (t : ℝ≥0) : P t = Q t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (t : ℝ))
  have hn0 : (n : ℝ≥0) ≠ 0 := by
    have : (0 : ℝ) < n := (mul_nonneg (by norm_num) t.coe_nonneg).trans_lt hn
    exact_mod_cast this.ne'
  let u : ℝ≥0 := t / n
  have hu : (u : ℝ) ≤ 1 / 4 := by
    rw [show (u : ℝ) = (t : ℝ) / n by simp [u], div_le_iff₀ (by exact_mod_cast pos_of_ne_zero hn0)]
    linarith
  have he (k : ℕ) : P ((k : ℝ≥0) * u) = Q ((k : ℝ≥0) * u) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul] using h0
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact boundedForwardEquation_eq_small K P Q hP hQ hPm hQm ((k : ℝ≥0) * u) u ih hu
  have hn' : (n : ℝ≥0) * u = t := by dsimp [u]; rw [mul_comm, div_mul_cancel₀ _ hn0]
  simpa only [hn'] using he n

theorem measurable_poissonizedKernel_joint (K : Kernel S S) :
    Measurable (fun q : ℝ≥0 × S ↦ poissonizedKernel K q.1 q.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [poissonizedKernel_apply, Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hA,
    Measure.smul_apply, smul_eq_mul, poissonMeasure_singleton]
  apply Measurable.tsum
  intro n
  have h : Measurable (fun q : ℝ≥0 × S ↦
      ENNReal.ofReal (Real.exp (-(q.1 : ℝ)) * (q.1 : ℝ) ^ n / n.factorial)) := by fun_prop
  exact h.mul ((Kernel.measurable_coe (K ^ n) hA).comp measurable_snd)

private theorem integral_propagate (K : Kernel S S) [IsMarkovKernel K]
    (m : Measure S) [IsFiniteMeasure m] {f : S → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (∫ y, f y ∂(K ∘ₘ m)) = ∫ x, ∫ y, f y ∂K x ∂m := by
  have hi : Integrable f ((K ∘ₖ Kernel.const Unit m) ()) := by
    apply Integrable.of_bound hf.aestronglyMeasurable C
    exact Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hC y)
  simpa only [Kernel.comp_apply, Kernel.const_apply] using Kernel.integral_comp hi

set_option maxHeartbeats 600000 in
theorem boundedForwardEquation_poissonized (K : Kernel S S) [IsMarkovKernel K]
    (m : Measure S) [IsFiniteMeasure m] :
    BoundedForwardEquation K (fun t ↦ poissonizedKernel K t ∘ₘ m) := by
  intro f hf ⟨C, hC⟩ s t
  let m₀ := poissonizedKernel K s ∘ₘ m
  have hshift (u : ℝ≥0) : poissonizedKernel K (s + u) ∘ₘ m =
      poissonizedKernel K u ∘ₘ m₀ := by
    rw [poissonizedKernel_add, Measure.comp_assoc]
  let g (u : ℝ) (y : S) := ∫ z, unitJumpDrift K f z ∂poissonizedKernel K u.toNNReal y
  have hmeas : Measurable (Function.uncurry g) := by
    have ht : Measurable (fun q : ℝ × S ↦ (q.1.toNNReal, q.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
    have hL : Measurable (fun q : ℝ × S ↦ poissonizedKernel K q.1.toNNReal q.2) := by
      change Measurable ((fun q : ℝ≥0 × S ↦ poissonizedKernel K q.1 q.2) ∘
        (fun q : ℝ × S ↦ (q.1.toNNReal, q.2)))
      exact (measurable_poissonizedKernel_joint K).comp ht
    let L : Kernel (ℝ × S) S := ⟨fun q ↦ poissonizedKernel K q.1.toNNReal q.2, hL⟩
    let _ : IsMarkovKernel L := ⟨fun q ↦ inferInstanceAs
      (IsProbabilityMeasure (poissonizedKernel K q.1.toNNReal q.2))⟩
    exact ((measurable_unitJumpDrift K hf).stronglyMeasurable.integral_kernel (κ := L)).measurable
  have hg (u : ℝ) (y : S) : ‖g u y‖ ≤ 2 * C := by
    simpa only [g, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := poissonizedKernel K u.toNNReal y)
        (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (unitJumpDrift_abs_le K hC z))
  let I := Set.Ioc (0 : ℝ) (t : ℝ)
  let _ : IsFiniteMeasure m₀ := by unfold m₀; infer_instance
  have hi : Integrable (Function.uncurry g) ((volume.restrict I).prod m₀) := by
    exact Integrable.of_bound hmeas.aestronglyMeasurable (2 * C)
      (Eventually.of_forall fun q ↦ hg q.1 q.2)
  have hrepr (u : ℝ) :
      (∫ z, unitJumpDrift K f z ∂(poissonizedKernel K (s + u.toNNReal) ∘ₘ m)) =
        ∫ y, g u y ∂m₀ := by
    rw [hshift, integral_propagate _ _ (measurable_unitJumpDrift K hf) (unitJumpDrift_abs_le K hC)]
  refine ⟨?_, ?_⟩
  · simp_rw [hrepr]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    exact hi.integral_prod_left
  · simp_rw [hrepr]
    rw [hshift, integral_propagate _ _ hf hC]
    have hf₀ : Integrable f m₀ := Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hC y))
    have hint₀ : Integrable (fun y ↦ ∫ z, f z ∂poissonizedKernel K t y) m₀ := by
      apply Integrable.of_bound (hf.stronglyMeasurable.integral_kernel).aestronglyMeasurable C
      filter_upwards with y
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := poissonizedKernel K t y)
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hC z))
    rw [← integral_sub hint₀ hf₀]
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    calc
      _ = ∫ y, (∫ u in I, g u y) ∂m₀ := by
        apply integral_congr_ae
        filter_upwards with y
        exact (poissonizedKernel_dynkin K hf hC y t).trans
          (intervalIntegral.integral_of_le t.coe_nonneg)
      _ = _ := (integral_integral_swap hi).symm

end Rhone.MarkovChain
