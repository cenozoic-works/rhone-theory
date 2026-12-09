/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.Cox
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Local asymptotic normality of replicated observed-exposure Cox counts -/

@[expose] public section

namespace Rhone.Probability.Fisher

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def coxQuadraticCoefficient (h : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.exp (h / Real.sqrt n) - 1 - h / Real.sqrt n)

theorem tendsto_coxQuadraticCoefficient (h : ℝ) :
    Tendsto (coxQuadraticCoefficient h) atTop (𝓝 (h ^ 2 / 2)) := by
  have ht : Tendsto (fun n : ℕ => h / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using!
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul h
  have hTaylor : (fun u : ℝ => Real.exp u - (1 + u + u ^ 2 / 2)) =o[𝓝 0]
      (fun u => u ^ 2) := by
    convert Real.exp_sub_sum_range_succ_isLittleO_pow 2 using 1
    ext u
    norm_num [Finset.sum_range_succ]
  have hr := hTaylor.tendsto_div_nhds_zero.comp ht
  have hl : Tendsto (fun n : ℕ =>
      h ^ 2 * ((Real.exp (h / Real.sqrt n) -
        (1 + h / Real.sqrt n + (h / Real.sqrt n) ^ 2 / 2)) /
          (h / Real.sqrt n) ^ 2) + h ^ 2 / 2) atTop (𝓝 (h ^ 2 / 2)) := by
    simpa only [mul_zero, zero_add, Function.comp_def] using!
      (hr.const_mul (h ^ 2)).add_const (h ^ 2 / 2)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  by_cases hh : h = 0
  · simp [hh, coxQuadraticCoefficient]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hs : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
    have hu : h / Real.sqrt (n : ℝ) ≠ 0 := div_ne_zero hh hs
    have hnu : (n : ℝ) * (h / Real.sqrt n) ^ 2 = h ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hn']
    unfold coxQuadraticCoefficient
    calc
      h ^ 2 * ((Real.exp (h / Real.sqrt n) -
          (1 + h / Real.sqrt n + (h / Real.sqrt n) ^ 2 / 2)) /
            (h / Real.sqrt n) ^ 2) + h ^ 2 / 2 =
          ((n : ℝ) * (h / Real.sqrt n) ^ 2) *
            ((Real.exp (h / Real.sqrt n) -
              (1 + h / Real.sqrt n + (h / Real.sqrt n) ^ 2 / 2)) /
                (h / Real.sqrt n) ^ 2) + ((n : ℝ) * (h / Real.sqrt n) ^ 2) / 2 := by rw [hnu]
      _ = (n : ℝ) * (Real.exp (h / Real.sqrt n) - 1 - h / Real.sqrt n) := by
        field_simp [hu]
        ring

noncomputable def coxCentralSequence (Z : ℕ → Ω → ℝ≥0 × ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, coxScore (Z k ω)

noncomputable def coxLocalLogRatio (Z : ℕ → Ω → ℝ≥0 × ℕ) (n : ℕ) (h : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, coxLogRatio (h / Real.sqrt n) (Z k ω)

structure HasScalarLAN (P : Measure Ω) [IsProbabilityMeasure P] (logRatio : ℕ → ℝ → Ω → ℝ)
    (central : ℕ → Ω → ℝ) (information : ℝ) : Prop where
  information_pos : 0 < information
  central_limit : TendstoInDistribution central atTop (id : ℝ → ℝ)
    (fun _ => P) (gaussianReal 0 information.toNNReal)
  remainder : ∀ h, TendstoInMeasure P
    (fun n ω => logRatio n h ω - h * central n ω + h ^ 2 / 2 * information)
    atTop (fun _ => 0)

theorem cox_replicates_lan (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ)
    (hI : 0 < coxInformation ρ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ≥0 × ℕ) (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (coxCountLaw ρ 0) P) :
    HasScalarLAN P (coxLocalLogRatio Z) (coxCentralSequence Z) (coxInformation ρ) := by
  have hms : Measurable coxScore := by unfold coxScore; fun_prop
  have hma : Measurable (fun z : ℝ≥0 × ℕ => (z.1 : ℝ)) := by fun_prop
  have hi : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k =>
    ⟨(hZ k).aemeasurable, (hZ 0).aemeasurable, (hZ k).map_eq.trans (hZ 0).map_eq.symm⟩
  let X : ℕ → Ω → ℝ := fun k ω => coxScore (Z k ω)
  let A : ℕ → Ω → ℝ := fun k ω => ((Z k ω).1 : ℝ)
  have hXi : ∀ k, IdentDistrib (X k) (X 0) P P := fun k => (hi k).comp hms
  have hAi : ∀ k, IdentDistrib (A k) (A 0) P P := fun k => (hi k).comp hma
  have hXmem : MemLp (X 0) 2 P := (hZ 0).memLp_comp (memLp_coxScore ρ hρ)
  have hXmean : (∫ ω, X 0 ω ∂P) = 0 := by
    calc
      _ = ∫ z, coxScore z ∂coxCountLaw ρ 0 := (hZ 0).integral_comp hms.aestronglyMeasurable
      _ = 0 := integral_coxScore ρ hρ
  have hXsq : (∫ ω, X 0 ω ^ 2 ∂P) = coxInformation ρ := by
    calc
      _ = ∫ z, coxScore z ^ 2 ∂coxCountLaw ρ 0 :=
        (hZ 0).integral_comp (hms.pow_const 2).aestronglyMeasurable
      _ = coxInformation ρ := integral_coxScore_sq ρ hρ
  have hvar : Var[X 0; P] = coxInformation ρ := by
    rw [variance_eq_integral (hXi 0).aemeasurable_fst, hXmean]
    simpa only [sub_zero] using hXsq
  refine ⟨hI, ?_, ?_⟩
  · have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[X 0; P]).toNNReal)
        (gaussianReal 0 (coxInformation ρ).toNNReal) := by
      rw [hvar]
      exact HasLaw.id
    have hc := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hXmem
      (hind.comp (fun _ => coxScore) (fun _ => hms)) hXi
    simpa only [hXmean, mul_zero, sub_zero, coxCentralSequence, X] using! hc
  · intro h
    have hAint : Integrable (A 0) P := (hZ 0).integrable_comp (integrable_coxExposure ρ hρ)
    have hAmean : (∫ ω, A 0 ω ∂P) = coxInformation ρ := by
      calc
        _ = ∫ z, (z.1 : ℝ) ∂coxCountLaw ρ 0 := (hZ 0).integral_comp hma.aestronglyMeasurable
        _ = coxInformation ρ := integral_coxExposure ρ hρ
    have hLLN := strong_law_ae_real A hAint
      (fun i j hij => (hind.comp (fun _ z => (z.1 : ℝ)) (fun _ => hma)).indepFun hij) hAi
    rw [hAmean] at hLLN
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      have hmZ : ∀ k, AEMeasurable (Z k) P := fun k => (hZ k).aemeasurable
      unfold coxLocalLogRatio coxCentralSequence coxLogRatio coxScore
      fun_prop
    · filter_upwards [hLLN] with ω hω
      have hl : Tendsto (fun n => -coxQuadraticCoefficient h n *
          ((∑ k ∈ Finset.range n, A k ω) / n) + h ^ 2 / 2 * coxInformation ρ)
          atTop (𝓝 0) := by
        convert (((tendsto_coxQuadraticCoefficient h).mul hω).neg.add_const
          (h ^ 2 / 2 * coxInformation ρ)) using 1
        · ext n
          ring
        · congr 1
          ring
      apply hl.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      unfold coxLocalLogRatio coxCentralSequence coxQuadraticCoefficient coxLogRatio coxScore
      simp only [A, Finset.sum_sub_distrib, ← Finset.mul_sum]
      field_simp [hn']
      ring
end Rhone.Probability.Fisher
