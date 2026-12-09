/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.CoxLAN
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Bounded local-parameter sequences for replicated Cox counts -/

@[expose] public section
namespace Rhone.Probability.Fisher
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

theorem tendsto_coxQuadraticCoefficient_bounded
    (h : ℕ → ℝ) (hbound : ∃ C : ℝ, ∀ n, |h n| ≤ C) :
    Tendsto (fun n => coxQuadraticCoefficient (h n) n - (h n) ^ 2 / 2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbound
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ h) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hC n)
  have hb2 : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => (h n) ^ 2) :=
    isBoundedUnder_of_eventually_le (a := C ^ 2) (Eventually.of_forall fun n => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg (h n)) (hC n) 2)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n => h n / Real.sqrt n) atTop (𝓝 0) := by
    have hprod := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hinv hb
    rw [Pi.smul_def'] at hprod
    simpa only [smul_eq_mul, mul_comm, div_eq_mul_inv] using hprod
  have hTaylor : (fun u : ℝ => Real.exp u - (1 + u + u ^ 2 / 2)) =o[𝓝 0]
      (fun u => u ^ 2) := by
    convert Real.exp_sub_sum_range_succ_isLittleO_pow 2 using 1
    ext u
    norm_num [Finset.sum_range_succ]
  have hr := hTaylor.tendsto_div_nhds_zero.comp ht
  have he : Tendsto (fun n => (h n) ^ 2 *
      ((Real.exp (h n / Real.sqrt n) -
        (1 + h n / Real.sqrt n + (h n / Real.sqrt n) ^ 2 / 2)) /
          (h n / Real.sqrt n) ^ 2)) atTop (𝓝 0) := by
    have hprod := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hr hb2
    rw [Pi.smul_def'] at hprod
    simpa only [smul_eq_mul, mul_comm, Function.comp_def] using hprod
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  by_cases hh : h n = 0
  · simp [hh, coxQuadraticCoefficient]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hs : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
    have hu : h n / Real.sqrt (n : ℝ) ≠ 0 := div_ne_zero hh hs
    have hnu : (n : ℝ) * (h n / Real.sqrt n) ^ 2 = (h n) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hn']
    unfold coxQuadraticCoefficient
    calc
      (h n) ^ 2 * ((Real.exp (h n / Real.sqrt n) -
          (1 + h n / Real.sqrt n + (h n / Real.sqrt n) ^ 2 / 2)) /
            (h n / Real.sqrt n) ^ 2) =
          ((n : ℝ) * (h n / Real.sqrt n) ^ 2) *
            ((Real.exp (h n / Real.sqrt n) -
              (1 + h n / Real.sqrt n + (h n / Real.sqrt n) ^ 2 / 2)) /
                (h n / Real.sqrt n) ^ 2) := by rw [hnu]
      _ = (n : ℝ) * (Real.exp (h n / Real.sqrt n) -
          (1 + h n / Real.sqrt n + (h n / Real.sqrt n) ^ 2 / 2)) := by
        field_simp [hu]
      _ = (n : ℝ) * (Real.exp (h n / Real.sqrt n) - 1 - h n / Real.sqrt n) -
          (h n) ^ 2 / 2 := by rw [← hnu]; ring

theorem cox_replicates_lan_sequential (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ)
    (hI : 0 < coxInformation ρ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ≥0 × ℕ) (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (coxCountLaw ρ 0) P)
    (h : ℕ → ℝ) (hbound : ∃ C : ℝ, ∀ n, |h n| ≤ C) :
    TendstoInMeasure P
      (fun n ω => coxLocalLogRatio Z n (h n) ω -
        h n * coxCentralSequence Z n ω + (h n) ^ 2 / 2 * coxInformation ρ)
      atTop (fun _ => 0) := by
  have _hI_nonneg : 0 ≤ coxInformation ρ := hI.le
  have hma : Measurable (fun z : ℝ≥0 × ℕ => (z.1 : ℝ)) := by fun_prop
  have hi : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k =>
    ⟨(hZ k).aemeasurable, (hZ 0).aemeasurable, (hZ k).map_eq.trans (hZ 0).map_eq.symm⟩
  let A : ℕ → Ω → ℝ := fun k ω => ((Z k ω).1 : ℝ)
  have hAi : ∀ k, IdentDistrib (A k) (A 0) P P := fun k => (hi k).comp hma
  have hAint : Integrable (A 0) P := (hZ 0).integrable_comp (integrable_coxExposure ρ hρ)
  have hAmean : (∫ ω, A 0 ω ∂P) = coxInformation ρ := by
    calc
      _ = ∫ z, (z.1 : ℝ) ∂coxCountLaw ρ 0 := (hZ 0).integral_comp hma.aestronglyMeasurable
      _ = coxInformation ρ := integral_coxExposure ρ hρ
  have hLLN := strong_law_ae_real A hAint
    (fun i j hij => (hind.comp (fun _ z => (z.1 : ℝ)) (fun _ => hma)).indepFun hij) hAi
  rw [hAmean] at hLLN
  have hbQ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => (h n) ^ 2 / 2) := by
    obtain ⟨C, hC⟩ := hbound
    apply isBoundedUnder_of_eventually_le (a := C ^ 2 / 2)
    apply Eventually.of_forall
    intro n
    have hsq : |h n| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC n) 2
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using div_le_div_of_nonneg_right hsq
        (by norm_num : (0 : ℝ) ≤ 2)
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    have hmZ : ∀ k, AEMeasurable (Z k) P := fun k => (hZ k).aemeasurable
    unfold coxLocalLogRatio coxCentralSequence coxLogRatio coxScore
    fun_prop
  · filter_upwards [hLLN] with ω hω
    have hfirst : Tendsto (fun n =>
        (coxQuadraticCoefficient (h n) n - (h n) ^ 2 / 2) *
          ((∑ k ∈ Finset.range n, A k ω) / n)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_coxQuadraticCoefficient_bounded h hbound).mul hω
    have hdiff : Tendsto (fun n =>
        ((∑ k ∈ Finset.range n, A k ω) / n) - coxInformation ρ) atTop (𝓝 0) := by
      simpa only [sub_self] using hω.sub_const (coxInformation ρ)
    have hsecond : Tendsto (fun n => (h n) ^ 2 / 2 *
        (((∑ k ∈ Finset.range n, A k ω) / n) - coxInformation ρ)) atTop (𝓝 0) := by
      have hprod := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hdiff hbQ
      rw [Pi.smul_def'] at hprod
      simpa only [smul_eq_mul, mul_comm] using hprod
    have hl := hfirst.neg.sub hsecond
    simp only [neg_zero, sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold coxLocalLogRatio coxCentralSequence coxQuadraticCoefficient coxLogRatio coxScore
    simp only [A, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hn']
    ring

end Rhone.Probability.Fisher
