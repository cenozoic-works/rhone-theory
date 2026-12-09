/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/IntegrationHelpers.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Probability.IntegrationHelpers.integral_pushforward_id <- Exchangeability.Probability.IntegrationHelpers.integral_pushforward_id, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/IntegrationHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.IntegrationHelpers.abs_integral_mul_le_L2 <- Exchangeability.Probability.IntegrationHelpers.abs_integral_mul_le_L2, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/IntegrationHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.IntegrationHelpers.eLpNorm_one_eq_integral_abs <- Exchangeability.Probability.IntegrationHelpers.eLpNorm_one_eq_integral_abs, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/IntegrationHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.IntegrationHelpers.L2_tendsto_implies_L1_tendsto_of_bounded <- Exchangeability.Probability.IntegrationHelpers.L2_tendsto_implies_L1_tendsto_of_bounded, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/IntegrationHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.IntegrationHelpers.integral_pushforward_sq_diff <- Exchangeability.Probability.IntegrationHelpers.integral_pushforward_sq_diff, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/IntegrationHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.IntegrationHelpers.lintegral_fatou_ofReal_norm <- Exchangeability.Probability.IntegrationHelpers.lintegral_fatou_ofReal_norm [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/IntegrationHelpers.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean”.
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.Basic
/-! # Imported exchangeability: Probability / IntegrationHelpers -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
namespace Exchangeability.Probability.IntegrationHelpers
open _root_.MeasureTheory _root_.Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω] in
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean:
abs_integral_mul_le_L2”. -/
lemma abs_integral_mul_le_L2
    [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ|
      ≤ (∫ ω, (f ω) ^ 2 ∂μ) ^ (1/2 : ℝ) * (∫ ω, (g ω) ^ 2 ∂μ) ^ (1/2 : ℝ) := by
  have hf_abs : MemLp (fun ω => |f ω|) (ENNReal.ofReal 2) μ := by
    have he : (fun ω => |f ω|) = |f| := by funext ω; rfl
    rw [he, ENNReal.ofReal_ofNat]
    exact hf.abs
  have hg_abs : MemLp (fun ω => |g ω|) (ENNReal.ofReal 2) μ := by
    have he : (fun ω => |g ω|) = |g| := by funext ω; rfl
    rw [he, ENNReal.ofReal_ofNat]
    exact hg.abs
  have h_conj : (2 : ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  calc |∫ ω, f ω * g ω ∂μ|
      ≤ ∫ ω, |f ω * g ω| ∂μ := by
        have : |∫ ω, f ω * g ω ∂μ| = ‖∫ ω, f ω * g ω ∂μ‖ := Real.norm_eq_abs _
        rw [this]; exact norm_integral_le_integral_norm _
    _ = ∫ ω, |f ω| * |g ω| ∂μ := by
        congr 1 with ω; exact abs_mul (f ω) (g ω)
    _ ≤ (∫ ω, |f ω| ^ 2 ∂μ) ^ (1/2 : ℝ) * (∫ ω, |g ω| ^ 2 ∂μ) ^ (1/2 : ℝ) := by
        convert integral_mul_le_Lp_mul_Lq_of_nonneg h_conj ?_ ?_ hf_abs hg_abs using 2 <;> norm_num
        · apply ae_of_all; intro; positivity
        · apply ae_of_all; intro; positivity
    _ = (∫ ω, (f ω) ^ 2 ∂μ) ^ (1/2 : ℝ) * (∫ ω, (g ω) ^ 2 ∂μ) ^ (1/2 : ℝ) := by
        simp only [sq_abs]
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean:
eLpNorm_one_eq_integral_abs”. -/
lemma eLpNorm_one_eq_integral_abs
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ ω, |f ω| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, ←
      ofReal_integral_norm_eq_lintegral_enorm hf]
  congr 1
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean:
L2_tendsto_implies_L1_tendsto_of_bounded”. -/
lemma L2_tendsto_implies_L1_tendsto_of_bounded
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf_meas : ∀ n, Measurable (f n))
    (hf_bdd : ∃ M, ∀ n ω, |f n ω| ≤ M)
    (hg_memLp : MemLp g 2 μ)
    (hL2 : Tendsto (fun n => ∫ ω, (f n ω - g ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0) := by
  have hL2_sqrt : Tendsto (fun n => (∫ ω, (f n ω - g ω) ^ 2 ∂μ) ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    have : (0 : ℝ) ^ (1/2 : ℝ) = 0 := by norm_num
    rw [← this]
    exact Tendsto.rpow hL2 tendsto_const_nhds (Or.inr (by norm_num : 0 < (1/2 : ℝ)))
  have hbound : ∀ n, ∫ ω, |f n ω - g ω| ∂μ ≤ (∫ ω, (f n ω - g ω) ^ 2 ∂μ) ^ (1/2 : ℝ) := by
    intro n
    have h_memLp : MemLp (fun ω => f n ω - g ω) 2 μ := by
      obtain ⟨M, hM⟩ := hf_bdd
      have hf_memLp : MemLp (f n) 2 μ := by
        apply MemLp.of_bound (hf_meas n).aestronglyMeasurable M
        exact ae_of_all μ (fun ω => (Real.norm_eq_abs _).le.trans (hM n ω))
      exact hf_memLp.sub hg_memLp
    have one_memLp : MemLp (fun ω => (1 : ℝ)) 2 μ := by
      refine memLp_const 1
    have h_abs_memLp : MemLp (fun ω => |f n ω - g ω|) 2 μ := by
      have he : (fun ω => |f n ω - g ω|) = |fun ω => f n ω - g ω| := by funext ω; rfl
      rw [he]
      exact h_memLp.abs
    have cs_abs := abs_integral_mul_le_L2 h_abs_memLp one_memLp
    calc ∫ ω, |f n ω - g ω| ∂μ
        = ∫ ω, |f n ω - g ω| * 1 ∂μ := by simp only [mul_one]
      _ = |∫ ω, |f n ω - g ω| * 1 ∂μ| := by
          symm; exact abs_of_nonneg (integral_nonneg (fun ω => by positivity))
      _ ≤ (∫ ω, (|f n ω - g ω|) ^ 2 ∂μ) ^ (1/2 : ℝ) * (∫ ω, (1 : ℝ) ^ 2 ∂μ) ^ (1/2 : ℝ) := cs_abs
      _ = (∫ ω, (f n ω - g ω) ^ 2 ∂μ) ^ (1/2 : ℝ) * (∫ ω, (1 : ℝ) ^ 2 ∂μ) ^ (1/2 : ℝ) := by
          congr 1
          apply congr_arg (· ^ (1/2 : ℝ))
          apply integral_congr_ae
          filter_upwards with ω
          exact sq_abs _
      _ = (∫ ω, (f n ω - g ω) ^ 2 ∂μ) ^ (1/2 : ℝ) * 1 := by
          congr 2
          have : ∫ ω, (1 : ℝ) ^ 2 ∂μ = 1 := by
            simp only [one_pow, integral_const, smul_eq_mul, mul_one]
            rw [Measure.real]
            simp [measure_univ]
          rw [this]
          norm_num
      _ = (∫ ω, (f n ω - g ω) ^ 2 ∂μ) ^ (1/2 : ℝ) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2_sqrt ?_ ?_
  · exact Filter.Eventually.of_forall fun n => integral_nonneg (fun ω => abs_nonneg _)
  · exact Filter.Eventually.of_forall hbound
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean:
integral_pushforward_id”. -/
lemma integral_pushforward_id
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) :
    ∫ x, x ∂(Measure.map f μ) = ∫ ω, f ω ∂μ :=
  integral_map hf.aemeasurable aestronglyMeasurable_id
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean:
integral_pushforward_sq_diff”. -/
lemma integral_pushforward_sq_diff
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂(Measure.map f μ) = ∫ ω, (f ω - c) ^ 2 ∂μ := by
  rw [integral_map hf.aemeasurable]
  exact (continuous_id.sub continuous_const).pow 2 |>.aestronglyMeasurable
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/IntegrationHelpers.lean:
lintegral_fatou_ofReal_norm”. -/
lemma lintegral_fatou_ofReal_norm
  {α β : Type*} [MeasurableSpace α] {μ : Measure α}
  [MeasurableSpace β] [NormedAddCommGroup β] [BorelSpace β]
  {u : ℕ → α → β} {g : α → β}
  (hae : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (nhds (g x)))
  (hu_meas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal ‖u n x‖) μ)
  (_hg_meas : AEMeasurable (fun x => ENNReal.ofReal ‖g x‖) μ) :
  ∫⁻ x, ENNReal.ofReal ‖g x‖ ∂μ
    ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ‖u n x‖ ∂μ) atTop := by
  have hae_ofReal :
      ∀ᵐ x ∂μ,
        Tendsto (fun n => ENNReal.ofReal ‖u n x‖) atTop
                (nhds (ENNReal.ofReal ‖g x‖)) :=
    hae.mono (fun x hx =>
      ((ENNReal.continuous_ofReal.comp continuous_norm).tendsto _).comp hx)
  calc ∫⁻ x, ENNReal.ofReal ‖g x‖ ∂μ
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal ‖u n x‖) atTop ∂μ :=
          lintegral_congr_ae (hae_ofReal.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ‖u n x‖ ∂μ) atTop :=
          lintegral_liminf_le' hu_meas
end Exchangeability.Probability.IntegrationHelpers
end
end Rhone.Coalescent.External
