/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/Martingale/Crossings/Bounds.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Probability.upcrossings_bdd_uniform <- Exchangeability.Probability.upcrossings_bdd_uniform [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Bounds.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/Martingale/Crossings/Bounds.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Rhone.External.Exchangeability.Probability.Martingale.Reverse
public import Rhone.External.Exchangeability.Probability.Martingale.Crossings.Pathwise
/-! # Imported exchangeability: Probability / Martingale / Crossings / Bounds -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.Filter _root_.MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
open scoped _root_.MeasureTheory ProbabilityTheory Topology
open _root_.MeasureTheory _root_.Filter _root_.Set Function
namespace Exchangeability.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {𝔽 : ℕ → MeasurableSpace Ω}
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Bounds.lean: upcrossings_bdd_uniform”. -/
lemma upcrossings_bdd_uniform
    [IsProbabilityMeasure μ]
    (h_antitone : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω))
    (f : Ω → ℝ) (hf : Integrable f μ) (a b : ℝ) (hab : a < b) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ N,
      ∫⁻ ω, (upcrossings (↑a) (↑b) (fun n => revCEFinite (μ := μ) f 𝔽 N n) ω) ∂μ ≤ C := by
  have hL1_bdd : ∀ N n, eLpNorm (revCEFinite (μ := μ) f 𝔽 N n) 1 μ ≤ eLpNorm f 1 μ := by
    intro N n
    exact eLpNorm_condExp_le_eLpNorm f le_rfl
  have h_submart : ∀ N, Submartingale (fun n => revCEFinite (μ := μ) f 𝔽 N n)
                                       (revFiltration 𝔽 h_antitone h_le N) μ :=
    fun N => (revCEFinite_martingale (μ := μ) h_antitone h_le f hf N).submartingale
  have h_bound : ∀ N M, ∫⁻ ω, ENNReal.ofReal ((revCEFinite (μ := μ) f 𝔽 N M ω - a)⁺) ∂μ
                         ≤ ENNReal.ofReal (eLpNorm f 1 μ).toReal + ENNReal.ofReal |a| := by
    intro N M
    calc ∫⁻ ω, ENNReal.ofReal ((revCEFinite (μ := μ) f 𝔽 N M ω - a)⁺) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (|revCEFinite (μ := μ) f 𝔽 N M ω| + |a|) ∂μ := by
            apply lintegral_mono
            intro ω
            apply ENNReal.ofReal_le_ofReal
            calc (revCEFinite (μ := μ) f 𝔽 N M ω - a)⁺
                = max (revCEFinite (μ := μ) f 𝔽 N M ω - a) 0 := rfl
              _ ≤ |revCEFinite (μ := μ) f 𝔽 N M ω - a| := by
                    simp only [le_abs_self, max_le_iff, abs_nonneg, and_self]
              _ ≤ |revCEFinite (μ := μ) f 𝔽 N M ω| + |a| := abs_sub _ _
      _ = ∫⁻ ω, (ENNReal.ofReal |revCEFinite (μ := μ) f 𝔽 N M ω| + ENNReal.ofReal |a|) ∂μ := by
            simp [ENNReal.ofReal_add]
      _ = ∫⁻ ω, ENNReal.ofReal |revCEFinite (μ := μ) f 𝔽 N M ω| ∂μ + ENNReal.ofReal |a| := by
            simp [lintegral_add_right, lintegral_const, IsProbabilityMeasure.measure_univ]
      _ ≤ ENNReal.ofReal (eLpNorm f 1 μ).toReal + ENNReal.ofReal |a| := by
            gcongr
            have : ∫⁻ ω, ENNReal.ofReal |revCEFinite (μ := μ) f 𝔽 N M ω| ∂μ =
                   eLpNorm (revCEFinite (μ := μ) f 𝔽 N M) 1 μ := by
              rw [eLpNorm_one_eq_lintegral_enorm
                (show AEStronglyMeasurable (revCEFinite (μ := μ) f 𝔽 N M) μ from
                  integrable_condExp.aestronglyMeasurable)]
              congr 1; ext ω
              exact (Real.enorm_eq_ofReal_abs _).symm
            rw [this]
            calc eLpNorm (revCEFinite (μ := μ) f 𝔽 N M) 1 μ
                ≤ eLpNorm f 1 μ := hL1_bdd N M
              _ = ENNReal.ofReal (eLpNorm f 1 μ).toReal := by
                    rw [ENNReal.ofReal_toReal]
                    exact (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top
  set C := (ENNReal.ofReal (eLpNorm f 1 μ).toReal + ENNReal.ofReal |a|) / ENNReal.ofReal (b - a)
  have hC_finite : C < ⊤ := by
    refine ENNReal.div_lt_top ?h1 ?h2
    · refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.ofReal_lt_top⟩ |>.ne
      rw [ENNReal.ofReal_toReal]
      · exact (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top
      · exact (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top
    · exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  refine ⟨C, hC_finite, fun N => ?_⟩
  have key := (h_submart N).mul_lintegral_upcrossings_le_lintegral_pos_part a b
  have sup_bdd : ⨆ M, ∫⁻ ω, ENNReal.ofReal ((revCEFinite (μ := μ) f 𝔽 N M ω - a)⁺) ∂μ
                  ≤ ENNReal.ofReal (eLpNorm f 1 μ).toReal + ENNReal.ofReal |a| := by
    apply iSup_le
    intro M
    exact h_bound N M
  have step1 : (∫⁻ ω, upcrossings (↑a) (↑b) (fun n => revCEFinite (μ := μ) f 𝔽 N n) ω ∂μ) *
      ENNReal.ofReal (b - a)
                ≤ ⨆ M, ∫⁻ ω, ENNReal.ofReal ((revCEFinite (μ := μ) f 𝔽 N M ω - a)⁺) ∂μ := by
    rw [mul_comm]; exact key
  calc ∫⁻ ω, upcrossings (↑a) (↑b) (fun n => revCEFinite (μ := μ) f 𝔽 N n) ω ∂μ
      ≤ (⨆ M, ∫⁻ ω, ENNReal.ofReal ((revCEFinite (μ := μ) f 𝔽 N M ω - a)⁺) ∂μ) / ENNReal.ofReal
          (b - a) := by
          refine (ENNReal.le_div_iff_mul_le ?_ ?_).2 step1
          · left; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
          · left; exact ENNReal.ofReal_ne_top
    _ ≤ (ENNReal.ofReal (eLpNorm f 1 μ).toReal + ENNReal.ofReal |a|) / ENNReal.ofReal (b - a) := by
          gcongr
    _ = C := rfl
end Exchangeability.Probability
end
end Rhone.Coalescent.External
