/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/TripleLawDropInfo/DropInfo.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.condExp_indicator_eq_of_law_eq_of_comap_le <- condExp_indicator_eq_of_law_eq_of_comap_le [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TripleLawDropInfo/DropInfo.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/TripleLawDropInfo/DropInfo.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Rhone.External.Exchangeability.Probability.TripleLawDropInfo.PairLawHelpers
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
/-! # Imported exchangeability: Probability / TripleLawDropInfo / DropInfo -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory MeasurableSpace
open scoped ENNReal
variable {Ω α γ : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/TripleLawDropInfo/DropInfo.lean:
condExp_indicator_eq_of_law_eq_of_comap_le”. -/
lemma condExp_indicator_eq_of_law_eq_of_comap_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω => (X ω, W ω)) μ
           = Measure.map (fun ω => (X ω, W' ω)) μ)
    (h_le : MeasurableSpace.comap W inferInstance ≤ MeasurableSpace.comap W' inferInstance)
    {A : Set α} (hA : MeasurableSet A) :
    μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W' inferInstance]
      =ᵐ[μ]
    μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance] := by
  classical
  have h_sq_eq_raw : ∫ ω, (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap
      W inferInstance]) ω
                        * (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap
                            W inferInstance]) ω ∂μ
                   = ∫ ω, (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap
                       W' inferInstance]) ω
                        * (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap
                            W' inferInstance]) ω ∂μ :=
    integral_sq_condExp_eq_of_pair_law X W W' hX hW hW' h_law hA
  have hρ_eq : Measure.map W μ = Measure.map W' μ :=
    marginal_law_eq_of_pair_law X W W' hX hW hW' h_law
  let ρ : Measure γ := @Measure.map Ω γ _ _ W μ
  have hρ_def : ρ = Measure.map W μ := rfl
  have hρ'_eq : ρ = Measure.map W' μ := hρ_eq
  let φ : Ω → ℝ := Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ))
  let mW : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
  let mW' : MeasurableSpace Ω := MeasurableSpace.comap W' inferInstance
  have hmW_le : mW ≤ _ := measurable_iff_comap_le.mp hW
  have hmW'_le : mW' ≤ _ := measurable_iff_comap_le.mp hW'
  let hσW : SigmaFinite (μ.trim hmW_le) :=
    (inferInstance : IsFiniteMeasure (μ.trim hmW_le)).toSigmaFinite
  let hσW' : SigmaFinite (μ.trim hmW'_le) :=
    (inferInstance : IsFiniteMeasure (μ.trim hmW'_le)).toSigmaFinite
  have hφ_int : Integrable φ μ := Integrable.indicator (integrable_const 1) (hX hA)
  set μ₁ := μ[φ | mW] with hμ₁_def
  set μ₂ := μ[φ | mW'] with hμ₂_def
  have h_tower : μ[μ₂ | mW] =ᵐ[μ] μ₁ := condExp_condExp_of_le h_le hmW'_le
  have hφ_bdd : ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1 := fun ω => by
    change 0 ≤ (Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ))) ω ∧
         (Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ))) ω ≤ 1
    simp only [Set.indicator_apply]
    split_ifs <;> constructor <;> linarith
  have hμ₁_bdd : ∀ᵐ ω ∂μ, 0 ≤ μ₁ ω ∧ μ₁ ω ≤ 1 := by
    classical
    have h1 : ∀ᵐ ω ∂μ, 0 ≤ μ₁ ω :=
      condExp_nonneg (ae_of_all μ (fun ω => (hφ_bdd ω).1))
    have h2 : ∀ᵐ ω ∂μ, μ₁ ω ≤ 1 := by
      classical
      have hc : μ[(fun _ => (1 : ℝ))|mW] = fun _ => 1 := condExp_const hmW_le (1 : ℝ)
      have hmono := condExp_mono (m := mW) hφ_int (integrable_const 1)
          (ae_of_all μ (fun ω => (hφ_bdd ω).2))
      filter_upwards [hmono] with ω h1
      calc μ₁ ω ≤ μ[(fun _ => (1 : ℝ))|mW] ω := h1
        _ = 1 := congrFun hc ω
    filter_upwards [h1, h2] with ω h1 h2
    exact ⟨h1, h2⟩
  have hμ₂_bdd : ∀ᵐ ω ∂μ, 0 ≤ μ₂ ω ∧ μ₂ ω ≤ 1 := by
    classical
    have h1 : ∀ᵐ ω ∂μ, 0 ≤ μ₂ ω :=
      condExp_nonneg (ae_of_all μ (fun ω => (hφ_bdd ω).1))
    have h2 : ∀ᵐ ω ∂μ, μ₂ ω ≤ 1 := by
      classical
      have hc : μ[(fun _ => (1 : ℝ))|mW'] = fun _ => 1 := condExp_const hmW'_le (1 : ℝ)
      have hmono := condExp_mono (m := mW') hφ_int (integrable_const 1)
          (ae_of_all μ (fun ω => (hφ_bdd ω).2))
      filter_upwards [hmono] with ω h1
      calc μ₂ ω ≤ μ[(fun _ => (1 : ℝ))|mW'] ω := h1
        _ = 1 := congrFun hc ω
    filter_upwards [h1, h2] with ω h1 h2
    exact ⟨h1, h2⟩
  have hμ₁_int : Integrable μ₁ μ := integrable_condExp
  have hμ₂_int : Integrable μ₂ μ := integrable_condExp
  have hμ₁_bound : ∀ᵐ ω ∂μ, ‖μ₁ ω‖ ≤ 1 := by
    classical
    filter_upwards [hμ₁_bdd] with ω ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hμ₂_bound : ∀ᵐ ω ∂μ, ‖μ₂ ω‖ ≤ 1 := by
    classical
    filter_upwards [hμ₂_bdd] with ω ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hμ₁sq_int : Integrable (fun ω => μ₁ ω * μ₁ ω) μ :=
    Integrable.bdd_mul hμ₁_int hμ₁_int.aestronglyMeasurable hμ₁_bound
  have hμ₂sq_int : Integrable (fun ω => μ₂ ω * μ₂ ω) μ :=
    Integrable.bdd_mul hμ₂_int hμ₂_int.aestronglyMeasurable hμ₂_bound
  have hμ₂μ₁_int : Integrable (fun ω => μ₂ ω * μ₁ ω) μ :=
    Integrable.bdd_mul hμ₁_int hμ₂_int.aestronglyMeasurable hμ₂_bound
  have h_cross : ∫ ω, μ₂ ω * μ₁ ω ∂μ = ∫ ω, μ₁ ω * μ₁ ω ∂μ := by
    classical
    have hμ₁_meas : StronglyMeasurable[mW] μ₁ := stronglyMeasurable_condExp
    have h_pullout := condExp_mul_of_stronglyMeasurable_right (m := mW)
        hμ₁_meas hμ₂μ₁_int hμ₂_int
    calc ∫ ω, μ₂ ω * μ₁ ω ∂μ
        = ∫ ω, μ[fun ω => μ₂ ω * μ₁ ω | mW] ω ∂μ := (integral_condExp hmW_le).symm
      _ = ∫ ω, μ[μ₂ | mW] ω * μ₁ ω ∂μ := integral_congr_ae h_pullout
      _ = ∫ ω, μ₁ ω * μ₁ ω ∂μ := by
          classical
          apply integral_congr_ae
          filter_upwards [h_tower] with ω hω
          rw [hω]
  have h_sq_eq : ∫ ω, μ₁ ω * μ₁ ω ∂μ = ∫ ω, μ₂ ω * μ₂ ω ∂μ := h_sq_eq_raw
  have h_L2_zero : ∫ ω, (μ₂ ω - μ₁ ω) ^ 2 ∂μ = 0 := by
    classical
    have h_expand : ∀ᵐ ω ∂μ, (μ₂ ω - μ₁ ω) ^ 2 = μ₂ ω * μ₂ ω - 2 * (μ₂ ω * μ₁ ω) + μ₁ ω * μ₁ ω := by
      classical
      filter_upwards with ω; ring
    have h1 : ∫ ω, (μ₂ ω - μ₁ ω) ^ 2 ∂μ =
        ∫ ω, μ₂ ω * μ₂ ω ∂μ - 2 * ∫ ω, μ₂ ω * μ₁ ω ∂μ + ∫ ω, μ₁ ω * μ₁ ω ∂μ := by
      classical
      rw [integral_congr_ae h_expand]
      have h_sub : ∫ ω, (μ₂ ω * μ₂ ω - 2 * (μ₂ ω * μ₁ ω)) ∂μ =
          ∫ ω, μ₂ ω * μ₂ ω ∂μ - ∫ ω, 2 * (μ₂ ω * μ₁ ω) ∂μ :=
        integral_sub hμ₂sq_int (hμ₂μ₁_int.const_mul 2)
      have h_add : ∫ ω, (μ₂ ω * μ₂ ω - 2 * (μ₂ ω * μ₁ ω) + μ₁ ω * μ₁ ω) ∂μ =
          ∫ ω, (μ₂ ω * μ₂ ω - 2 * (μ₂ ω * μ₁ ω)) ∂μ + ∫ ω, μ₁ ω * μ₁ ω ∂μ :=
        integral_add (hμ₂sq_int.sub (hμ₂μ₁_int.const_mul 2)) hμ₁sq_int
      rw [h_add, h_sub]
      have h_mul2 : ∫ ω, 2 * (μ₂ ω * μ₁ ω) ∂μ = 2 * ∫ ω, μ₂ ω * μ₁ ω ∂μ :=
        integral_const_mul 2 (fun ω => μ₂ ω * μ₁ ω)
      linarith
    rw [h1, h_cross, h_sq_eq]; ring
  have h_diff_zero : ∀ᵐ ω ∂μ, (μ₂ ω - μ₁ ω) ^ 2 = 0 := by
    classical
    have h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ (μ₂ ω - μ₁ ω) ^ 2 := ae_of_all μ (fun ω => sq_nonneg _)
    have h_diff_int : Integrable (μ₂ - μ₁) μ := hμ₂_int.sub hμ₁_int
    have h_diff_bound : ∀ᵐ ω ∂μ, ‖(μ₂ - μ₁) ω‖ ≤ 2 := by
      classical
      filter_upwards [hμ₁_bdd, hμ₂_bdd] with ω ⟨h0₁, h1₁⟩ ⟨h0₂, h1₂⟩
      simp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have h_sq_int : Integrable (fun ω => (μ₂ ω - μ₁ ω) ^ 2) μ := by
      classical
      have h_sq_eq_mul : ∀ ω, (μ₂ ω - μ₁ ω) ^ 2 = (μ₂ - μ₁) ω * (μ₂ - μ₁) ω := fun ω => by
        simp only [Pi.sub_apply]; ring
      simp_rw [h_sq_eq_mul]
      exact Integrable.bdd_mul h_diff_int h_diff_int.aestronglyMeasurable h_diff_bound
    exact (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_sq_int).mp h_L2_zero
  filter_upwards [h_diff_zero] with ω hω
  nlinarith [sq_nonneg (μ₂ ω - μ₁ ω)]
end Rhone.Coalescent.External
