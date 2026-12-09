/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/TripleLawDropInfo/PairLawHelpers.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.integral_sq_condExp_eq_of_pair_law <- integral_sq_condExp_eq_of_pair_law, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TripleLawDropInfo/PairLawHelpers.lean]
    Rhone.Coalescent.External.marginal_law_eq_of_pair_law <- marginal_law_eq_of_pair_law [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TripleLawDropInfo/PairLawHelpers.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/TripleLawDropInfo/PairLawHelpers.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
/-! # Imported exchangeability: Probability / TripleLawDropInfo / PairLawHelpers -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory MeasurableSpace
open scoped ENNReal
variable {Ω α γ : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/TripleLawDropInfo/PairLawHelpers.lean: marginal_law_eq_of_pair_law”. -/
lemma marginal_law_eq_of_pair_law
    {μ : Measure Ω}
    (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω => (X ω, W ω)) μ = Measure.map (fun ω => (X ω, W' ω)) μ) :
    Measure.map W μ = Measure.map W' μ := by
  classical
  simpa [Measure.map_map measurable_snd (hX.prodMk hW),
         Measure.map_map measurable_snd (hX.prodMk hW'), Function.comp_def] using
    congrArg (Measure.map Prod.snd) h_law
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/TripleLawDropInfo/PairLawHelpers.lean:
integral_sq_condExp_eq_of_pair_law”. -/
lemma integral_sq_condExp_eq_of_pair_law
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω => (X ω, W ω)) μ
           = Measure.map (fun ω => (X ω, W' ω)) μ)
    {A : Set α} (hA : MeasurableSet A) :
    ∫ ω, (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance]) ω
       * (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance])
           ω ∂μ
    = ∫ ω, (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W'
        inferInstance]) ω
         * (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W'
             inferInstance]) ω ∂μ := by
  classical
  have hρ_eq : Measure.map W μ = Measure.map W' μ :=
    marginal_law_eq_of_pair_law X W W' hX hW hW' h_law
  let φ : Ω → ℝ := Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ))
  let μ₁ : Ω → ℝ := μ[φ | MeasurableSpace.comap W inferInstance]
  let μ₂ : Ω → ℝ := μ[φ | MeasurableSpace.comap W' inferInstance]
  have hmW_le : MeasurableSpace.comap W inferInstance ≤ ‹MeasurableSpace Ω› :=
    measurable_iff_comap_le.mp hW
  have hmW'_le : MeasurableSpace.comap W' inferInstance ≤ ‹MeasurableSpace Ω› :=
    measurable_iff_comap_le.mp hW'
  have hφ_int : Integrable φ μ := Integrable.indicator (integrable_const 1) (hX hA)
  have hμ₁_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] μ₁ :=
    stronglyMeasurable_condExp
  obtain ⟨g₁, hg₁_sm, hμ₁_eq⟩ := hμ₁_sm.exists_eq_measurable_comp
  have hμ₂_sm : StronglyMeasurable[MeasurableSpace.comap W' inferInstance] μ₂ :=
    stronglyMeasurable_condExp
  obtain ⟨g₂, hg₂_sm, hμ₂_eq⟩ := hμ₂_sm.exists_eq_measurable_comp
  have hg₁_int : Integrable g₁ (Measure.map W μ) := by
    classical
    have h : Integrable (g₁ ∘ W) μ := by
      classical
      have : μ₁ = g₁ ∘ W := hμ₁_eq
      rw [← this]; exact integrable_condExp
    exact (integrable_map_measure hg₁_sm.aestronglyMeasurable hW.aemeasurable).mpr h
  have hg₂_int : Integrable g₂ (Measure.map W' μ) := by
    classical
    have h : Integrable (g₂ ∘ W') μ := by
      classical
      have : μ₂ = g₂ ∘ W' := hμ₂_eq
      rw [← this]; exact integrable_condExp
    exact (integrable_map_measure hg₂_sm.aestronglyMeasurable hW'.aemeasurable).mpr h
  have hg₂_int' : Integrable g₂ (Measure.map W μ) := by rw [hρ_eq]; exact hg₂_int
  have hg_eq : g₁ =ᵐ[Measure.map W μ] g₂ := by
    classical
    apply Integrable.ae_eq_of_forall_setIntegral_eq g₁ g₂ hg₁_int hg₂_int'
    intro B hB _
    have h1 : ∫ y in B, g₁ y ∂(Measure.map W μ) = ∫ ω in W ⁻¹' B, φ ω ∂μ := by
      classical
      have h_remap : (Measure.map W μ).restrict B = (μ.restrict (W ⁻¹' B)).map W :=
        Measure.restrict_map hW hB
      calc ∫ y in B, g₁ y ∂(Measure.map W μ)
          = ∫ y, g₁ y ∂((Measure.map W μ).restrict B) := rfl
        _ = ∫ y, g₁ y ∂((μ.restrict (W ⁻¹' B)).map W) := by rw [h_remap]
        _ = ∫ ω, g₁ (W ω) ∂(μ.restrict (W ⁻¹' B)) := by
              classical
              apply integral_map hW.aemeasurable.restrict hg₁_sm.aestronglyMeasurable
        _ = ∫ ω in W ⁻¹' B, g₁ (W ω) ∂μ := rfl
        _ = ∫ ω in W ⁻¹' B, μ₁ ω ∂μ := by
              classical
              apply setIntegral_congr_fun (hW hB)
              intro ω _; exact (congrFun hμ₁_eq ω).symm
        _ = ∫ ω in W ⁻¹' B, φ ω ∂μ := by
              classical
              apply setIntegral_condExp hmW_le hφ_int
              exact measurableSet_comap.mpr ⟨B, hB, rfl⟩
    have h2 : ∫ y in B, g₂ y ∂(Measure.map W μ) = ∫ ω in W' ⁻¹' B, φ ω ∂μ := by
      classical
      rw [hρ_eq]
      have h_remap : (Measure.map W' μ).restrict B = (μ.restrict (W' ⁻¹' B)).map W' :=
        Measure.restrict_map hW' hB
      calc ∫ y in B, g₂ y ∂(Measure.map W' μ)
          = ∫ y, g₂ y ∂((Measure.map W' μ).restrict B) := rfl
        _ = ∫ y, g₂ y ∂((μ.restrict (W' ⁻¹' B)).map W') := by rw [h_remap]
        _ = ∫ ω, g₂ (W' ω) ∂(μ.restrict (W' ⁻¹' B)) := by
              classical
              apply integral_map hW'.aemeasurable.restrict hg₂_sm.aestronglyMeasurable
        _ = ∫ ω in W' ⁻¹' B, g₂ (W' ω) ∂μ := rfl
        _ = ∫ ω in W' ⁻¹' B, μ₂ ω ∂μ := by
              classical
              apply setIntegral_congr_fun (hW' hB)
              intro ω _; exact (congrFun hμ₂_eq ω).symm
        _ = ∫ ω in W' ⁻¹' B, φ ω ∂μ := by
              classical
              apply setIntegral_condExp hmW'_le hφ_int
              exact measurableSet_comap.mpr ⟨B, hB, rfl⟩
    have h3 : ∫ ω in W ⁻¹' B, φ ω ∂μ = ∫ ω in W' ⁻¹' B, φ ω ∂μ := by
      classical
      rw [setIntegral_indicator (hX hA), setIntegral_indicator (hX hA)]
      rw [setIntegral_const, setIntegral_const]
      congr 1
      rw [Set.inter_comm (W ⁻¹' B), Set.inter_comm (W' ⁻¹' B)]
      have heq1 : (X ⁻¹' A) ∩ (W ⁻¹' B) = (fun ω => (X ω, W ω)) ⁻¹' (A ×ˢ B) := by
        classical
        ext ω; simp [Set.mem_prod]
      have heq2 : (X ⁻¹' A) ∩ (W' ⁻¹' B) = (fun ω => (X ω, W' ω)) ⁻¹' (A ×ˢ B) := by
        classical
        ext ω; simp [Set.mem_prod]
      rw [heq1, heq2]
      have h_meas1 : μ ((fun ω => (X ω, W ω)) ⁻¹' (A ×ˢ B))
                   = (Measure.map (fun ω => (X ω, W ω)) μ) (A ×ˢ B) :=
        (Measure.map_apply (hX.prodMk hW) (hA.prod hB)).symm
      have h_meas2 : μ ((fun ω => (X ω, W' ω)) ⁻¹' (A ×ˢ B))
                   = (Measure.map (fun ω => (X ω, W' ω)) μ) (A ×ˢ B) :=
        (Measure.map_apply (hX.prodMk hW') (hA.prod hB)).symm
      simp only [Measure.real, ENNReal.toReal_eq_toReal_iff]
      left
      rw [h_meas1, h_meas2, h_law]
    rw [h1, h3, ← h2]
  have calc1 : ∫ ω, μ₁ ω * μ₁ ω ∂μ = ∫ ω, (g₁ (W ω)) ^ 2 ∂μ := by
    classical
    apply integral_congr_ae
    filter_upwards with ω
    simp only [μ₁, hμ₁_eq, Function.comp_apply, sq]
  have calc2 : ∫ ω, (g₁ (W ω)) ^ 2 ∂μ = ∫ y, (g₁ y) ^ 2 ∂(Measure.map W μ) := by
    classical
    symm; apply integral_map hW.aemeasurable
    exact (hg₁_sm.pow 2).aestronglyMeasurable
  have calc3 : ∫ y, (g₁ y) ^ 2 ∂(Measure.map W μ) = ∫ y, (g₂ y) ^ 2 ∂(Measure.map W μ) := by
    classical
    apply integral_congr_ae
    filter_upwards [hg_eq] with y hy; rw [hy]
  have calc4 : ∫ y, (g₂ y) ^ 2 ∂(Measure.map W μ) = ∫ ω, (g₂ (W' ω)) ^ 2 ∂μ := by
    classical
    rw [hρ_eq]; apply integral_map hW'.aemeasurable
    exact (hg₂_sm.pow 2).aestronglyMeasurable
  have calc5 : ∫ ω, (g₂ (W' ω)) ^ 2 ∂μ = ∫ ω, μ₂ ω * μ₂ ω ∂μ := by
    classical
    apply integral_congr_ae
    filter_upwards with ω
    simp only [μ₂, hμ₂_eq, Function.comp_apply, sq]
  rw [calc1, calc2, calc3, calc4, calc5]
end Rhone.Coalescent.External
