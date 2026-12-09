/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/CondExp.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Probability.condExpWith <- Exchangeability.Probability.condExpWith, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/CondExp.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.condexp_indicator_inter_bridge <- Exchangeability.Probability.condexp_indicator_inter_bridge, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/CondExp.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.condexp_indicator_eq_of_pair_law_eq <- Exchangeability.Probability.condexp_indicator_eq_of_pair_law_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/CondExp.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.condExp_L1_lipschitz <- Exchangeability.Probability.condExp_L1_lipschitz, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/CondExp.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.integrable_indicator_comp <- Exchangeability.Probability.integrable_indicator_comp, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/CondExp.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.condIndep_of_indicator_condexp_eq <- Exchangeability.Probability.condIndep_of_indicator_condexp_eq [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/CondExp.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/CondExp.lean”.
-/
module
public import Rhone.External.Exchangeability.Probability.IntegrationHelpers
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
/-! # Imported exchangeability: Probability / CondExp -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped _root_.MeasureTheory ProbabilityTheory Topology
open _root_.MeasureTheory _root_.Filter _root_.Set Function
namespace Exchangeability.Probability
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/CondExp.lean:
integrable_indicator_comp”. -/
lemma integrable_indicator_comp
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X)
    {B : Set α} (hB : MeasurableSet B) :
    Integrable ((Set.indicator B (fun _ => (1 : ℝ))) ∘ X) μ := by
  have h_meas : Measurable ((Set.indicator B (fun _ : α => (1 : ℝ))) ∘ X) := by
    fun_prop (disch := measurability)
  have h_bound : ∀ᵐ ω ∂μ, ‖((Set.indicator B (fun _ => (1 : ℝ))) ∘ X) ω‖ ≤ (1 : ℝ) := by
    apply ae_of_all
    intro ω
    by_cases hω : X ω ∈ B
    · simp [Function.comp, Set.indicator_of_mem hω]
    · simp [Function.comp, Set.indicator_of_notMem hω]
  exact Integrable.of_bound h_meas.aestronglyMeasurable 1 h_bound
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/CondExp.lean:
condIndep_of_indicator_condexp_eq”. -/
lemma condIndep_of_indicator_condexp_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (h : ∀ H, MeasurableSet[mH] H →
      μ[H.indicator (fun _ => (1 : ℝ)) | mF ⊔ mG]
        =ᵐ[μ] μ[H.indicator (fun _ => (1 : ℝ)) | mG]) :
    ProbabilityTheory.CondIndep mG mF mH hmG μ := by
  classical
  refine (ProbabilityTheory.condIndep_iff mG mF mH hmG hmF hmH μ).2 ?_
  intro tF tH htF htH
  set f1 : Ω → ℝ := tF.indicator (fun _ : Ω => (1 : ℝ))
  set f2 : Ω → ℝ := tH.indicator (fun _ : Ω => (1 : ℝ))
  have hf1_int : Integrable f1 μ :=
    (integrable_const (1 : ℝ)).indicator (hmF _ htF)
  have hf2_int : Integrable f2 μ :=
    (integrable_const (1 : ℝ)).indicator (hmH _ htH)
  have hf1_aesm :
      AEStronglyMeasurable[mF ⊔ mG] f1 μ :=
    ((stronglyMeasurable_const.indicator htF).aestronglyMeasurable).mono
      (le_sup_left : mF ≤ mF ⊔ mG)
  have hProj : μ[f2 | mF ⊔ mG] =ᵐ[μ] μ[f2 | mG] := h tH htH
  have h_tower :
      μ[(fun ω => f1 ω * f2 ω) | mG]
        =ᵐ[μ] μ[ μ[(fun ω => f1 ω * f2 ω) | mF ⊔ mG] | mG] := by
    simpa using
      (condExp_condExp_of_le (μ := μ)
        (hm₁₂ := le_sup_right)
        (hm₂ := sup_le hmF hmG)
        (f := fun ω => f1 ω * f2 ω)).symm
  have hf1f2_int : Integrable (fun ω => f1 ω * f2 ω) μ := by
    have : (fun ω => f1 ω * f2 ω) = (tF ∩ tH).indicator (fun _ : Ω => (1 : ℝ)) := by
      funext ω; by_cases h1 : ω ∈ tF <;> by_cases h2 : ω ∈ tH <;>
        simp [f1, f2, Set.indicator, h1, h2, Set.mem_inter_iff] at *
    rw [this]
    exact (integrable_const (1 : ℝ) (μ := μ)).indicator
        (MeasurableSet.inter (hmF _ htF) (hmH _ htH))
  have h_pull_middle :
      μ[(fun ω => f1 ω * f2 ω) | mF ⊔ mG]
        =ᵐ[μ] f1 * μ[f2 | mF ⊔ mG] :=
    condExp_mul_of_aestronglyMeasurable_left
      (μ := μ) (m := mF ⊔ mG)
      hf1_aesm
      hf1f2_int
      hf2_int
  have h_middle_to_G :
      μ[(fun ω => f1 ω * f2 ω) | mF ⊔ mG]
        =ᵐ[μ] f1 * μ[f2 | mG] :=
    h_pull_middle.trans <| EventuallyEq.mul EventuallyEq.rfl hProj
  have hf1_condexp_int : Integrable (f1 * μ[f2 | mG]) μ := by
    have h_eq : f1 * μ[f2 | mG] = tF.indicator (fun ω => μ[f2 | mG] ω) := by
      funext ω; by_cases hω : ω ∈ tF <;> simp [f1, Set.indicator, hω]
    rw [h_eq]
    exact (integrable_condExp (μ := μ) (m := mG) (f := f2)).indicator (hmF _ htF)
  have h_pull_outer :
      μ[f1 * μ[f2 | mG] | mG]
        =ᵐ[μ] μ[f1 | mG] * μ[f2 | mG] :=
    condExp_mul_of_aestronglyMeasurable_right
      (μ := μ) (m := mG)
      (stronglyMeasurable_condExp (μ := μ) (m := mG) (f := f2)).aestronglyMeasurable
      hf1_condexp_int
      hf1_int
  have h_prod :
      μ[(fun ω => f1 ω * f2 ω) | mG]
        =ᵐ[μ] μ[f1 | mG] * μ[f2 | mG] :=
    h_tower.trans (condExp_congr_ae h_middle_to_G |>.trans h_pull_outer)
  have h_f1f2 : (fun ω => f1 ω * f2 ω) = (tF ∩ tH).indicator (fun _ => (1 : ℝ)) := by
    funext ω; by_cases h1 : ω ∈ tF <;> by_cases h2 : ω ∈ tH <;>
      simp [f1, f2, Set.indicator, h1, h2, Set.mem_inter_iff] at *
  simpa [h_f1f2, f1, f2] using h_prod
noncomputable
def condExpWith {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (_hm : m ≤ m₀)
    (f : Ω → ℝ) : Ω → ℝ := by
  classical
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite (μ.trim _hm) := inferInstance
  exact μ[f | m]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/CondExp.lean:
condexp_indicator_inter_bridge”. -/
lemma condexp_indicator_inter_bridge
    {Ω : Type*} {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ]
    {m mF mH : MeasurableSpace Ω}
    (hm : m ≤ m₀) (hmF : mF ≤ m₀) (hmH : mH ≤ m₀)
    (hCI : ProbabilityTheory.CondIndep m mF mH hm μ)
    {A B : Set Ω} (hA : MeasurableSet[mF] A) (hB : MeasurableSet[mH] B) :
    μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | m]
      =ᵐ[μ]
    (μ[A.indicator (fun _ => (1 : ℝ)) | m] *
     μ[B.indicator (fun _ => (1 : ℝ)) | m]) :=
  (ProbabilityTheory.condIndep_iff m mF mH hm hmF hmH μ).mp hCI A B hA hB
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/CondExp.lean:
condexp_indicator_eq_of_pair_law_eq”. -/
lemma condexp_indicator_eq_of_pair_law_eq
    {Ω α β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [mβ : MeasurableSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (Y Y' : Ω → α) (Z : Ω → β)
    (hY : Measurable Y) (hY' : Measurable Y') (hZ : Measurable Z)
    (hpair : Measure.map (fun ω => (Y ω, Z ω)) μ
           = Measure.map (fun ω => (Y' ω, Z ω)) μ)
    {B : Set α} (hB : MeasurableSet B) :
  μ[(Set.indicator B (fun _ => (1:ℝ))) ∘ Y | MeasurableSpace.comap Z mβ]
    =ᵐ[μ]
  μ[(Set.indicator B (fun _ => (1:ℝ))) ∘ Y' | MeasurableSpace.comap Z mβ] := by
  classical
  set f := (Set.indicator B (fun _ => (1:ℝ))) ∘ Y
  set f' := (Set.indicator B (fun _ => (1:ℝ))) ∘ Y'
  set mZ := MeasurableSpace.comap Z mβ
  have hmZ_le : mZ ≤ mΩ := by
    intro s hs
    rcases hs with ⟨E, hE, rfl⟩
    exact hZ hE
  have hf_int : Integrable f μ := (integrable_const (1:ℝ)).indicator (hY hB)
  have hf'_int : Integrable f' μ := (integrable_const (1:ℝ)).indicator (hY' hB)
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq
    (hm := hmZ_le)
    (f := f)
    (g := μ[f' | mZ])
    (hf := hf_int)
    (hg_int_finite := ?hg_int_finite)
    (hg_eq := ?hg_eq)
    (hgm := MeasureTheory.stronglyMeasurable_condExp.aestronglyMeasurable)).symm
  case hg_int_finite =>
    intro s _ _
    exact integrable_condExp.integrableOn
  case hg_eq =>
    intro A hA _
    obtain ⟨E, hE, rfl⟩ := hA
    have h_meas_eq : μ (Y ⁻¹' B ∩ Z ⁻¹' E) = μ (Y' ⁻¹' B ∩ Z ⁻¹' E) := by
      have := congr_arg (fun ν => ν (B ×ˢ E)) hpair
      simp only [Measure.map_apply (hY.prodMk hZ) (hB.prod hE),
                 Measure.map_apply (hY'.prodMk hZ) (hB.prod hE)] at this
      simp only [Set.mk_preimage_prod] at this
      exact this
    have h_lhs : ∫ ω in Z ⁻¹' E, f ω ∂μ = (μ (Y ⁻¹' B ∩ Z ⁻¹' E)).toReal := by
      have hf_eq : f = (Y ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
        ext ω
        simp only [f, Function.comp_apply, Set.indicator, Set.mem_preimage]
      simp_rw [hf_eq, integral_indicator (hY hB)]
      simp only [integral_const]
      simp_rw [Measure.restrict_restrict (hY hB)]
      simp only [smul_eq_mul, mul_one]
      simp [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have h_rhs_ce : ∫ ω in Z ⁻¹' E, μ[f' | mZ] ω ∂μ = ∫ ω in Z ⁻¹' E, f' ω ∂μ :=
      setIntegral_condExp hmZ_le hf'_int ⟨E, hE, rfl⟩
    have h_rhs : ∫ ω in Z ⁻¹' E, f' ω ∂μ = (μ (Y' ⁻¹' B ∩ Z ⁻¹' E)).toReal := by
      have hf'_eq : f' = (Y' ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
        ext ω
        simp only [f', Function.comp_apply, Set.indicator, Set.mem_preimage]
      simp_rw [hf'_eq, integral_indicator (hY' hB)]
      simp only [integral_const]
      simp_rw [Measure.restrict_restrict (hY' hB)]
      simp only [smul_eq_mul, mul_one]
      simp [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp_rw [h_lhs, h_rhs_ce, h_rhs, h_meas_eq]
section OperatorTheoretic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/CondExp.lean:
condExp_L1_lipschitz”. -/
lemma condExp_L1_lipschitz [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, |μ[f|m] ω - μ[g|m] ω| ∂μ ≤ ∫ ω, |f ω - g ω| ∂μ := by
  have h_linear : ∀ᵐ ω ∂μ, μ[f|m] ω - μ[g|m] ω = μ[(f - g)|m] ω :=
    EventuallyEq.symm (condExp_sub hf hg m)
  calc ∫ ω, |μ[f|m] ω - μ[g|m] ω| ∂μ
      = ∫ ω, |μ[(f - g)|m] ω| ∂μ := by
          apply integral_congr_ae
          filter_upwards [h_linear] with ω h
          rw [h]
    _ ≤ ∫ ω, |(f - g) ω| ∂μ := integral_abs_condExp_le (f - g)
    _ = ∫ ω, |f ω - g ω| ∂μ := rfl
end OperatorTheoretic
end Exchangeability.Probability
end
end Rhone.Coalescent.External
