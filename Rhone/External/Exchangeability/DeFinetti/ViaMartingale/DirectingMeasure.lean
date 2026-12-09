/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.directingMeasure_measurable_eval <- Exchangeability.DeFinetti.ViaMartingale.directingMeasure_measurable_eval, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.directingMeasure_isProb <- Exchangeability.DeFinetti.ViaMartingale.directingMeasure_isProb, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.conditional_law_eq_of_X0_marginal <- Exchangeability.DeFinetti.ViaMartingale.conditional_law_eq_of_X0_marginal, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.conditional_law_eq_directingMeasure <- Exchangeability.DeFinetti.ViaMartingale.conditional_law_eq_directingMeasure, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.directingMeasure_X0_marginal <- Exchangeability.DeFinetti.ViaMartingale.directingMeasure_X0_marginal, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.directingMeasure <- Exchangeability.DeFinetti.ViaMartingale.directingMeasure [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Condexp
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.CondExpConvergence
/-! # Imported exchangeability: DeFinetti / ViaMartingale / DirectingMeasure -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory _root_.ProbabilityTheory
namespace Exchangeability.DeFinetti.ViaMartingale
section Directing
noncomputable def directingMeasure
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α]
    (X : ℕ → Ω → α) (_hX : ∀ n, Measurable (X n)) (ω : Ω) : Measure α :=
  (ProbabilityTheory.condExpKernel μ (tailSigma X) ω).map (X 0)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean: directingMeasure_measurable_eval”.
-/
@[fun_prop]
lemma directingMeasure_measurable_eval
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) :
    ∀ (B : Set α), MeasurableSet B →
      Measurable (fun ω => directingMeasure (μ := μ) X hX ω B) := by
  intro B hB
  classical
  have hS : MeasurableSet ((X 0) ⁻¹' B) := (hX 0) hB
  let κ := ProbabilityTheory.condExpKernel μ (tailSigma X)
  simp only [directingMeasure, Measure.map_apply (hX 0) hB]
  exact (ProbabilityTheory.Kernel.measurable_coe κ hS).mono (tailSigma_le X hX) le_rfl
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean: directingMeasure_isProb”. -/
lemma directingMeasure_isProb
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) :
    ∀ ω, IsProbabilityMeasure (directingMeasure (μ := μ) X hX ω) :=
  fun _ => by unfold directingMeasure; infer_instance
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean: directingMeasure_X0_marginal”. -/
lemma directingMeasure_X0_marginal
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n))
    (B : Set α) (hB : MeasurableSet B) :
  (fun ω => (directingMeasure (μ := μ) X hX ω B).toReal)
    =ᵐ[μ]
  μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] := by
  classical
  let κ := ProbabilityTheory.condExpKernel μ (tailSigma X)
  have hInt : Integrable (fun ω => (Set.indicator B (fun _ => (1 : ℝ)) (X 0 ω))) μ :=
    (integrable_const 1).indicator ((hX 0) hB)
  have hId : (fun ω => ∫ x, (Set.indicator B (fun _ => (1 : ℝ)) (X 0 x)) ∂κ ω) =
             (fun ω => (directingMeasure (μ := μ) X hX ω B).toReal) := by
    funext ω
    simp only [show (fun x => Set.indicator B (fun _ => (1 : ℝ)) (X 0 x)) =
                    Set.indicator ((X 0) ⁻¹' B) (fun _ => (1 : ℝ)) by ext x; simp [Set.indicator],
               directingMeasure, Measure.map_apply (hX 0) hB]
    exact MeasureTheory.integral_indicator_one ((hX 0) hB)
  calc (fun ω => (directingMeasure (μ := μ) X hX ω B).toReal)
      = (fun ω => ∫ x, (Set.indicator B (fun _ => (1 : ℝ)) (X 0 x)) ∂κ ω) := hId.symm
    _ =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] :=
        (condExp_ae_eq_integral_condExpKernel (tailSigma_le X hX) hInt).symm
end Directing
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean: conditional_law_eq_of_X0_marginal”.
-/
lemma conditional_law_eq_of_X0_marginal
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (ν : Ω → Measure α)
    (hν : ∀ B : Set α, MeasurableSet B →
        (fun ω => (ν ω B).toReal) =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X])
    (n : ℕ) (B : Set α) (hB : MeasurableSet B) :
    (fun ω => (ν ω B).toReal) =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X n) | tailSigma X] :=
  (hν B hB).trans (extreme_members_equal_on_tail hX hX_meas n B hB).symm
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/DirectingMeasure.lean:
conditional_law_eq_directingMeasure”. -/
lemma conditional_law_eq_directingMeasure
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (X : ℕ → Ω → α)
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (n : ℕ) (B : Set α) (hB : MeasurableSet B) :
    (fun ω => (directingMeasure (μ := μ) X hX_meas ω B).toReal)
      =ᵐ[μ]
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X n) | tailSigma X] := by
  exact conditional_law_eq_of_X0_marginal X hX hX_meas (directingMeasure X hX_meas)
    (fun B hB => directingMeasure_X0_marginal X hX_meas B hB) n B hB
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
