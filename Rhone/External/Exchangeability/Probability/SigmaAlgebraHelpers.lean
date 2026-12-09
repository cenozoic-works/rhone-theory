/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/SigmaAlgebraHelpers.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.aestronglyMeasurable_sub_of_tendsto_ae <- aestronglyMeasurable_sub_of_tendsto_ae, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/SigmaAlgebraHelpers.lean]
    Rhone.Coalescent.External.aestronglyMeasurable_iInf_antitone <- aestronglyMeasurable_iInf_antitone [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/SigmaAlgebraHelpers.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/SigmaAlgebraHelpers.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Order.Filter.Basic
/-! # Imported exchangeability: Probability / SigmaAlgebraHelpers -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open _root_.MeasureTheory _root_.Filter
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/SigmaAlgebraHelpers.lean:
aestronglyMeasurable_iInf_antitone”. -/
lemma aestronglyMeasurable_iInf_antitone
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : ℕ → MeasurableSpace α}
    (h_anti : Antitone m)
    (_h_le : ∀ N, m N ≤ m₀)
    (f : α → ℝ)
    (hf : ∀ N, @MeasureTheory.AEStronglyMeasurable α ℝ _ (m N) m₀ f μ) :
    @MeasureTheory.AEStronglyMeasurable α ℝ _ (⨅ N, m N) m₀ f μ := by
  let g : ℕ → α → ℝ := fun N => (hf N).mk f
  have hg_sm : ∀ N, @MeasureTheory.StronglyMeasurable α ℝ _ (m N) (g N) :=
    fun N => (hf N).stronglyMeasurable_mk
  have hg_meas : ∀ N, @Measurable α ℝ (m N) _ (g N) :=
    fun N => (hg_sm N).measurable
  have hg_ae : ∀ N, f =ᵐ[μ] g N := fun N => (hf N).ae_eq_mk
  let h : α → ℝ := fun x => Filter.liminf (fun N => g N x) Filter.atTop
  have h_meas_each : ∀ N, @Measurable α ℝ (m N) _ h := by
    intro N
    have h_shift : h = fun x => Filter.liminf (fun n => g (n + N) x) Filter.atTop := by
      funext x
      exact (Filter.liminf_nat_add (fun n => g n x) N).symm
    rw [h_shift]
    have hg_meas_shifted : ∀ n, @Measurable α ℝ (m N) _ (g (n + N)) :=
      fun n => (hg_meas (n + N)).mono (h_anti (Nat.le_add_left N n)) le_rfl
    let : MeasurableSpace α := m N
    exact Measurable.liminf hg_meas_shifted
  have h_meas : @Measurable α ℝ (⨅ N, m N) _ h := by
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    exact fun N => h_meas_each N hs
  have h_ae_eq : f =ᵐ[μ] h := by
    have h_all_eq : ∀ᵐ x ∂μ, ∀ N, f x = g N x := MeasureTheory.ae_all_iff.mpr hg_ae
    filter_upwards [h_all_eq] with x hx
    simp [h, fun N => (hx N).symm, Filter.liminf_const]
  have h_sm : @MeasureTheory.StronglyMeasurable α ℝ _ (⨅ N, m N) h := by
    let : MeasurableSpace α := ⨅ N, m N
    exact h_meas.stronglyMeasurable
  exact ⟨h, h_sm, h_ae_eq⟩
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/SigmaAlgebraHelpers.lean:
aestronglyMeasurable_sub_of_tendsto_ae”. -/
lemma aestronglyMeasurable_sub_of_tendsto_ae
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : MeasurableSpace α} (_hm : m ≤ m₀)
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ n, @Measurable α ℝ m _ (f n))
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    @MeasureTheory.AEStronglyMeasurable α ℝ _ m m₀ g μ := by
  let h := fun x => Filter.atTop.limsup (fun n => f n x)
  have h_meas : @Measurable α ℝ m _ h := by
    let : MeasurableSpace α := m
    exact Measurable.limsup hf_meas
  have h_ae_eq : h =ᵐ[μ] g := hlim.mono fun _ hx => Filter.Tendsto.limsup_eq hx
  have h_sm : @MeasureTheory.StronglyMeasurable α ℝ _ m h := by
    let : MeasurableSpace α := m
    exact h_meas.stronglyMeasurable
  exact ⟨h, h_sm, h_ae_eq.symm⟩
end
end Rhone.Coalescent.External
