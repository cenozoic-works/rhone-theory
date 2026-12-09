/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.WeakConvergence.WeakProbabilityEventTransfer

/-! # Weak limits from uniformly accurate truncations -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open scoped ENNReal

theorem abs_probabilityMeasure_map_real_sub_le {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (μ : ProbabilityMeasure Ω) {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) {B : Set Ω}
    (he : ∀ᵐ x ∂μ.toMeasure, x ∉ B → f x = g x) {F : Set X} (hF : MeasurableSet F) :
    |(μ.map f).toMeasure.real F - (μ.map g).toMeasure.real F| ≤ μ.toMeasure.real B := by
  have hbound (E E' : Set Ω) (h : ∀ᵐ x ∂μ.toMeasure, x ∈ E → x ∈ E' ∪ B) :
      μ.toMeasure.real E ≤ μ.toMeasure.real E' + μ.toMeasure.real B := by
    apply le_trans _ (measureReal_union_le _ _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  change |(Measure.map f μ.toMeasure).real F - (Measure.map g μ.toMeasure).real F| ≤ _
  rw [map_measureReal_apply hf hF, map_measureReal_apply hg hF, abs_le]
  have h₁ := hbound (f ⁻¹' F) (g ⁻¹' F) (he.mono fun x hx h => by
    by_cases hB : x ∈ B
    · exact Or.inr hB
    · apply Or.inl
      change f x ∈ F at h
      change g x ∈ F
      rwa [← hx hB])
  have h₂ := hbound (g ⁻¹' F) (f ⁻¹' F) (he.mono fun x hx h => by
    by_cases hB : x ∈ B
    · exact Or.inr hB
    · apply Or.inl
      change g x ∈ F at h
      change f x ∈ F
      rwa [hx hB])
  constructor <;> linarith

theorem tendsto_probabilityMeasure_of_uniform_truncation {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (μcut : ℕ → ℕ → ProbabilityMeasure X) (νcut : ℕ → ProbabilityMeasure X)
    (hcut : ∀ m, Tendsto (μcut m) atTop (𝓝 (νcut m)))
    (herr : ∀ {e : ℝ}, 0 < e → ∃ m,
      (∀ F : Set X, IsClosed F → |ν.toMeasure.real F - (νcut m).toMeasure.real F| ≤ e) ∧
      (∀ᶠ n in atTop, ∀ F : Set X, IsClosed F →
          |(μ n).toMeasure.real F - (μcut m n).toMeasure.real F| ≤ e)) :
    Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, hν, hμ⟩ := herr (show 0 < ε / 2 by positivity)
  let f (n : ℕ) := (μcut m n).toMeasure.real F
  let g (n : ℕ) := (μ n).toMeasure.real F
  have hb : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun _ => measureReal_le_one)
  have hc : atTop.IsCoboundedUnder (· ≤ ·) f := .of_frequently_ge (a := 0)
    (Frequently.of_forall fun _ => measureReal_nonneg)
  have hd : atTop.IsCoboundedUnder (· ≤ ·) g := .of_frequently_ge (a := 0)
    (Frequently.of_forall fun _ => measureReal_nonneg)
  have hlim : limsup f atTop ≤ (νcut m).toMeasure.real F := by
    have h := ENNReal.toReal_mono (measure_ne_top (νcut m).toMeasure F)
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hcut m) hF)
    rw [ENNReal.toReal_limsup (Eventually.of_forall fun _ => measure_ne_top _ _) hb] at h
    exact h
  have hnear : ∀ᶠ n in atTop, g n ≤ f n + ε / 2 := by
    filter_upwards [hμ] with n hn
    have h : g n - f n ≤ ε / 2 := (le_abs_self _).trans (hn F hF)
    linarith
  have hb' : atTop.IsBoundedUnder (· ≤ ·) (fun n => f n + ε / 2) :=
    isBoundedUnder_of_eventually_le (a := 1 + ε / 2)
      (Eventually.of_forall fun _ => add_le_add (show f _ ≤ 1 from measureReal_le_one) le_rfl)
  have he := limsup_le_limsup hnear hd hb'
  rw [limsup_add_const _ _ _ hb hc] at he
  have hν' : (νcut m).toMeasure.real F - ν.toMeasure.real F ≤ ε / 2 :=
    (neg_le_abs _).trans (hν F hF) |> fun h => by linarith only [h]
  change limsup g atTop ≤ _
  linarith

end Rhone.MarkovChain
