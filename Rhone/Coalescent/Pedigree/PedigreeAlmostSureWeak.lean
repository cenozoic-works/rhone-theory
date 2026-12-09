/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Almost-sure weak convergence from bounded continuous test estimates -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_tendsto_of_summable_deviations (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (b : ℕ → ℝ) {L : ℝ} (hb : Tendsto b atTop (𝓝 L))
    (hf : ∀ ε > 0, (∑' n, μ {ω | ε ≤ |f n ω - b n|}) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 L) := by
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, dist (f n ω) (b n) < ε := by
    filter_upwards [ae_eventually_notMem (μ := μ) (hf ε hε)] with ω hω
    exact hω.mono (fun n hn => by simpa only [Set.mem_ofPred_eq, not_le, Real.dist_eq] using hn)
  have hCount : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
      dist (f n ω) (b n) < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr (fun k => h _ (by positivity))
  filter_upwards [hCount] with ω hω
  have hDist : Tendsto (fun n => f n ω - b n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (hω k).mono fun n hn => by
      rw [Real.dist_eq] at hn ⊢
      rw [sub_zero]
      exact hn.trans hk
  simpa only [sub_add_cancel, zero_add] using hDist.add hb

private def aeEventually (μ : Measure Ω) : Filter (ℕ × Ω) where
  sets := {s | ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (n, ω) ∈ s}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    change ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (n, ω) ∈ s at hs
    change ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (n, ω) ∈ t
    exact hs.mono fun _ hω => hω.mono (fun _ hn => hst hn)
  inter_sets := by
    intro s t hs ht
    change ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (n, ω) ∈ s at hs
    change ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (n, ω) ∈ t at ht
    change ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (n, ω) ∈ s ∩ t
    exact (hs.and ht).mono fun _ hω => hω.1.and hω.2

private theorem ae_tendsto_of_tendsto_aeEventually {Y : Type*} [TopologicalSpace Y]
    (μ : Measure Ω) (f : ℕ → Ω → Y) {L : Y} [(𝓝 L).IsCountablyGenerated]
    (hf : Tendsto (fun p : ℕ × Ω => f p.1 p.2) (aeEventually μ) (𝓝 L)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 L) := by
  obtain ⟨B, hB⟩ := (𝓝 L).exists_antitone_basis
  have h (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, f n ω ∈ B k :=
    hf (hB.1.mem_iff.mpr ⟨k, trivial, Set.Subset.rfl⟩)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact hB.1.tendsto_right_iff.mpr fun k _ => hω k

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_boundedContinuous_affine (ν : ProbabilityMeasure E)
    (φ : E →ᵇ ℝ) (a c : ℝ) :
    (∫ w, (c • (φ + BoundedContinuousFunction.const E a)) w ∂(ν : Measure E)) =
      c * ((∫ w, φ w ∂(ν : Measure E)) + a) := by
  change (∫ w, c * (φ w + a) ∂(ν : Measure E)) = _
  rw [integral_const_mul, integral_add]
  · simp
  · exact Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (ae_of_all _ φ.norm_coe_le_norm)
  · exact integrable_const a

private theorem ae_integral_tendsto_of_unit_tests (μ : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    (hTest : ∀ (φ : E →ᵇ ℝ), (∀ y, φ y ∈ Set.Icc 0 1) → ∀ᵐ ω ∂μ,
      Tendsto (fun n => ∫ y, φ y ∂(ν n ω : Measure E)) atTop
        (𝓝 (∫ y, φ y ∂(ν₀ : Measure E)))) (φ : E →ᵇ ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, φ y ∂(ν n ω : Measure E)) atTop
      (𝓝 (∫ y, φ y ∂(ν₀ : Measure E))) := by
  let a := ‖φ‖ + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let ψ : E →ᵇ ℝ := (1 / (2 * a)) • (φ + BoundedContinuousFunction.const E a)
  have hψ (w : E) : ψ w ∈ Set.Icc 0 1 := by
    have hw := φ.norm_coe_le_norm w
    rw [Real.norm_eq_abs] at hw
    obtain ⟨hlo, hhi⟩ := abs_le.mp hw
    change 0 ≤ (1 / (2 * a)) * (φ w + a) ∧ (1 / (2 * a)) * (φ w + a) ≤ 1
    rw [one_div_mul_eq_div]
    have ha' : 0 < 2 * a := by positivity
    exact ⟨div_nonneg (by dsimp [a]; linarith) ha'.le,
      (div_le_one ha').mpr (by dsimp [a]; linarith)⟩
  have hAffine (ρ : ProbabilityMeasure E) :
      2 * a * (∫ y, ψ y ∂(ρ : Measure E)) - a = ∫ y, φ y ∂(ρ : Measure E) := by
    dsimp only [ψ]
    rw [integral_boundedContinuous_affine]
    have ha' : 2 * a ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel ha', one_mul, add_sub_cancel_right]
  filter_upwards [hTest ψ hψ] with ω hω
  rw [← hAffine ν₀]
  exact ((hω.const_mul (2 * a)).sub_const a).congr (fun n => hAffine (ν n ω))

theorem ae_weak_tendsto_of_ae_integral_tendsto (μ : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    [(𝓝 ν₀).IsCountablyGenerated]
    (hTest : ∀ (φ : E →ᵇ ℝ), ∀ᵐ ω ∂μ,
      Tendsto (fun n => ∫ y, φ y ∂(ν n ω : Measure E)) atTop
        (𝓝 (∫ y, φ y ∂(ν₀ : Measure E)))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ν n ω) atTop (𝓝 ν₀) := by
  apply ae_tendsto_of_tendsto_aeEventually μ
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (hTest φ).mono fun _ hω => (Metric.tendsto_nhds.mp hω) ε hε

private noncomputable def liftToClosed (K : Set E) (hK : IsClosed K)
    (ν : ProbabilityMeasure E) (hν : (ν : Measure E) Kᶜ = 0) : ProbabilityMeasure K :=
  ⟨(ν : Measure E).comap Subtype.val, ⟨by
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply,
      Set.image_univ, Subtype.range_coe]
    simpa only [hν, add_zero, measure_univ] using
      measure_add_measure_compl (μ := (ν : Measure E)) hK.measurableSet⟩⟩

private theorem map_liftToClosed (K : Set E) (hK : IsClosed K)
    (ν : ProbabilityMeasure E) (hν : (ν : Measure E) Kᶜ = 0) :
    (liftToClosed K hK ν hν).map Subtype.val = ν := by
  apply Subtype.ext
  change ((ν : Measure E).comap Subtype.val).map Subtype.val = _
  rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).map_comap, Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact hν

theorem ae_weak_tendsto_of_ae_unit_tests_on_closed_separable (μ : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    (K : Set E) (hK : IsClosed K) (hSep : TopologicalSpace.IsSeparable K)
    (hSupport : ∀ n ω, (ν n ω : Measure E) Kᶜ = 0) (hSupport₀ : (ν₀ : Measure E) Kᶜ = 0)
    (hTest : ∀ (φ : E →ᵇ ℝ), (∀ y, φ y ∈ Set.Icc 0 1) → ∀ᵐ ω ∂μ,
      Tendsto (fun n => ∫ y, φ y ∂(ν n ω : Measure E)) atTop
        (𝓝 (∫ y, φ y ∂(ν₀ : Measure E)))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ν n ω) atTop (𝓝 ν₀) := by
  let : SeparableSpace K := hSep.separableSpace
  let L (n : ℕ) (ω : Ω) := liftToClosed K hK (ν n ω) (hSupport n ω)
  let L₀ := liftToClosed K hK ν₀ hSupport₀
  have hL : ∀ᵐ ω ∂μ, Tendsto (fun n => L n ω) atTop (𝓝 L₀) := by
    apply ae_weak_tendsto_of_ae_integral_tendsto μ
    intro φ
    obtain ⟨g, _, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq hK ℝ φ
    have hInt (ρ : ProbabilityMeasure E) (hρ : (ρ : Measure E) Kᶜ = 0) :
        (∫ y, φ y ∂(liftToClosed K hK ρ hρ : Measure K)) = ∫ y, g y ∂(ρ : Measure E) := by
      calc
        _ = ∫ y, g y.val ∂(liftToClosed K hK ρ hρ : Measure K) := by
          exact integral_congr_ae (ae_of_all _ fun y =>
            (congrArg (fun f : K →ᵇ ℝ => f y) hg).symm)
        _ = ∫ y, g y ∂(((liftToClosed K hK ρ hρ).map Subtype.val) : Measure E) :=
          (integral_map measurable_subtype_coe.aemeasurable
            g.continuous.measurable.aestronglyMeasurable).symm
        _ = _ := by rw [map_liftToClosed K hK ρ hρ]
    filter_upwards [ae_integral_tendsto_of_unit_tests μ ν ν₀ hTest g] with ω hω
    simp only [L, L₀, hInt]
    exact hω
  filter_upwards [hL] with ω hω
  have hMapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω
    (continuous_subtype_val : Continuous (Subtype.val : K → E))
  simpa only [L, L₀, map_liftToClosed] using hMapped

end Rhone.Coalescent.PedigreeConditioning
