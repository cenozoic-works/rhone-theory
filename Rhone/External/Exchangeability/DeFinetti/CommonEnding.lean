/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/CommonEnding.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.conditional_iid_from_directing_measure <- Exchangeability.DeFinetti.CommonEnding.conditional_iid_from_directing_measure, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    _private.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.0.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.prod_indicators_eq_indicator_intersection <- _private.Exchangeability.DeFinetti.CommonEnding.0.Exchangeability.DeFinetti.CommonEnding.prod_indicators_eq_indicator_intersection, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.measure_eq_of_agree_on_pi_system <- Exchangeability.DeFinetti.CommonEnding.measure_eq_of_agree_on_pi_system, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    _private.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.0.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.map_coords_isProbabilityMeasure <- _private.Exchangeability.DeFinetti.CommonEnding.0.Exchangeability.DeFinetti.CommonEnding.map_coords_isProbabilityMeasure, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    _private.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.0.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.bind_pi_isProbabilityMeasure <- _private.Exchangeability.DeFinetti.CommonEnding.0.Exchangeability.DeFinetti.CommonEnding.bind_pi_isProbabilityMeasure, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    _private.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.0.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.measure_via_indicator_integral <- _private.Exchangeability.DeFinetti.CommonEnding.0.Exchangeability.DeFinetti.CommonEnding.measure_via_indicator_integral, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    _private.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.0.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.product_measure_on_rectangle <- _private.Exchangeability.DeFinetti.CommonEnding.0.Exchangeability.DeFinetti.CommonEnding.product_measure_on_rectangle, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.fidi_eq_avg_product <- Exchangeability.DeFinetti.CommonEnding.fidi_eq_avg_product, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.bind_pi_apply <- Exchangeability.DeFinetti.CommonEnding.bind_pi_apply, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
    _private.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.0.Rhone.Coalescent.External.Exchangeability.DeFinetti.CommonEnding.rectangle_as_pi_measurable <- _private.Exchangeability.DeFinetti.CommonEnding.0.Exchangeability.DeFinetti.CommonEnding.rectangle_as_pi_measurable [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/CommonEnding.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean”.
-/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.ConditionallyIID
public import Rhone.External.Exchangeability.Tail.TailSigma
public import Rhone.External.Exchangeability.PathSpace.Shift
public import Rhone.External.Exchangeability.Probability.MeasureKernels
/-! # Imported exchangeability: DeFinetti / CommonEnding -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
namespace Exchangeability.DeFinetti.CommonEnding
open _root_.MeasureTheory _root_.ProbabilityTheory
open Exchangeability.PathSpace (shift shift_measurable IsShiftInvariant isShiftInvariant_iff)
open scoped BigOperators
open _root_.Set
open Exchangeability
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
prod_indicators_eq_indicator_intersection”. -/
private lemma prod_indicators_eq_indicator_intersection {Ω α : Type*} {m : ℕ} (X : ℕ → Ω → α)
    (k : Fin m → ℕ) (B : Fin m → Set α) :
    (fun ω : Ω => ∏ i : Fin m,
      ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)))
      = Set.indicator {ω | ∀ i : Fin m, X (k i) ω ∈ B i} (fun _ => 1) := by
  classical
  set E := {ω | ∀ i : Fin m, X (k i) ω ∈ B i}
  funext ω
  by_cases hω : ω ∈ E
  · have h1 : ∀ i, (B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω) = 1 := by
      intro i
      have Hi : X (k i) ω ∈ B i := by simpa [E] using (hω i)
      simp [Set.indicator_of_mem Hi]
    have : ∀ i : Fin m,
        ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) = 1 := by
      intro i; simp [h1 i]
    have hprod :
        ∏ i : Fin m,
            ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) = 1 := by
      simp [this]
    rw [Set.indicator_of_mem hω, hprod]
  · have hzero : ∃ j : Fin m,
        ENNReal.ofReal ((B j).indicator (fun _ => (1 : ℝ)) (X (k j) ω)) = 0 := by
      have : ¬∀ i : Fin m, X (k i) ω ∈ B i := by simpa [E] using hω
      rcases not_forall.mp this with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      simp [Set.indicator, hj]
    rcases hzero with ⟨j, hj⟩
    have hjmem : (j : Fin m) ∈ (Finset.univ : Finset (Fin m)) := by simp
    have hprod :
        ∏ i : Fin m,
            ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) = 0 :=
      Finset.prod_eq_zero hjmem hj
    simpa [Set.indicator, hω, hprod]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
measure_via_indicator_integral”. -/
private lemma measure_via_indicator_integral (μ : Measure Ω) (X : ℕ → Ω → α)
    (hX_meas : ∀ i, Measurable (X i)) (m : ℕ) (k : Fin m → ℕ)
    (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    μ {ω | ∀ i, X (k i) ω ∈ B i}
      = ∫⁻ ω, ∏ i : Fin m,
          ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) ∂μ := by
  classical
  set E := {ω | ∀ i : Fin m, X (k i) ω ∈ B i}
  have hEvtMeas : MeasurableSet E := by
    have : E = ⋂ i : Fin m, {ω | X (k i) ω ∈ B i} := by ext ω; simp [E]
    rw [this]
    change MeasurableSet (⋂ i : Fin m, X (k i) ⁻¹' B i)
    exact MeasurableSet.iInter fun i => (hX_meas (k i)) (hB i)
  have hProdEqIndicator := @prod_indicators_eq_indicator_intersection Ω α m X k B
  have hlin := lintegral_indicator (μ := μ) (s := E) (f := fun _ => 1) hEvtMeas
  have hconst := lintegral_const (μ := μ.restrict E) (c := 1)
  have hconst' : ∫⁻ ω, 1 ∂μ.restrict E = μ E := by
    simp [Measure.restrict_apply, hconst]
  have hμE : μ E = ∫⁻ ω, E.indicator (fun _ => 1) ω ∂μ := by
    simpa [hconst'] using hlin.symm
  rw [hμE, ← hProdEqIndicator]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
product_measure_on_rectangle”. -/
private lemma product_measure_on_rectangle {Ω α : Type*} [MeasurableSpace α]
    (ν : Ω → Measure α) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω)) (m : ℕ)
    (B : Fin m → Set α) (ω : Ω) :
    ∏ i : Fin m, ν ω (B i)
      = (Measure.pi fun _i : Fin m => ν ω) {x : Fin m → α | ∀ i, x i ∈ B i} := by
  have : IsProbabilityMeasure (ν ω) := hν_prob ω
  have set_eq : {x : Fin m → α | ∀ i, x i ∈ B i} = Set.univ.pi fun i => B i := by
    ext x; simp [Set.pi]
  rw [set_eq, Measure.pi_pi]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
fidi_eq_avg_product”. -/
lemma fidi_eq_avg_product {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (hX_meas : ∀ i, Measurable (X i))
    (ν : Ω → Measure α) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (_hν_meas : ∀ s, MeasurableSet s → Measurable (fun ω => ν ω s))
    (m : ℕ) (k : Fin m → ℕ) (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (h_bridge :
      ∫⁻ ω, ∏ i : Fin m,
          ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) ∂μ
        = ∫⁻ ω, ∏ i : Fin m, ν ω (B i) ∂μ) :
    μ {ω | ∀ i, X (k i) ω ∈ B i} =
      ∫⁻ ω, (Measure.pi fun _ : Fin m => ν ω) {x | ∀ i, x i ∈ B i} ∂μ := by
  have lhs_eq := measure_via_indicator_integral μ X hX_meas m k B hB
  have rhs_eq : ∫⁻ ω, ∏ i : Fin m, ν ω (B i) ∂μ
      = ∫⁻ ω, (Measure.pi fun i : Fin m => ν ω) {x | ∀ i, x i ∈ B i} ∂μ := by
    congr 1
    funext ω
    exact product_measure_on_rectangle ν hν_prob m B ω
  calc μ {ω | ∀ i, X (k i) ω ∈ B i}
      = ∫⁻ ω, ∏ i : Fin m,
          ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) ∂μ := lhs_eq
    _ = ∫⁻ ω, ∏ i : Fin m, ν ω (B i) ∂μ := h_bridge
    _ = ∫⁻ ω, (Measure.pi fun i : Fin m => ν ω) {x | ∀ i, x i ∈ B i} ∂μ := rhs_eq
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
bind_pi_apply”. -/
lemma bind_pi_apply {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Ω → Measure α) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ s, MeasurableSet s → Measurable (fun ω => ν ω s))
    (m : ℕ) (B : Set (Fin m → α)) (hB : MeasurableSet B) :
    (μ.bind fun ω => Measure.pi fun _ : Fin m => ν ω) B =
      ∫⁻ ω, (Measure.pi fun _ : Fin m => ν ω) B ∂μ := by
  have h_ae_meas : AEMeasurable (fun ω => Measure.pi fun _ : Fin m => ν ω) μ :=
    aemeasurable_measure_pi ν hν_prob hν_meas
  exact Measure.bind_apply hB h_ae_meas
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
measure_eq_of_agree_on_pi_system”. -/
lemma measure_eq_of_agree_on_pi_system {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Set (Set Ω)) (hC_pi : IsPiSystem C)
    (hC_gen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom C)
    (h_agree : ∀ s ∈ C, μ s = ν s) :
    μ = ν := by
  have h_univ : μ Set.univ = ν Set.univ := by
    by_cases h : Set.univ ∈ C
    · exact h_agree Set.univ h
    · simp [measure_univ]
  exact ext_of_generate_finite C hC_gen hC_pi h_agree h_univ
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
map_coords_isProbabilityMeasure”. -/
private lemma map_coords_isProbabilityMeasure {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (hX_meas : ∀ i, Measurable (X i)) (m : ℕ) (k : Fin m → ℕ) :
    IsProbabilityMeasure (Measure.map (fun ω i => X (k i) ω) μ) := by
  have h_meas : Measurable (fun ω i => X (k i) ω) := by
    fun_prop
  exact ⟨by rw [Measure.map_apply h_meas MeasurableSet.univ]; simp⟩
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
bind_pi_isProbabilityMeasure”. -/
private lemma bind_pi_isProbabilityMeasure {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Ω → Measure α) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ s, MeasurableSet s → Measurable (fun ω => ν ω s)) (m : ℕ) :
    IsProbabilityMeasure (μ.bind fun ω => Measure.pi fun _ : Fin m => ν ω) := by
  constructor
  have h_ae_meas : AEMeasurable (fun ω => Measure.pi fun _ : Fin m => ν ω) μ :=
    aemeasurable_measure_pi ν hν_prob hν_meas
  rw [Measure.bind_apply .univ h_ae_meas]
  simp [measure_univ]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
rectangle_as_pi_measurable”. -/
private lemma rectangle_as_pi_measurable (m : ℕ) (B : Fin m → Set α)
    (hB_meas : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {x : Fin m → α | ∀ i, x i ∈ B i} := by
  have : {x : Fin m → α | ∀ i, x i ∈ B i} = Set.univ.pi fun i => B i := by
    ext x; simp [Set.pi]
  rw [this]
  exact MeasurableSet.univ_pi hB_meas
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/CommonEnding.lean:
conditional_iid_from_directing_measure”. -/
theorem conditional_iid_from_directing_measure
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α)
    (hX_meas : ∀ i, Measurable (X i))
    (ν : Ω → Measure α)
    (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ s, MeasurableSet s → Measurable (fun ω => ν ω s))
    (h_bridge : ∀ {m : ℕ} (k : Fin m → ℕ), Function.Injective k → ∀ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) →
        ∫⁻ ω, ∏ i : Fin m,
            ENNReal.ofReal ((B i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)) ∂μ
          = ∫⁻ ω, ∏ i : Fin m, ν ω (B i) ∂μ) :
    ConditionallyIID μ X := by
      use ν, hν_prob, hν_meas
      intro m k hk_strict
      let μ_map := Measure.map (fun ω i => X (k i) ω) μ
      let μ_bind := μ.bind fun ω => Measure.pi fun _ : Fin m => ν ω
      have h_map_prob : IsProbabilityMeasure μ_map :=
        map_coords_isProbabilityMeasure X hX_meas m k
      have h_bind_prob : IsProbabilityMeasure μ_bind :=
        bind_pi_isProbabilityMeasure ν hν_prob hν_meas m
      let C : Set (Set (Fin m → α)) := {S | ∃ (B : Fin m → Set α),
        (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}}
      have hC_pi : IsPiSystem C := rectangles_isPiSystem
      have hC_gen : (inferInstance : MeasurableSpace (Fin m → α)) =
          MeasurableSpace.generateFrom C := rectangles_generate_pi_sigma
      apply measure_eq_of_agree_on_pi_system μ_map μ_bind C hC_pi hC_gen
      intro S hS
      obtain ⟨B, hB_meas, rfl⟩ := hS
      have lhs_eq : μ_map {x | ∀ i, x i ∈ B i} = μ {ω | ∀ i, X (k i) ω ∈ B i} := by
        have hB := rectangle_as_pi_measurable m B hB_meas
        exact Measure.map_apply (by fun_prop) hB
      have rhs_eq : μ_bind {x | ∀ i, x i ∈ B i} =
          ∫⁻ ω, (Measure.pi fun i : Fin m => ν ω) {x | ∀ i, x i ∈ B i} ∂μ := by
        have hB := rectangle_as_pi_measurable m B hB_meas
        exact bind_pi_apply ν hν_prob hν_meas m _ hB
      rw [lhs_eq, rhs_eq]
      exact fidi_eq_avg_product X hX_meas ν hν_prob hν_meas m k B hB_meas
        (h_bridge (k := k) hk_strict.injective (B := B) hB_meas)
end Exchangeability.DeFinetti.CommonEnding
end
end Rhone.Coalescent.External
