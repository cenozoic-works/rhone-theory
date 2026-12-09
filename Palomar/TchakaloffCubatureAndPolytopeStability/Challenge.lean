/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Tchakaloff cubature, quantitative polytope stability, relative-interior barycenters, and Erlang approximation -/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Probability

/-! ## Part 1: Compact and measurable-carrier Tchakaloff cubature -/

section CompactConvexCubature

open Finset MeasureTheory
open scoped ENNReal NNReal

variable {X E : Type*} [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "N" => Module.finrank ℝ E + 1

theorem isCompact_convexHull_range_of_continuous [TopologicalSpace X] [CompactSpace X]
    (f : X → E) (hf : Continuous f) : IsCompact (convexHull ℝ (Set.range f)) := by
  sorry

theorem exists_finite_cubature_of_continuous [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompleteSpace E] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → E) (hf : Continuous f) :
    ∃ (x : Fin N → X) (w : Fin N → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • f (x i)) = ∫ p, f p ∂μ := by
  sorry

end CompactConvexCubature

section MeasurableCarrierCubature

open Finset MeasureTheory Set
open scoped ENNReal NNReal

theorem integral_mem_convexHull_of_ae_mem
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → E) (hI : Integrable f μ) (s : Set E) (hs : ∀ᵐ x ∂μ, f x ∈ s) :
    (∫ x, f x ∂μ) ∈ convexHull ℝ s := by
  sorry

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "N" => Module.finrank ℝ E + 1

theorem exists_positive_cubature_of_integrable_ae_mem
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (hI : Integrable f μ)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ (n : ℕ), n ≤ N ∧ ∃ (x : Fin n → s) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • f (x i)) = ∫ p, f p ∂μ := by
  sorry

theorem exists_finite_measure_cubature_of_integrableOn
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → E)
    {s : Set X} (hs : MeasurableSet s) (hI : IntegrableOn f s μ) :
    ∃ (n : ℕ), n ≤ N ∧ ∃ (x : Fin n → s) (w : Fin n → ℝ≥0),
      (∀ i, 0 < w i) ∧ (∑ i, (w i : ℝ)) = μ.real s ∧
        (∑ i, (w i : ℝ) • f (x i)) = ∫ p in s, f p ∂μ := by
  sorry

end MeasurableCarrierCubature

end Rhone.Probability

namespace Rhone.Algebra.FinitePanelGeometry

/-! ## Part 2: Polytope stability, relative-interior matching, and full-support barycenters -/

section StablePolytope

open Set Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ball_subset_convexHull_of_vertex_perturbation {ι : Type*} [Finite ι]
    (p q : ι → E) (m : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball m r ⊆ convexHull ℝ (range p))
    (hclose : ∀ i, ‖q i - p i‖ ≤ r / 4) :
    Metric.ball m (r / 4) ⊆ convexHull ℝ (range q) := by
  sorry

theorem exists_finite_inscribed_polytope [FiniteDimensional ℝ E]
    {s : Set E} {m : E} (hm : m ∈ interior (convexHull ℝ s)) :
    ∃ t : Finset E, (↑t : Set E) ⊆ s ∧ m ∈ interior (convexHull ℝ (↑t : Set E)) := by
  sorry

theorem curve_eventually_exists_positive_exact_match [FiniteDimensional ℝ E]
    {α : Type*} (p : α → E) (q : ℕ → α → E) {m : E}
    (hm : m ∈ interior (convexHull ℝ (range p)))
    (hq : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (p x))) :
    ∀ᶠ n in atTop, ∃ (t : Finset E) (w : E → ℝ), (↑t : Set E) ⊆ range (q n) ∧
      t.Nonempty ∧ t.card ≤ Module.finrank ℝ E + 1 ∧ (∀ y ∈ t, 0 < w y) ∧
      ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = m := by
  sorry

end StablePolytope

section RelativeInterior

open Set Filter
open scoped Topology BigOperators

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem relativeInterior_eventually_exists_positive_exact_match (p : α → E)
    (q : ℕ → α → E) {m : E}
    (hm : m ∈ intrinsicInterior ℝ (convexHull ℝ (range p)))
    (hqspan : ∀ n x, q n x ∈ affineSpan ℝ (range p))
    (hq : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (p x))) :
    ∀ᶠ n in atTop, ∃ (t : Finset E) (w : E → ℝ), (↑t : Set E) ⊆ range (q n) ∧
      t.Nonempty ∧ t.card ≤ Module.finrank ℝ E + 1 ∧ (∀ y ∈ t, 0 < w y) ∧
      ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = m := by
  sorry

end RelativeInterior

section FullSupportBarycenter

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace α] [MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

theorem integral_mem_relativeInterior_convexHull_of_fullSupport
    [OpensMeasurableSpace α] (p : α → E) (hp : Continuous p) (hpi : Integrable p μ) :
    (∫ x, p x ∂μ) ∈ intrinsicInterior ℝ (convexHull ℝ (range p)) := by
  sorry

theorem boundedContinuous_expectation_approximants_exact_match
    [OpensMeasurableSpace α] (p : α →ᵇ E) (ν : ℕ → α → Measure α)
    [∀ n x, IsProbabilityMeasure (ν n x)]
    (hν : ∀ x, Tendsto (fun n => ∫ y, p y ∂ν n x) atTop (𝓝 (p x))) :
    ∀ᶠ n in atTop, ∃ (t : Finset E) (w : E → ℝ),
      (↑t : Set E) ⊆ range (fun x => ∫ y, p y ∂ν n x) ∧
      t.Nonempty ∧ t.card ≤ Module.finrank ℝ E + 1 ∧ (∀ y ∈ t, 0 < w y) ∧
      ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = ∫ x, p x ∂μ := by
  sorry

end FullSupportBarycenter

end Rhone.Algebra.FinitePanelGeometry

namespace Rhone.Algebra.Identifiability.ErlangApproximation

/-! ## Part 3: Erlang-transform rational-power interpolation -/

section ErlangApproximation

open Set Filter
open scoped Topology BigOperators

abbrev PositiveTime := {t : ℝ // 0 < t}

noncomputable def atomFeature {d : ℕ} (s : Fin d → ℝ) (t : PositiveTime) : Fin d → ℝ :=
  fun i => Real.exp (-s i * t)

noncomputable def powerFeature {d : ℕ} (s : Fin d → ℝ) (n : ℕ) (t : PositiveTime) : Fin d → ℝ :=
  fun i => (1 + s i * t / (n+2 : ℕ))⁻¹ ^ (n+2)

theorem eventually_positive_power_match {d : ℕ} (s : Fin d → ℝ) {m : Fin d → ℝ}
    (hm : m ∈ interior (convexHull ℝ (range (atomFeature s)))) :
    ∀ᶠ n in atTop, ∃ (t : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ),
      (↑t : Set (Fin d → ℝ)) ⊆ range (powerFeature s n) ∧
      t.Nonempty ∧ t.card ≤ d+1 ∧ (∀ y ∈ t, 0 < w y) ∧
      ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = m := by
  sorry

theorem eventually_positive_rate_power_match {d : ℕ} (s : Fin d → ℝ)
    (hs : ∀ i, 0 ≤ s i) {m : Fin d → ℝ}
    (hm : m ∈ interior (convexHull ℝ (range (atomFeature s)))) :
    ∀ᶠ n in atTop, ∃ (t : Finset (Fin d → ℝ)) (w r : (Fin d → ℝ) → ℝ),
      t.Nonempty ∧ t.card ≤ d+1 ∧ (∀ y ∈ t, 0 < w y) ∧ (∀ y ∈ t, 0 < r y) ∧
      ∑ y ∈ t, w y = 1 ∧
      ∀ i, ∑ y ∈ t, w y * (r y / (r y + s i)) ^ (n+2) = m i := by
  sorry

end ErlangApproximation

end Rhone.Algebra.Identifiability.ErlangApproximation
