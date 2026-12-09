/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.JointEval
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Finite-dimensional convergence at integrated observation times -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory Topology External.RandomTrees.Skorokhod

variable {T : ℝ} {S : Type*} [Fintype S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

omit [Fintype S] [MeasurableSpace S] [BorelSpace S] [BorelSpace (D T S)] in
theorem tendsto_pathCylinder_of_orderedFDD
    (μ : ℕ → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 (ν.toMeasure.real {p | ∀ i, p (t i) = z i})))
    {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T) (z : Fin m → S) :
    Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
      (𝓝 (ν.toMeasure.real {p | ∀ i, p (t i) = z i})) := by
  let σ := Tuple.sort t
  have h := hfdd (t ∘ σ) (Tuple.monotone_sort t) (z ∘ σ)
  have he : {p : D T S | ∀ i, p ((t ∘ σ) i) = (z ∘ σ) i} =
      {p : D T S | ∀ i, p (t i) = z i} := by
    ext p
    constructor
    · intro hp i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact hp j
    · exact fun hp i => hp (σ i)
  rwa [he] at h

omit [Fintype S] in
theorem measurable_pathObservationScore {m : ℕ} [Finite S]
    (hT : 0 ≤ T) (g : (Fin m → S) → ℝ) :
    Measurable (fun z : D T S × (Fin m → Set.Icc (0 : ℝ) T) => g (fun i => z.1 (z.2 i))) := by
  have hg : Measurable g := Measurable.of_discrete
  exact hg.comp (Measurable.of_eval fun i =>
    (measurable_skorokhod_jointEval_finite hT).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem integral_pathObservationScore_eq_sum (μ : ProbabilityMeasure (D T S))
    {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T) (g : (Fin m → S) → ℝ) :
    (∫ p, g (fun i => p (t i)) ∂μ.toMeasure) =
      ∑ z : Fin m → S, μ.toMeasure.real {p | ∀ i, p (t i) = z i} * g z := by
  let E (p : D T S) (i : Fin m) := p (t i)
  have hE : Measurable E := Measurable.of_eval fun i => measurable_skorokhod_eval_finite _
  have hg : Measurable g := Measurable.of_discrete
  rw [← integral_map hE.aemeasurable hg.aestronglyMeasurable, integral_fintype]
  · apply sum_congr rfl
    intro z _
    rw [smul_eq_mul, map_measureReal_apply hE (measurableSet_singleton _)]
    have he : E ⁻¹' ({z} : Set (Fin m → S)) = {p | ∀ i, p (t i) = z i} := by
      ext p
      simp [E, funext_iff]
    rw [he]
  · exact Integrable.of_finite

omit [Fintype S] in
theorem tendsto_integral_pathObservationScore [Finite S]
    (μ : ℕ → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 (ν.toMeasure.real {p | ∀ i, p (t i) = z i})))
    {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T) (g : (Fin m → S) → ℝ) :
    Tendsto (fun N => ∫ p, g (fun i => p (t i)) ∂(μ N).toMeasure) atTop
      (𝓝 (∫ p, g (fun i => p (t i)) ∂ν.toMeasure)) := by
  let := Fintype.ofFinite S
  simp only [integral_pathObservationScore_eq_sum]
  exact tendsto_finsetSum _ fun z _ => (tendsto_pathCylinder_of_orderedFDD μ ν hfdd t z).mul_const _

omit [Fintype S] in
theorem tendsto_integrated_pathObservationScore [Finite S]
    (hT : 0 ≤ T) (μ : ℕ → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 (ν.toMeasure.real {p | ∀ i, p (t i) = z i})))
    {m : ℕ} (κ : Measure (Fin m → Set.Icc (0 : ℝ) T)) [IsFiniteMeasure κ]
    (g : (Fin m → S) → ℝ) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    Tendsto (fun N => ∫ t, ∫ p, g (fun i => p (t i)) ∂(μ N).toMeasure ∂κ) atTop
      (𝓝 (∫ t, ∫ p, g (fun i => p (t i)) ∂ν.toMeasure ∂κ)) := by
  have hmeas := measurable_pathObservationScore hT g
  have hi (N : ℕ) : StronglyMeasurable (fun t : Fin m → Set.Icc (0 : ℝ) T =>
      ∫ p, g (fun i => p (t i)) ∂(μ N).toMeasure) :=
    hmeas.stronglyMeasurable.integral_prod_left'
  have hbound (N : ℕ) (t : Fin m → Set.Icc (0 : ℝ) T) :
      ‖∫ p, g (fun i => p (t i)) ∂(μ N).toMeasure‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := (μ N).toMeasure)
      (f := fun p => g (fun i => p (t i))) (Eventually.of_forall fun _ => hC _)
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun N => (hi N).aestronglyMeasurable) (integrable_const _)
    (fun N => Eventually.of_forall (hbound N))
  exact Eventually.of_forall fun t => tendsto_integral_pathObservationScore μ ν hfdd t g

end Rhone.MarkovChain
