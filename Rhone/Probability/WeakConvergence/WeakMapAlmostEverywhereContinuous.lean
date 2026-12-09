/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Weak convergence under almost-everywhere continuous maps -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology

theorem tendsto_map_of_aeContinuousAt_aeAgree
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → E} {Z : Ω' → E} {Y : ∀ n, Ω n → F} {W : Ω' → F}
    (g : E → F) (h : TendstoInDistribution X atTop Z μ ν)
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hW : AEMeasurable W ν)
    (he : ∀ n, ∀ᵐ w ∂μ n, Y n w = g (X n w))
    (he' : ∀ᵐ w ∂ν, W w = g (Z w))
    (hc : ∀ᵐ w ∂ν, ContinuousAt g (Z w)) :
    TendstoInDistribution Y atTop W μ ν := by
  refine ⟨hY, hW, ?_⟩
  apply tendsto_of_forall_isOpen_le_liminf'
  intro V hV
  let U := interior (g ⁻¹' V)
  have hU : IsOpen U := isOpen_interior
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hU
  have hE : (ν.map W) V = (ν.map Z) U := by
    rw [Measure.map_apply_of_aemeasurable hW hV.measurableSet,
      Measure.map_apply_of_aemeasurable h.aemeasurable_limit hU.measurableSet]
    apply measure_congr
    filter_upwards [hc, he'] with w hw hEq
    apply propext
    change W w ∈ V ↔ Z w ∈ U
    rw [hEq]
    exact ⟨fun hv => mem_interior_iff_mem_nhds.mpr (hw (hV.mem_nhds hv)),
      fun hv => interior_subset (s := g ⁻¹' V) hv⟩
  have hLE : ∀ᶠ n in atTop, ((μ n).map (X n)) U ≤ ((μ n).map (Y n)) V := by
    apply Eventually.of_forall
    intro n
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hU.measurableSet,
      Measure.map_apply_of_aemeasurable (hY n) hV.measurableSet]
    apply measure_mono_ae
    filter_upwards [he n] with w hw hX
    change Y n w ∈ V
    rw [hw]
    exact interior_subset (s := g ⁻¹' V) hX
  exact hE.trans_le (hlim.trans (liminf_le_liminf hLE))

theorem tendsto_map_of_aeContinuousAt_agree
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → E} {Z : Ω' → E} {Y : ∀ n, Ω n → F} {W : Ω' → F}
    (g : E → F) (h : TendstoInDistribution X atTop Z μ ν)
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hW : AEMeasurable W ν)
    (he : ∀ n w, Y n w = g (X n w))
    (he' : ∀ᵐ w ∂ν, W w = g (Z w))
    (hc : ∀ᵐ w ∂ν, ContinuousAt g (Z w)) :
    TendstoInDistribution Y atTop W μ ν :=
  tendsto_map_of_aeContinuousAt_aeAgree g h hY hW
    (fun n => Eventually.of_forall (he n)) he' hc

end Rhone.MarkovChain
