/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.DyadicStoppingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # A measurable modification of almost surely càdlàg trajectories -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open scoped NNReal

theorem exists_measurable_cadlag_modification {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {μ : Measure Ω} {X : ℝ≥0 → Ω → S} (c : S)
    (hX : ∀ t, AEMeasurable (X t) μ)
    (hC : ∀ᵐ p ∂μ, IsCadlag (fun t => X t p)) :
    ∃ Y : ℝ≥0 → Ω → S, (∀ t, Measurable (Y t)) ∧
      (∀ p, IsCadlag (fun t => Y t p)) ∧ ∀ᵐ p ∂μ, ∀ t, Y t p = X t p := by
  classical
  let grid (i : ℕ × ℕ) : ℝ≥0 := (i.2 : ℝ≥0) / (2 : ℝ≥0) ^ i.1
  let M (i : ℕ × ℕ) := (hX (grid i)).mk (X (grid i))
  have hM (i : ℕ × ℕ) : Measurable (M i) := (hX (grid i)).measurable_mk
  have hEq : ∀ᵐ p ∂μ, ∀ i, X (grid i) p = M i p :=
    ae_all_iff.mpr fun i => (hX (grid i)).ae_eq_mk
  let B : Set Ω := {p | ¬(IsCadlag (fun t => X t p) ∧ ∀ i, X (grid i) p = M i p)}
  have hB : μ B = 0 := ae_iff.mp (hC.and hEq)
  obtain ⟨N, hBN, hN, hNull⟩ := exists_measurable_superset_of_null hB
  let Y (t : ℝ≥0) (p : Ω) := if p ∈ N then c else X t p
  have hGood (p : Ω) (hp : p ∉ N) :
      IsCadlag (fun t => X t p) ∧ ∀ i, X (grid i) p = M i p :=
    of_not_not (fun h => hp (hBN h))
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    let I (m : ℕ) : ℕ × ℕ := (m, ⌈(t : ℝ) * (2 : ℝ) ^ m⌉₊)
    let Z (m : ℕ) (p : Ω) := if p ∈ N then c else M (I m) p
    refine measurable_of_tendsto_metrizable (f := Z)
      (fun m => measurable_const.piecewise hN (hM _)) (tendsto_pi_nhds.mpr ?_)
    intro p
    by_cases hp : p ∈ N
    · simpa only [Z, Y, hp, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
    · have h := hGood p hp
      have hlim := tendsto_comp_of_rightContinuous_of_eventually_ge h.1.isRightContinuous
        (tendsto_dyadicCeilTime t) (Eventually.of_forall fun m => le_dyadicCeilTime m t)
      have hZ (m : ℕ) : Z m p = X (dyadicCeilTime m t) p := by
        rw [show Z m p = M (I m) p by simp [Z, hp], ← h.2 (I m)]
        rfl
      simpa only [Y, hp, ite_false, hZ] using hlim
  · intro p
    by_cases hp : p ∈ N
    · simpa only [Y, hp, ite_true] using (IsCadlag.const (c := c) (X := ℝ≥0))
    · simpa only [Y, hp, ite_false] using (hGood p hp).1
  · have hNae : ∀ᵐ p ∂μ, p ∉ N := ae_iff.mpr (by
      rw [show {p | ¬p ∉ N} = N by ext; simp]
      exact hNull)
    exact hNae.mono fun _ hp t => ite_eq_right hp

end Rhone.MarkovChain
