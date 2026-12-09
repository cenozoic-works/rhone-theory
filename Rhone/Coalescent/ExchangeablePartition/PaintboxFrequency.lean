/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/PaintboxFrequency.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.colourIndicator <-
    Descent.Coalescent.colourIndicator,
    Rhone.Coalescent.ExchangeablePartition.measurable_colourIndicator <-
    Descent.Coalescent.measurable_colourIndicator,
    Rhone.Coalescent.ExchangeablePartition.colourIndicator_le_one <-
    Descent.Coalescent.colourIndicator_le_one,
    Rhone.Coalescent.ExchangeablePartition.integrable_colourIndicator <-
    Descent.Coalescent.integrable_colourIndicator,
    Rhone.Coalescent.ExchangeablePartition.integral_colourIndicator <-
    Descent.Coalescent.integral_colourIndicator,
    Rhone.Coalescent.ExchangeablePartition.tendsto_colourFrequency <-
    Descent.Coalescent.tendsto_colourFrequency,
    Rhone.Coalescent.ExchangeablePartition.paintboxRel_of_colourIndicator <-
    Descent.Coalescent.paintboxRel_of_colourIndicator
  changes: Ported from Lean v4.24.0; renamed namespace; source statements preserved.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PaintboxConstruction
public import Mathlib.Probability.StrongLaw
public import Mathlib.Tactic

/-! # Asymptotic colour frequencies in a paintbox -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*}

/-- Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean: colourIndicator”. -/
noncomputable def colourIndicator (Z : ℕ → Ω → ℕ) (r i : ℕ) : Ω → ℝ :=
  fun ω ↦ if Z i ω = r then (1 : ℝ) else 0

/--
Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean: measurable_colourIndicator”.
-/
theorem measurable_colourIndicator [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} (hZ : ∀ i, Measurable (Z i))
    (r i : ℕ) : Measurable (colourIndicator Z r i) := by
  unfold colourIndicator
  exact measurable_const.ite ((hZ i) (measurableSet_singleton r)) measurable_const

/-- Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean: colourIndicator_le_one”.
-/
theorem colourIndicator_le_one {Z : ℕ → Ω → ℕ} (r i : ℕ) (ω : Ω) :
    ‖colourIndicator Z r i ω‖ ≤ 1 := by
  unfold colourIndicator
  by_cases h : Z i ω = r <;> simp [h]

/--
Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean: integrable_colourIndicator”.
-/
theorem integrable_colourIndicator [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ i, Measurable (Z i)) (r i : ℕ) :
    Integrable (colourIndicator Z r i) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_colourIndicator hZ r i).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω ↦ colourIndicator_le_one r i ω

/--
Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean: integral_colourIndicator”.
-/
theorem integral_colourIndicator [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ i, Measurable (Z i)) (r i : ℕ) :
    ∫ ω, colourIndicator Z r i ω = (ℙ {ω | Z i ω = r}).toReal := by
  have hmeas : MeasurableSet {ω | Z i ω = r} := (hZ i) (measurableSet_singleton r)
  have hind : colourIndicator Z r i = Set.indicator {ω | Z i ω = r} (1 : Ω → ℝ) := by
    funext ω
    simp only [colourIndicator, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [hind, integral_indicator_one hmeas]
  simp [MeasureTheory.measureReal_def]

/--
Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean: tendsto_colourFrequency”. -/
theorem tendsto_colourFrequency [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ i, Measurable (Z i))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j))
    (hident : ∀ i, IdentDistrib (Z i) (Z 0))
    (r : ℕ) :
    ∀ᵐ ω, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, colourIndicator Z r i ω)
      atTop (nhds ((ℙ {ω | Z 0 ω = r}).toReal)) := by
  have hindep' : Pairwise fun i j ↦ IndepFun (colourIndicator Z r i) (colourIndicator Z r j) := by
    intro i j hij
    exact (hindep hij).comp
      (measurable_const.ite (measurable_id (measurableSet_singleton r)) measurable_const)
      (measurable_const.ite (measurable_id (measurableSet_singleton r)) measurable_const)
  have hident' : ∀ i, IdentDistrib (colourIndicator Z r i) (colourIndicator Z r 0) := by
    intro i
    exact (hident i).comp
      (measurable_const.ite (measurable_id (measurableSet_singleton r)) measurable_const)
  have hlaw := ProbabilityTheory.strong_law_ae (X := colourIndicator Z r)
    (integrable_colourIndicator hZ r 0) hindep' hident'
  have hmean := integral_colourIndicator hZ r 0
  filter_upwards [hlaw] with ω hω
  rw [← hmean]
  exact hω

/-- Source: sauers2026_descent, “Descent/Coalescent/PaintboxFrequency.lean:
paintboxRel_of_colourIndicator”. -/
theorem paintboxRel_of_colourIndicator {Z : ℕ → Ω → ℕ} {r i j : ℕ} (ω : Ω) (hr : 1 ≤ r)
    (hi : colourIndicator Z r i ω = 1) (hj : colourIndicator Z r j ω = 1) :
    (paintboxRel (fun s ↦ Z s ω)).r i j := by
  have hZi : Z i ω = r := by
    by_contra h
    simp only [colourIndicator, ite_eq_right h] at hi
    exact absurd hi (by norm_num)
  have hZj : Z j ω = r := by
    by_contra h
    simp only [colourIndicator, ite_eq_right h] at hj
    exact absurd hj (by norm_num)
  exact paintboxRel_of_eq (Z := fun s ↦ Z s ω) (hZi.trans hZj.symm) (by simpa [hZi] using hr)

end Rhone.Coalescent.ExchangeablePartition
