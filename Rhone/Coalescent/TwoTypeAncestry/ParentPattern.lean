/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.BackwardChain

/-! # Rectangle bounds for a specific finite typed parent pattern -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory TwoTypeCapture TwoTypeLineageState
open scoped ENNReal

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

theorem blockParentMeasure_high_singleton (j : Fin (N + 1)) (hj₀ : 0 < j.val)
    (hjN : j.val < N) (b : Bool) (a : Fin j.val) :
    (blockParentMeasure hN j w ρ ε hw hρ hε b).real {Sum.inr a} =
      (posteriorHigh j hw hρ hε b : ℝ) / (j.val : ℝ) := by
  let p := posteriorHigh j hw hρ hε b
  have hh : (Sum.inr : Fin j.val → ParentId j) ⁻¹' {Sum.inr a} = {a} := by ext; simp
  have hl : (Sum.inl : Fin (N - j.val) → ParentId j) ⁻¹' {Sum.inr a} = ∅ := by ext; simp
  rw [blockParentMeasure, dite_eq_right hj₀.ne', dite_eq_right hjN.ne, measureReal_def,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    highParentIdentity, lowParentIdentity,
    Measure.map_apply measurable_inr (measurableSet_singleton _),
    Measure.map_apply measurable_inl (measurableSet_singleton _), hh, hl, measure_empty,
    mul_zero, add_zero]
  change (ENNReal.ofReal (p : ℝ) * uniformParent j.val hj₀ {a}).toReal = _
  rw [uniformParent_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

theorem blockParentMeasure_low_class (j : Fin (N + 1)) (hj₀ : 0 < j.val)
    (hjN : j.val < N) (b : Bool) :
    (blockParentMeasure hN j w ρ ε hw hρ hε b).real {a | a.isRight = false} =
      1 - (posteriorHigh j hw hρ hε b : ℝ) := by
  let p := posteriorHigh j hw hρ hε b
  have hh : (Sum.inr : Fin j.val → ParentId j) ⁻¹' {a | a.isRight = false} = ∅ := by ext; simp
  have hl : (Sum.inl : Fin (N - j.val) → ParentId j) ⁻¹' {a | a.isRight = false} = Set.univ := by
    ext
    simp
  rw [blockParentMeasure, dite_eq_right hj₀.ne', dite_eq_right hjN.ne, measureReal_def,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    highParentIdentity, lowParentIdentity,
    Measure.map_apply measurable_inr MeasurableSet.of_discrete,
    Measure.map_apply measurable_inl MeasurableSet.of_discrete, hh, hl, measure_empty,
    mul_zero, zero_add, measure_univ, mul_one,
    ENNReal.toReal_ofReal (sub_nonneg.2 p.property.2)]

theorem conditionalRow_real_ge_parentPattern (j : Fin (N + 1)) (x y : TwoTypeLineageState N α)
    (U : {B // B ∈ x.partition.parts} → Set (ParentId j))
    (hforce : ∀ a, (∀ B, a B ∈ U B) → assignmentOutput j x a = y) :
    (∏ B : {B // B ∈ x.partition.parts},
        (blockParentMeasure hN j w ρ ε hw hρ hε (decide (B.val ∈ x.highBlocks))).real (U B)) ≤
      (conditionalRow hN w ρ ε hw hρ hε j x).real {y} := by
  let μ := parentAssignments hN w ρ ε hw hρ hε j x
  have hm (B : {B // B ∈ x.partition.parts}) :
      IsProbabilityMeasure (blockParentMeasure hN j w ρ ε hw hρ hε
        (decide (B.val ∈ x.highBlocks))) := blockParentMeasure_probability _ _ _ _ _ _ _ _ _
  have hμ : μ.real (Set.pi Set.univ U) =
      ∏ B : {B // B ∈ x.partition.parts},
        (blockParentMeasure hN j w ρ ε hw hρ hε (decide (B.val ∈ x.highBlocks))).real (U B) := by
    unfold μ parentAssignments
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [← hμ, conditionalRow, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro a ha
  exact hforce a fun B => ha B (Set.mem_univ _)

end Rhone.MarkovChain.TwoTypeAugmented
