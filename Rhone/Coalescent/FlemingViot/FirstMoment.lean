/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.Transition

/-! # The neutral Λ-Fleming–Viot frequency preserves its first moment -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

@[simp] theorem lambdaFVMoment_one (Λ : Measure ℝ) (t : ℝ≥0) (x : ℝ) :
    lambdaFVMoment Λ t x 1 = x := by
  have h (π : Finpartition (univ : Finset (Fin 1))) : x ^ π.parts.card = x := by
    have hu : π.parts.card ≤ 1 := by simpa using π.card_parts_le_card
    have hn : π.parts.Nonempty :=
      ⟨π.part 0, π.part_mem.mpr (mem_univ 0)⟩
    have hc : π.parts.card = 1 :=
      le_antisymm hu (Finset.card_pos.mpr hn)
    simp [hc]
  unfold lambdaFVMoment
  simp_rw [h]
  simp

theorem integral_lambdaFVIntervalTransition_id {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc (0 : ℝ) 1) ≠ ⊤) (t : ℝ≥0) (x : Set.Icc (0 : ℝ) 1) :
    ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ∂(lambdaFVIntervalTransition hΛ t x) = x := by
  simpa only [pow_one, lambdaFVMoment_one] using integral_lambdaFVIntervalTransition_pow hΛ t x 1

end Rhone.Coalescent
