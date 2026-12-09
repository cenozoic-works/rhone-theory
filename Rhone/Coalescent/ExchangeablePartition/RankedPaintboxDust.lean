/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.RankedPaintbox

/-! # Singleton bounds for ranked paintbox mixtures -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem measurableSet_singletonBlockZero :
    MeasurableSet {R : EInf | ∀ j : ℕ, j ≠ 0 → ¬ R.r 0 j} := by
  have heq : {R : EInf | ∀ j : ℕ, j ≠ 0 → ¬ R.r 0 j} =
      ⋂ j : ℕ, {R : EInf | ¬ R.r 0 (j + 1)} := by
    ext R
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j => h (j + 1) (Nat.succ_ne_zero j),
      fun h j hj => by
        cases j with
        | zero => exact (hj rfl).elim
        | succ j => exact h j⟩
  rw [heq]
  exact MeasurableSet.iInter (fun j => measurable_not_rel 0 (j + 1))

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10. -/
theorem dust_le_paintboxLaw_singletonBlockZero (p : PMF ℕ) :
    p 0 ≤ paintboxLaw p {R : EInf | ∀ j : ℕ, j ≠ 0 → ¬ R.r 0 j} := by
  rw [paintboxLaw, colouringPartitionLaw,
    Measure.map_apply (measurable_paintboxRel (fun i => measurable_pi_apply i))
      measurableSet_singletonBlockZero]
  calc
    p 0 = iidColourMeasure p ((fun z : ℕ → ℕ => z 0) ⁻¹' {0}) := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
        iidColourMeasure_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    _ ≤ _ := by
      apply measure_mono
      intro z hz
      change ∀ j : ℕ, j ≠ 0 → ¬ (paintboxRel z).r 0 j
      intro j hj
      exact paintboxRel_zero hz (Ne.symm hj)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10, Thm 1.1, p. 10. -/
theorem lintegral_dust_le_rankedPaintboxMixture_singletonBlockZero (ν : Measure RankedMass) :
    (∫⁻ s, s.1 0 ∂ν) ≤
      rankedPaintboxMixture ν {R : EInf | ∀ j : ℕ, j ≠ 0 → ¬ R.r 0 j} := by
  rw [rankedPaintboxMixture_apply ν _ measurableSet_singletonBlockZero]
  exact lintegral_mono fun s => dust_le_paintboxLaw_singletonBlockZero s.1

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8–10, Thm 1.1, p. 10. -/
theorem rankedPaintboxMixture_ae_dust_eq_zero (ν : Measure RankedMass)
    (h : rankedPaintboxMixture ν {R : EInf | ∀ j : ℕ, j ≠ 0 → ¬ R.r 0 j} = 0) :
    ∀ᵐ s ∂ν, s.1 0 = 0 := by
  have hle := lintegral_dust_le_rankedPaintboxMixture_singletonBlockZero ν
  rw [h] at hle
  exact (lintegral_eq_zero_iff (measurable_rankedMass_apply 0)).mp (le_antisymm hle bot_le)

end Rhone.Coalescent.ExchangeablePartition
