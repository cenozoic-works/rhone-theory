/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensSingleton
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintboxDust

/-! # The Ewens ranked directing law has zero dust -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, Cor. 1.1, p. 11, eq. (8), p. 17, Thm 1.5, pp. 17–18. -/
theorem ewens_directingLaw_ae_dust_eq_zero {θ : ℝ} (hθ : 0 < θ) (ρ : Measure RankedMass)
    (hρ : ∀ (n : ℕ) (e : Fin n ↪ ℕ),
      (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
        (crpPartition hθ n).toMeasure) :
    ∀ᵐ s ∂ρ, s.1 0 = 0 := by
  have hmix : rankedPaintboxMixture ρ = infiniteEwensLaw hθ := by
    apply infiniteEwensLaw_unique hθ
    intro n
    exact hρ n ⟨Fin.val, Fin.val_injective⟩
  apply rankedPaintboxMixture_ae_dust_eq_zero
  rw [hmix]
  exact infiniteEwensLaw_singleton_zero hθ

end Rhone.Coalescent
