/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensPartitionLaw
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintboxConverse

/-! # Characterization of the ranked directing law of the infinite Ewens partition -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, Thm 1.1, p. 10, Thm 1.6, p. 19. -/
theorem ewens_rankedPaintbox_existsUnique {θ : ℝ} (hθ : 0 < θ) :
    ∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧
      ∀ (n : ℕ) (e : Fin n ↪ ℕ),
        (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
          (crpPartition hθ n).toMeasure := by
  let : IsProbabilityMeasure (infiniteEwensLaw hθ) := infiniteEwensLaw_isProbabilityMeasure hθ
  obtain ⟨ρ, hρ, huniq⟩ :=
    kingman_ranked_paintbox_existsUnique (infiniteEwensLaw hθ)
      (infiniteEwensLaw_exchangeable hθ)
  refine ⟨ρ, ⟨hρ.1, ?_⟩, ?_⟩
  · intro n e
    rw [hρ.2]
    exact infiniteEwensLaw_finiteSampling hθ e
  · intro ν hν
    refine huniq ν ⟨hν.1, infiniteEwensLaw_unique hθ _ ?_⟩
    intro n
    exact hν.2 n ⟨Fin.val, Fin.val_injective⟩

end Rhone.Coalescent
