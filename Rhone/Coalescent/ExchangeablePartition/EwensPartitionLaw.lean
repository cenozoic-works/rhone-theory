/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.InfiniteEwensExchangeability

/-! # Characterization and finite sampling of the infinite Ewens partition law -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition
attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/--
Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 1.3.1, Thm 1.6, pp. 17–19. -/
theorem infiniteEwensLaw_finiteSampling {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (e : Fin n ↪ ℕ) :
    (infiniteEwensLaw hθ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
      (crpPartition hθ n).toMeasure := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin n => (i : ℕ)) e Fin.val_injective e.injective
  have heq : (fun R : EInf => finitePartitionOfSetoid (Setoid.comap e R)) =
      finitePartitionRestriction n ∘ permAction σ.symm := by
    funext R
    unfold finitePartitionRestriction
    congr 1
    apply Setoid.ext
    intro i j
    change R.r (e i) (e j) ↔ R.r (σ i) (σ j)
    rw [hσ i, hσ j]
  rw [heq, ← Measure.map_map (measurable_finitePartitionRestriction n)
    (measurable_permAction σ.symm), infiniteEwensLaw_exchangeable,
    infiniteEwensLaw_finiteMarginal]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Thm 1.6, pp. 17–19. -/
theorem ewensPartitionLaw_unique {θ : ℝ} (hθ : 0 < θ) (ν κ : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure)
    (hκ : ∀ n, κ.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) :
    ν = κ :=
  (infiniteEwensLaw_unique hθ ν hν).trans (infiniteEwensLaw_unique hθ κ hκ).symm

/--
Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 1.3.1, Thm 1.6, pp. 17–19. -/
theorem ewensPartitionLaw_sampling {θ : ℝ} (hθ : 0 < θ) (ν : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure)
    {n : ℕ} (e : Fin n ↪ ℕ) :
    ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
      (crpPartition hθ n).toMeasure := by
  rw [infiniteEwensLaw_unique hθ ν hν]
  exact infiniteEwensLaw_finiteSampling hθ e

/--
Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 1.3.1, Thm 1.6, pp. 17–19. -/
theorem infiniteEwensLaw_existsUnique {θ : ℝ} (hθ : 0 < θ) :
    ∃! ν : Measure EInf, IsProbabilityMeasure ν ∧
      (∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) ∧
      (∀ σ : Equiv.Perm ℕ, ν.map (permAction σ) = ν) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ),
        ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
          (crpPartition hθ n).toMeasure) := by
  refine ⟨infiniteEwensLaw hθ, ⟨infiniteEwensLaw_isProbabilityMeasure hθ,
    infiniteEwensLaw_finiteMarginal hθ, infiniteEwensLaw_exchangeable hθ,
    fun _ e => infiniteEwensLaw_finiteSampling hθ e⟩, ?_⟩
  intro ν hν
  exact infiniteEwensLaw_unique hθ ν hν.2.1

end Rhone.Coalescent
