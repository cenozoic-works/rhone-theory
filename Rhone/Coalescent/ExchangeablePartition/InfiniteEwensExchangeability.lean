/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.InfiniteEwensPartitions

/-! # Uniqueness and exchangeability of the infinite Ewens law -/

@[expose] public section

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition
attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem finitePartitionRestriction_pullback {m n : ℕ} (h : m ≤ n) (R : EInf) :
    pullbackPartition (Fin.castLEEmb h) (finitePartitionRestriction n R) =
      finitePartitionRestriction m R := by
  apply_fun finpartitionSetoid
  · rw [finpartitionSetoid_pullback]
    simp only [finitePartitionRestriction, finpartitionSetoid_finitePartitionOfSetoid]
    rfl
  · intro P Q hPQ
    simpa only [finitePartitionOfSetoid_finpartitionSetoid] using
      congrArg finitePartitionOfSetoid hPQ

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
noncomputable def partitionObservations (R : EInf) :
    ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n)) :=
  fun n => finitePartitionRestriction n R

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem measurable_partitionObservations : Measurable partitionObservations :=
  Measurable.of_eval measurable_finitePartitionRestriction

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem partitionObservations_compatible (R : EInf) :
    CompatiblePartitionObservations (partitionObservations R) := by
  intro n
  rw [← pullbackPartition_castSucc]
  exact finitePartitionRestriction_pullback (Nat.le_succ n) R

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem infinitePartitionOfObservations_partitionObservations (R : EInf) :
    infinitePartitionOfObservations (partitionObservations R) = R := by
  apply eq_ofCompatible
  intro n
  rw [infinitePartitionOfObservations_restrict _ (partitionObservations_compatible R)]
  exact finpartitionSetoid_finitePartitionOfSetoid _

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem partitionObservations_restrict (I : Finset ℕ) :
    I.restrict ∘ partitionObservations =
      ewensObservationFamily I ∘ finitePartitionRestriction (I.sup id) := by
  funext R i
  exact (finitePartitionRestriction_pullback (Finset.le_sup (f := id) i.property) R).symm

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem infiniteEwensLaw_unique {θ : ℝ} (hθ : 0 < θ) (ν : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) :
    ν = infiniteEwensLaw hθ := by
  have hp : IsProjectiveLimit
      (α := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n)))
      (ν.map partitionObservations) (ewensFiniteFamily hθ) := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_partitionObservations,
      partitionObservations_restrict]
    have hf : Measurable (ewensObservationFamily I) := Measurable.of_discrete
    rw [← Measure.map_map hf (measurable_finitePartitionRestriction _), hν]
    exact PMF.toMeasure_map _ _ hf
  let : ∀ I, IsProbabilityMeasure (ewensFiniteFamily hθ I) :=
    ewensFiniteFamily_isProbabilityMeasure hθ
  have he : ν.map partitionObservations = ewensObservationLaw hθ :=
    hp.unique (ewensObservationLaw_projective hθ)
  have hid : infinitePartitionOfObservations ∘ partitionObservations = id :=
    funext infinitePartitionOfObservations_partitionObservations
  calc
    ν = ν.map (infinitePartitionOfObservations ∘ partitionObservations) := by
      rw [hid, Measure.map_id]
    _ = (ν.map partitionObservations).map infinitePartitionOfObservations :=
      (Measure.map_map measurable_infinitePartitionOfObservations
        measurable_partitionObservations).symm
    _ = infiniteEwensLaw hθ := by rw [he]; rfl

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem finitePartitionRestriction_permAction {n N : ℕ} (σ : Equiv.Perm ℕ)
    (e : Fin n ↪ Fin N) (he : ∀ i, (e i : ℕ) = σ.symm i) (R : EInf) :
    finitePartitionRestriction n (permAction σ R) =
      pullbackPartition e (finitePartitionRestriction N R) := by
  apply_fun finpartitionSetoid
  · rw [finpartitionSetoid_pullback]
    simp only [finitePartitionRestriction, finpartitionSetoid_finitePartitionOfSetoid]
    apply Setoid.ext
    intro a b
    change R.r (σ.symm a) (σ.symm b) ↔ R.r (e a) (e b)
    rw [he a, he b]
  · intro P Q hPQ
    simpa only [finitePartitionOfSetoid_finpartitionSetoid] using
      congrArg finitePartitionOfSetoid hPQ

/-- Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 1.3.1, Thm 1.6, p. 19. -/
theorem infiniteEwensLaw_exchangeable {θ : ℝ} (hθ : 0 < θ) (σ : Equiv.Perm ℕ) :
    (infiniteEwensLaw hθ).map (permAction σ) = infiniteEwensLaw hθ := by
  classical
  apply infiniteEwensLaw_unique hθ
  intro n
  let N : ℕ := Finset.univ.sup (fun i : Fin n => σ.symm i) + 1
  let e : Fin n ↪ Fin N :=
    { toFun := fun i => ⟨σ.symm i, Nat.lt_succ_of_le
        (Finset.le_sup (f := fun j : Fin n => σ.symm j) (Finset.mem_univ i))⟩
      inj' := by
        intro i j hij
        exact Fin.ext (σ.symm.injective (congrArg Fin.val hij)) }
  have he : ∀ i, (e i : ℕ) = σ.symm i := fun _ => rfl
  have heq : finitePartitionRestriction n ∘ permAction σ =
      pullbackPartition e ∘ finitePartitionRestriction N := by
    funext R
    exact finitePartitionRestriction_permAction σ e he R
  have hf : Measurable (pullbackPartition e) := Measurable.of_discrete
  rw [Measure.map_map (measurable_finitePartitionRestriction n) (measurable_permAction σ),
    heq, ← Measure.map_map hf (measurable_finitePartitionRestriction N),
    infiniteEwensLaw_finiteMarginal, PMF.toMeasure_map _ _ hf, crpPartition_pullback]

end Rhone.Coalescent
