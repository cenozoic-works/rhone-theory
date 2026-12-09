/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensProjectiveLaw
public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit
public import Rhone.Coalescent.ExchangeablePartition.PartitionEncoding
public import Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure

/-! # An infinite Ewens partition law from compatible finite observations -/

@[expose] public section

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem finpartitionSetoid_pullback {n N : ℕ} (e : Fin n ↪ Fin N)
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    finpartitionSetoid (pullbackPartition e P) = Setoid.comap e (finpartitionSetoid P) := by
  classical
  refine Setoid.ext fun a b => ?_
  change (pullbackPartition e P).part a = (pullbackPartition e P).part b ↔
    P.part (e a) = P.part (e b)
  rw [part_pullbackPartition, part_pullbackPartition]
  constructor
  · intro h
    have ha : a ∈ (P.part (e b)).preimage e e.injective.injOn := by
      rw [← h]
      exact Finset.mem_preimage.mpr (P.mem_part (Finset.mem_univ _))
    exact (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _))
      (Finset.mem_preimage.mp ha))
  · intro h
    rw [h]

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem pullbackPartition_of_compatible
    (p : ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n)))
    (hp : CompatiblePartitionObservations p) {m n : ℕ} (h : m ≤ n) :
    pullbackPartition (Fin.castLEEmb h) (p n) = p m := by
  induction n, h using Nat.le_induction with
  | base =>
    have he : Fin.castLEEmb (Nat.le_refl m) = Function.Embedding.refl (Fin m) := by
      ext i
      rfl
    rw [he, pullbackPartition_refl]
  | succ n hn ih =>
    have he : (Fin.castLEEmb hn).trans Fin.castSuccEmb =
        Fin.castLEEmb (Nat.le.step hn) := by
      ext i
      rfl
    rw [← he, ← pullbackPartition_comp, pullbackPartition_castSucc, hp n, ih]

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
noncomputable def infiniteEwensLaw {θ : ℝ} (hθ : 0 < θ) : Measure EInf :=
  (ewensObservationLaw hθ).map infinitePartitionOfObservations

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem infiniteEwensLaw_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (infiniteEwensLaw hθ) := by
  let : IsProbabilityMeasure (ewensObservationLaw hθ) :=
    ewensObservationLaw_isProbabilityMeasure hθ
  exact ⟨by rw [infiniteEwensLaw, Measure.map_apply
    measurable_infinitePartitionOfObservations MeasurableSet.univ]; simp⟩

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Thm 1.6, pp. 17–19. -/
theorem infiniteEwensLaw_restrictInf {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (infiniteEwensLaw hθ).map (restrictInf n) =
      ((crpPartition hθ n).map finpartitionSetoid).toMeasure := by
  unfold infiniteEwensLaw
  rw [Measure.map_map (measurable_restrictInf n) measurable_infinitePartitionOfObservations]
  have hae : (restrictInf n ∘ infinitePartitionOfObservations) =ᵐ[ewensObservationLaw hθ]
      (fun p => finpartitionSetoid (p n)) := by
    filter_upwards [ewensObservationLaw_compatible hθ] with p hp
    exact infinitePartitionOfObservations_restrict p hp n
  rw [Measure.map_congr hae]
  have hf : Measurable (finpartitionSetoid : Finpartition
      (Finset.univ : Finset (Fin n)) → Setoid (Fin n)) := Measurable.of_discrete
  have he : Measurable
      (fun p : (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) => p n) :=
    measurable_pi_apply n
  change (ewensObservationLaw hθ).map (finpartitionSetoid ∘ (fun p => p n)) = _
  rw [← Measure.map_map (μ := ewensObservationLaw hθ) hf he, ewensObservationLaw_marginal,
    PMF.toMeasure_map _ _ hf]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def finitePartitionRestriction (n : ℕ) (R : EInf) :
    Finpartition (Finset.univ : Finset (Fin n)) := finitePartitionOfSetoid (restrictInf n R)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem measurable_finitePartitionRestriction (n : ℕ) : Measurable (finitePartitionRestriction n) :=
  Measurable.of_discrete.comp (measurable_restrictInf n)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Thm 1.6, pp. 17–19. -/
theorem infiniteEwensLaw_finiteMarginal {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (infiniteEwensLaw hθ).map (finitePartitionRestriction n) =
      (crpPartition hθ n).toMeasure := by
  have hf : Measurable (finitePartitionOfSetoid : Setoid (Fin n) →
      Finpartition (Finset.univ : Finset (Fin n))) := Measurable.of_discrete
  change (infiniteEwensLaw hθ).map (finitePartitionOfSetoid ∘ restrictInf n) = _
  rw [← Measure.map_map hf (measurable_restrictInf n), infiniteEwensLaw_restrictInf,
    PMF.toMeasure_map _ _ hf, PMF.map_comp]
  have he : finitePartitionOfSetoid ∘ (finpartitionSetoid :
      Finpartition (Finset.univ : Finset (Fin n)) → _) = id :=
    funext finitePartitionOfSetoid_finpartitionSetoid
  rw [he, PMF.map_id]

end Rhone.Coalescent
