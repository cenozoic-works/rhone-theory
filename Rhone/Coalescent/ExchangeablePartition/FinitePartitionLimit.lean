/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.KingmanRestriction
public import Rhone.Coalescent.ExchangeablePartition.PartitionEncoding

/-! # Measurable reconstruction from compatible finite partition observations -/

@[expose] public section

namespace Rhone.Coalescent
open Finset MeasureTheory ExchangeablePartition
open scoped ExchangeablePartition

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance observationFiniteStateMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) := ⊤

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance observationFiniteStateDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
def finpartitionSetoid {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Setoid (Fin n) := Setoid.ker P.part

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
noncomputable def finitePartitionOfSetoid {n : ℕ} (ξ : Setoid (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid ξ

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem finitePartitionOfSetoid_mem_part {n : ℕ} (ξ : Setoid (Fin n)) (a b : Fin n) :
    b ∈ (finitePartitionOfSetoid ξ).part a ↔ ξ.r a b := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem finitePartitionOfSetoid_finpartitionSetoid {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finitePartitionOfSetoid (finpartitionSetoid P) = P := by
  apply eq_of_part_eq
  intro a
  ext b
  rw [finitePartitionOfSetoid_mem_part]
  change P.part a = P.part b ↔ b ∈ P.part a
  constructor
  · intro h
    rw [h]
    exact P.mem_part (Finset.mem_univ _)
  · intro h
    exact (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _)) h).symm

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem finpartitionSetoid_finitePartitionOfSetoid {n : ℕ} (ξ : Setoid (Fin n)) :
    finpartitionSetoid (finitePartitionOfSetoid ξ) = ξ := by
  refine Setoid.ext fun a b => ?_
  change (finitePartitionOfSetoid ξ).part a = (finitePartitionOfSetoid ξ).part b ↔ ξ.r a b
  constructor
  · intro h
    apply (finitePartitionOfSetoid_mem_part ξ a b).mp
    rw [h]
    exact (finitePartitionOfSetoid ξ).mem_part (Finset.mem_univ _)
  · intro h
    exact ((finitePartitionOfSetoid ξ).part_eq_of_mem
      ((finitePartitionOfSetoid ξ).part_mem.mpr (Finset.mem_univ _))
      ((finitePartitionOfSetoid_mem_part ξ a b).mpr h)).symm

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem finpartitionSetoid_restrictAlong {n N : ℕ} (e : Fin n ↪ Fin N)
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    finpartitionSetoid (restrictAlong e P) = Setoid.comap e (finpartitionSetoid P) := by
  classical
  refine Setoid.ext fun a b => ?_
  change (restrictAlong e P).part a = (restrictAlong e P).part b ↔
    P.part (e a) = P.part (e b)
  constructor
  · intro h
    exact part_eq_of_pullBlock_eq (by simpa only [part_restrictAlong] using h)
  · intro h
    simp only [part_restrictAlong, h]

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
def CompatiblePartitionObservations
    (p : ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ n, restrictLast (p (n + 1)) = p n

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem measurableSet_compatiblePartitionObservations :
    MeasurableSet {p | CompatiblePartitionObservations p} := by
  have h (n : ℕ) : MeasurableSet
      {p : (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) |
        restrictLast (p (n + 1)) = p n} :=
      by
    have hs : Measurable
        (restrictLast : Finpartition (Finset.univ : Finset (Fin (n + 1))) →
          Finpartition (Finset.univ : Finset (Fin n))) := Measurable.of_discrete
    have he : Measurable
        (fun p : (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) => p (n + 1)) :=
      measurable_pi_apply (n + 1)
    exact measurableSet_eq_fun (hs.comp he) (measurable_pi_apply n)
  simpa only [CompatiblePartitionObservations, Set.ofPred_forall] using MeasurableSet.iInter h

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem restrictAlong_of_compatible
    (p : ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n)))
    (hp : CompatiblePartitionObservations p) {m n : ℕ} (h : m ≤ n) :
    restrictAlong (Fin.castLE h) (p n) = p m := by
  induction n, h using Nat.le_induction with
  | base =>
    have he : (Fin.castLE (Nat.le_refl m) : Fin m → Fin m) = id := rfl
    rw [he, restrictAlong_id]
  | succ n hn ih =>
    have he : (Fin.castSucc : Fin n → Fin (n + 1)) ∘ Fin.castLE hn =
        Fin.castLE (Nat.le.step hn) := rfl
    rw [← he, restrictAlong_comp, ← restrictLast_eq_restrictAlong, hp n, ih]

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem setoidObservations_compatible
    (p : ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n)))
    (hp : CompatiblePartitionObservations p) (m n : ℕ) (h : m ≤ n) :
    restrictFinite h (finpartitionSetoid (p n)) = finpartitionSetoid (p m) := by
  exact (finpartitionSetoid_restrictAlong (Fin.castLEEmb h) (p n)).symm.trans
    (congrArg finpartitionSetoid (restrictAlong_of_compatible p hp h))

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
@[instance_reducible]
noncomputable def infinitePartitionOfObservations
    (p : ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) : EInf := by
  classical
  exact if hp : CompatiblePartitionObservations p then
    ofCompatible (fun n => finpartitionSetoid (p n)) (setoidObservations_compatible p hp)
    else ⊥

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem infinitePartitionOfObservations_restrict
    (p : ∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n)))
    (hp : CompatiblePartitionObservations p) (n : ℕ) :
    restrictInf n (infinitePartitionOfObservations p) = finpartitionSetoid (p n) := by
  rw [infinitePartitionOfObservations, dite_eq_left hp, restrictInf_ofCompatible]

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem measurable_infinitePartitionOfObservations :
    Measurable infinitePartitionOfObservations := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro q
  apply measurable_to_bool
  change MeasurableSet {p | encode (infinitePartitionOfObservations p) q = true}
  have heq : {p | encode (infinitePartitionOfObservations p) q = true} =
      {p | (infinitePartitionOfObservations p).r q.1 q.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, encode, decide_eq_true_eq]
  rw [heq]
  by_cases hq : q.1 = q.2
  · have hevent : {p | (infinitePartitionOfObservations p).r q.1 q.2} = Set.univ := by
      ext p
      exact iff_true_intro (hq ▸ (infinitePartitionOfObservations p).iseqv.refl q.1)
    rw [hevent]
    exact MeasurableSet.univ
  · let N := max q.1 q.2 + 1
    let a : Fin N := ⟨q.1, by dsimp [N]; omega⟩
    let b : Fin N := ⟨q.2, by dsimp [N]; omega⟩
    have hparts : MeasurableSet
        {p : (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) |
          (p N).part a = (p N).part b} :=
      (MeasurableSet.of_discrete : MeasurableSet
        {P : Finpartition (Finset.univ : Finset (Fin N)) | P.part a = P.part b}).preimage
          (measurable_pi_apply N)
    have hevent : {p | (infinitePartitionOfObservations p).r q.1 q.2} =
        {p | CompatiblePartitionObservations p} ∩ {p | (p N).part a = (p N).part b} := by
      ext p
      by_cases hp : CompatiblePartitionObservations p
      · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hp, true_and]
        rw [infinitePartitionOfObservations, dite_eq_left hp]
        rfl
      · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hp, false_and]
        rw [infinitePartitionOfObservations, dite_eq_right hp]
        exact iff_false_intro hq
    rw [hevent]
    exact measurableSet_compatiblePartitionObservations.inter hparts

end Rhone.Coalescent
