/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure

/-! # Measurable finite-block and singleton events for infinite partitions -/

@[expose] public section

namespace Rhone.Coalescent
open MeasureTheory ExchangeablePartition
open scoped ExchangeablePartition

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem finite_quotient_iff_prefix_cover (R : EInf) :
    Finite (Quotient R) ↔ ∃ n : ℕ, ∀ i : ℕ, ∃ j : Fin n, R.r i j := by
  classical
  constructor
  · intro h
    let : Finite (Quotient R) := h
    let : Fintype (Quotient R) := Fintype.ofFinite _
    let n : ℕ := Finset.univ.sup (fun q : Quotient R => q.out) + 1
    refine ⟨n, fun i => ?_⟩
    let q : Quotient R := Quotient.mk R i
    refine ⟨⟨q.out, Nat.lt_succ_of_le
      (Finset.le_sup (f := fun q : Quotient R => q.out) (Finset.mem_univ q))⟩, ?_⟩
    exact Quotient.exact (Quotient.out_eq q).symm
  · rintro ⟨n, h⟩
    have hs : Function.Surjective (fun j : Fin n => Quotient.mk R j.val) := by
      intro q
      induction q using Quotient.inductionOn with
      | _ i =>
        obtain ⟨j, hj⟩ := h i
        exact ⟨j, Quotient.sound (R.symm hj)⟩
    exact Finite.of_surjective _ hs

/-- Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 3.1.5, Thm 3.6, p. 75. -/
theorem measurableSet_finite_quotient : MeasurableSet {R : EInf | Finite (Quotient R)} := by
  simp_rw [finite_quotient_iff_prefix_cover]
  simpa only [Set.ofPred_exists, Set.ofPred_forall] using
    (MeasurableSet.iUnion fun n : ℕ => MeasurableSet.iInter fun i : ℕ =>
      MeasurableSet.iUnion fun j : Fin n => measurable_rel i j)

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem measurableSet_singleton_partition (P : EInf) : MeasurableSet {P} := by
  have heq : encode ⁻¹' {encode P} = {P} := by
    ext R
    simp only [Set.mem_preimage, Set.mem_singleton_iff, encode_injective.eq_iff]
  rw [← heq]
  exact (comap_measurable encode) (measurableSet_singleton (encode P))

end Rhone.Coalescent
