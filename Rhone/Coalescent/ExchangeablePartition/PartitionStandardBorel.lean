/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionEncoding
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Standard Borel space of infinite partitions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Function Filter
open scoped ENNReal

theorem standardBorel_of_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  let := upgradeStandardBorel β
  let : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have : PolishSpace α := e.toEquiv.polishSpace_induced
  have : BorelSpace α := by
    constructor
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm
  infer_instance

def IsEquivalenceCode (f : ℕ × ℕ → Bool) : Prop :=
  (∀ i, f (i, i) = true) ∧
  (∀ i j, f (i, j) = true → f (j, i) = true) ∧
  (∀ i j k, f (i, j) = true → f (j, k) = true → f (i, k) = true)

theorem range_encode_equivalenceCode : range encode = {f | IsEquivalenceCode f} := by
  classical
  ext f
  constructor
  · rintro ⟨R, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp [encode]
    · intro i j hij
      simp only [encode, decide_eq_true_eq] at hij ⊢
      exact R.symm hij
    · intro i j k hij hjk
      simp only [encode, decide_eq_true_eq] at hij hjk ⊢
      exact R.trans hij hjk
  · rintro ⟨hrefl, hsymm, htrans⟩
    let R : Setoid ℕ := ⟨fun i j => f (i, j) = true,
      ⟨hrefl, fun {i j} => hsymm i j, fun {i j k} => htrans i j k⟩⟩
    refine ⟨R, ?_⟩
    funext p
    rcases p with ⟨i, j⟩
    apply Bool.eq_iff_iff.mpr
    simp only [encode, decide_eq_true_eq]
    rfl

theorem measurableSet_equivalenceCode : MeasurableSet {f : ℕ × ℕ → Bool | IsEquivalenceCode f} := by
  change MeasurableSet ({f : ℕ × ℕ → Bool | ∀ i, f (i, i) = true} ∩
    ({f | ∀ i j, f (i, j) = true → f (j, i) = true} ∩
      {f | ∀ i j k, f (i, j) = true → f (j, k) = true → f (i, k) = true}))
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_pi_apply (i, i)) measurable_const
  · apply MeasurableSet.inter
    · simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      exact (measurableSet_eq_fun (measurable_pi_apply (i, j)) measurable_const).imp
        (measurableSet_eq_fun (measurable_pi_apply (j, i)) measurable_const)
    · simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro k
      exact (measurableSet_eq_fun (measurable_pi_apply (i, j)) measurable_const).imp
        ((measurableSet_eq_fun (measurable_pi_apply (j, k)) measurable_const).imp
          (measurableSet_eq_fun (measurable_pi_apply (i, k)) measurable_const))

theorem measurableEmbedding_encode : MeasurableEmbedding encode := by
  apply MeasurableEmbedding.iff_comap_eq.mpr
  refine ⟨encode_injective, rfl, ?_⟩
  rw [range_encode_equivalenceCode]
  exact measurableSet_equivalenceCode

theorem standardBorel_EInf : StandardBorelSpace EInf := by
  have hs : StandardBorelSpace (range encode) :=
    measurableEmbedding_encode.measurableSet_range.standardBorel
  exact standardBorel_of_measurableEquiv measurableEmbedding_encode.equivRange

end Rhone.Coalescent.ExchangeablePartition
