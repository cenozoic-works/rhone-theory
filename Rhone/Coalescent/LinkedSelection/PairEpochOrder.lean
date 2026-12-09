/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PairEpoch

/-! # Dependence on the order of two selected-background epochs -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Function MeasureTheory ProbabilityTheory Filter Topology

private theorem generator_commutes_of_semigroup {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (M : Matrix S S ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → R.semigroup t * M = M * R.semigroup t) : R.Q*M = M*R.Q := by
  ext i j
  have hl : HasDerivAt (fun t => (R.semigroup t * M) i j) ((R.Q*M) i j) 0 := by
    have e := HasDerivAt.fun_sum (u := univ) (fun k _ => (R.hasDerivAt_semigroup 0 i k).mul_const (M k j))
    simp only [R.semigroup_zero,one_mul] at e
    exact e
  have hr : HasDerivAt (fun t => (M * R.semigroup t) i j) ((M*R.Q) i j) 0 := by
    have e := HasDerivAt.fun_sum (u := univ) (fun k _ => (R.hasDerivAt_semigroup 0 k j).const_mul (M i k))
    simp only [R.semigroup_zero,one_mul] at e
    exact e
  have eq (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : (M*R.semigroup t) i j = (R.semigroup t*M) i j :=
    congrArg (fun A : Matrix S S ℝ => A i j) (h t ht).symm
  have hleft := hl.hasDerivWithinAt.congr eq (eq 0 le_rfl)
  exact (hleft.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hr.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem exists_ordered_epochs_ne_of_generators {S : Type*} [Fintype S] [DecidableEq S]
    (A B : RateChain S) (h : A.Q*B.Q ≠ B.Q*A.Q) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ A.semigroup s * B.semigroup t ≠ B.semigroup t * A.semigroup s := by
  by_contra! hn
  apply h
  apply generator_commutes_of_semigroup
  intro s hs
  apply Eq.symm
  apply generator_commutes_of_semigroup
  intro t ht
  rcases hs.eq_or_lt with rfl | hs
  · simp [A.semigroup_zero]
  rcases ht.eq_or_lt with rfl | ht
  · simp [B.semigroup_zero]
  exact (hn s t hs ht).symm

theorem linkedPairQ_order_witness :
    let s : LinkedPairState := .inl (true,true)
    let z : LinkedPairState := .inr true
    (linkedPairQ 1 (1/4) * linkedPairQ 1 (1/2)) s z = -11 ∧
    (linkedPairQ 1 (1/2) * linkedPairQ 1 (1/4)) s z = -12 := by
  norm_num [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    linkedPairQ,backgroundGenerator,oppositeShare,pairAtom]

theorem linkedPair_epoch_order_matters :
    let A := linkedPairRate 1 (1/4) (by norm_num) (by norm_num) (by norm_num)
    let B := linkedPairRate 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ A.semigroup s * B.semigroup t ≠ B.semigroup t * A.semigroup s := by
  dsimp only
  apply exists_ordered_epochs_ne_of_generators
  intro he
  have e := congrArg (fun M : Matrix LinkedPairState LinkedPairState ℝ =>
    M (.inl (true,true)) (.inr true)) he
  change (linkedPairQ 1 (1/4) * linkedPairQ 1 (1/2)) _ _ =
    (linkedPairQ 1 (1/2) * linkedPairQ 1 (1/4)) _ _ at e
  rw [linkedPairQ_order_witness.1,linkedPairQ_order_witness.2] at e
  norm_num at e

end Rhone.MarkovChain.TwoTypeAugmented
