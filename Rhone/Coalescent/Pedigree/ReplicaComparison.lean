/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaPartition
public import Rhone.MarkovChain.JumpProcesses.PathProductComparison

/-! # Partition-cylinder comparison of shared and independent pedigrees -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem abs_integral_mendelReplica_partition_product_sub_independent_le
    (s : MendelReplicaState I A B) (T : ℕ) (f : Fin T → MendelReplicaState I A B → ℝ)
    (hf : ∀ i, MendelReplicaPartitionObservable (f i))
    (hb : ∀ i r, f i r ∈ Set.Icc 0 1) :
    |(∫ w, ∏ i : Fin T, f i (w i.val) ∂(mendelReplicaChain I A B).pathLaw s) -
      (∫ w, ∏ i : Fin T, f i (w i.val) ∂(mendelIndependentReplicaChain I A B).pathLaw s)| ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount s +
          (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ)) := by
  let C := mendelReplicaChain I A B
  let D := mendelIndependentReplicaChain I A B
  let K : ℝ := ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)
  let e : MendelReplicaState I A B → ℝ := K • mendelAnyCrossSlot
  have hPres ⦃f : MendelReplicaState I A B → ℝ⦄ (_ : MendelReplicaPartitionObservable f) :
      MendelReplicaPartitionObservable (D.expect f) :=
    mendelIndependentReplicaChain_expect_partitionObservable
  have hMul ⦃f g : MendelReplicaState I A B → ℝ⦄
      (hf : MendelReplicaPartitionObservable f) (hg : MendelReplicaPartitionObservable g) :
      MendelReplicaPartitionObservable (f * g) := fun u v huv =>
    congrArg₂ Mul.mul (hf u v huv) (hg u v huv)
  have hLocal ⦃f : MendelReplicaState I A B → ℝ⦄ (hf : MendelReplicaPartitionObservable f)
      (hb : ∀ r, f r ∈ Set.Icc 0 1) (r : MendelReplicaState I A B) :
      |C.expect f r - D.expect f r| ≤ e r :=
    abs_mendelReplicaChain_expect_sub_independent_le f hf hb r
  change |(∫ w, ∏ i : Fin T, f i (w i.val) ∂C.pathLaw s) -
    (∫ w, ∏ i : Fin T, f i (w i.val) ∂D.pathLaw s)| ≤ K * _
  rw [C.integral_prod_eval, D.integral_prod_eval]
  calc
    _ ≤ ∑ t ∈ range T, C.expectN t e s :=
      C.abs_pathProduct_sub_le_occupation D MendelReplicaPartitionObservable
        (fun _ _ _ => rfl) hMul hPres e hLocal T f hf hb s
    _ = K * ∑ t ∈ range T, C.expectN t mendelAnyCrossSlot s := by
      simp only [e, C.expectN_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mendelReplicaChain_sum_expectN_anyCrossSlot_le s T) (by positivity)

theorem abs_mendelReplica_partition_cylinder_sub_independent_le
    (s : MendelReplicaState I A B) (T : ℕ) (target : Fin T → MendelReplicaState I A B) :
    |((mendelReplicaChain I A B).pathLaw s).real
        {w | ∀ i : Fin T, MendelReplicaSamePartition (w i.val) (target i)} -
      ((mendelIndependentReplicaChain I A B).pathLaw s).real
        {w | ∀ i : Fin T, MendelReplicaSamePartition (w i.val) (target i)}| ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount s +
          (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ)) := by
  classical
  let S := MendelReplicaState I A B
  let C := mendelReplicaChain I A B
  let D := mendelIndependentReplicaChain I A B
  let E : Set (ℕ → S) := {w | ∀ i : Fin T, MendelReplicaSamePartition (w i.val) (target i)}
  let f (i : Fin T) (r : S) : ℝ := if MendelReplicaSamePartition r (target i) then 1 else 0
  have hInv (i : Fin T) : MendelReplicaPartitionObservable (f i) := by
    intro u v huv
    have hEq : MendelReplicaSamePartition u (target i) ↔
        MendelReplicaSamePartition v (target i) := by
      unfold MendelReplicaSamePartition at huv ⊢
      rw [huv.1, huv.2]
    simp only [f, hEq]
  have hBound (i : Fin T) (r : S) : f i r ∈ Set.Icc 0 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  have hMeas : MeasurableSet E := by
    have he : E = ⋂ i : Fin T, (fun w : ℕ → S => w i.val) ⁻¹'
        {r | MendelReplicaSamePartition r (target i)} := by ext; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ MeasurableSet.of_discrete
  have he : (fun w : ℕ → S => ∏ i : Fin T, f i (w i.val)) = E.indicator (fun _ => 1) := by
    funext w
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      exact prod_eq_one fun i _ => by simp [f, hw i]
    · rw [Set.indicator_of_notMem hw]
      have hw' : ∃ i : Fin T, ¬ MendelReplicaSamePartition (w i.val) (target i) :=
        not_forall.mp hw
      obtain ⟨i, hi⟩ := hw'
      exact prod_eq_zero (mem_univ i) (by simp [f, hi])
  have h := abs_integral_mendelReplica_partition_product_sub_independent_le s T f hInv hBound
  rw [he, integral_indicator_const (1 : ℝ) hMeas, integral_indicator_const (1 : ℝ) hMeas,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h
  exact h

end Rhone.Coalescent.PedigreeConditioning
