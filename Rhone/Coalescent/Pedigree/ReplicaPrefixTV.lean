/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaComparison
public import Rhone.MarkovChain.PathConvergence.PathPrefixComparison

/-! # Uniform probability comparison of arbitrary finite partition histories -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def mendelReplicaPartition (s : MendelReplicaState I A B) : Setoid A × Setoid B :=
  (Setoid.ker s.1, Setoid.ker s.2)

theorem abs_integral_mendelReplica_partition_prefix_sub_independent_le
    (s : MendelReplicaState I A B) (T : ℕ) (f : (Fin T → MendelReplicaState I A B) → ℝ)
    (hf : ∀ u v, (∀ i, MendelReplicaSamePartition (u i) (v i)) → f u = f v)
    (hb : ∀ w, f w ∈ Set.Icc 0 1) :
    |(∫ w, f (fun i : Fin T => w i.val) ∂(mendelReplicaChain I A B).pathLaw s) -
      (∫ w, f (fun i : Fin T => w i.val) ∂(mendelIndependentReplicaChain I A B).pathLaw s)| ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount s +
          (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ)) := by
  let C := mendelReplicaChain I A B
  let D := mendelIndependentReplicaChain I A B
  let K : ℝ := ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)
  let e : MendelReplicaState I A B → ℝ := K • mendelAnyCrossSlot
  have hLocal (g : MendelReplicaState I A B → ℝ) (hg : MendelReplicaPartitionObservable g)
      (hb : ∀ r, g r ∈ Set.Icc 0 1) (r : MendelReplicaState I A B) :
      |C.expect g r - D.expect g r| ≤ e r :=
    abs_mendelReplicaChain_expect_sub_independent_le g hg hb r
  change |(∫ w, f (fun i : Fin T => w i.val) ∂C.pathLaw s) -
    (∫ w, f (fun i : Fin T => w i.val) ∂D.pathLaw s)| ≤ K * _
  rw [C.integral_pathPrefix, D.integral_pathPrefix]
  calc
    _ ≤ ∑ t ∈ range T, C.expectN t e s :=
      C.abs_pathPrefix_sub_le_occupation D MendelReplicaSamePartition (fun _ => ⟨rfl, rfl⟩)
        (fun _ u v huv => mendelIndependentReplicaChain_expect_partitionObservable u v huv)
        e hLocal T f hf hb s
    _ = K * ∑ t ∈ range T, C.expectN t mendelAnyCrossSlot s := by
      simp only [e, C.expectN_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mendelReplicaChain_sum_expectN_anyCrossSlot_le s T) (by positivity)

theorem abs_mendelReplica_partition_prefix_probability_sub_independent_le
    (s : MendelReplicaState I A B) (T : ℕ) (event : Set (Fin T → Setoid A × Setoid B)) :
    |((mendelReplicaChain I A B).pathLaw s).real
        {w | (fun i : Fin T => mendelReplicaPartition (w i.val)) ∈ event} -
      ((mendelIndependentReplicaChain I A B).pathLaw s).real
        {w | (fun i : Fin T => mendelReplicaPartition (w i.val)) ∈ event}| ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount s +
          (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ)) := by
  classical
  let S := MendelReplicaState I A B
  let E : Set (Fin T → S) := {w | (mendelReplicaPartition ∘ w) ∈ event}
  let F : Set (ℕ → S) := (fun w i => w i.val) ⁻¹' E
  let f : (Fin T → S) → ℝ := E.indicator (fun _ => 1)
  have hf (u v : Fin T → S) (h : ∀ i, MendelReplicaSamePartition (u i) (v i)) : f u = f v := by
    have hEq : mendelReplicaPartition ∘ u = mendelReplicaPartition ∘ v :=
      funext fun i => Prod.ext (h i).1 (h i).2
    have hMem : u ∈ E ↔ v ∈ E := by
      change (mendelReplicaPartition ∘ u) ∈ event ↔ (mendelReplicaPartition ∘ v) ∈ event
      rw [hEq]
    simp only [f, Set.indicator, hMem]
  have hb (w : Fin T → S) : f w ∈ Set.Icc 0 1 := by
    simp only [f, Set.indicator]
    split_ifs <;> norm_num
  have hMeas : MeasurableSet F :=
    (Measurable.of_eval fun i : Fin T => measurable_pi_apply i.val) MeasurableSet.of_discrete
  have h := abs_integral_mendelReplica_partition_prefix_sub_independent_le s T f hf hb
  have he : (fun w : ℕ → S => f (fun i : Fin T => w i.val)) =
      F.indicator (fun _ => (1 : ℝ)) := rfl
  rw [he, integral_indicator_const (1 : ℝ) hMeas, integral_indicator_const (1 : ℝ) hMeas,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h
  exact h

end Rhone.Coalescent.PedigreeConditioning
