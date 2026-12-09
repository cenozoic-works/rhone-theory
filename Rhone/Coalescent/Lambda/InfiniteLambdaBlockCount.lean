/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaContinuity

/-! # Block-count kernels and generator actions for infinite Lambda processes -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition Set
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

theorem lambdaBlockChain_generator_eq_jumps (Λ : Measure ℝ) (n : ℕ)
    (b : Fin (n + 1)) (V : Fin (n + 1) → ℝ) :
    ∑ j, (lambdaBlockChain Λ n).Q b j * V j =
      ∑ j : Fin (n + 1), lambdaMergeRate Λ b j * (V j - V b) := by
  simp only [lambdaBlockChain_Q, lambdaBlockQ, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b)]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- Source: berestycki2009, sec. 3.1.3, eq. (53), p. 66; berestycki2009, eq. (66), p. 76. -/
theorem lambdaBlockChain_generator_eq_mergers (Λ : Measure ℝ) (n : ℕ)
    (b : Fin (n + 1)) (V : ℕ → ℝ) :
    ∑ j : Fin (n + 1), (lambdaBlockChain Λ n).Q b j * V j =
      ∑ k ∈ Icc 2 b.val, (b.val.choose k : ℝ) * lambdaRate Λ b.val k *
        (V (b.val - k + 1) - V b.val) := by
  classical
  rw [lambdaBlockChain_generator_eq_jumps]
  calc
    ∑ j : Fin (n + 1), lambdaMergeRate Λ b j * (V j - V b) =
        ∑ j ∈ univ.filter (fun j : Fin (n + 1) => 1 ≤ j.val ∧ j.val < b.val),
          (b.val.choose (b.val - j.val + 1) : ℝ) * lambdaRate Λ b.val (b.val - j.val + 1) *
            (V j.val - V b.val) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp only [lambdaMergeRate, ite_mul, zero_mul]
    _ = ∑ k ∈ Icc 2 b.val, (b.val.choose k : ℝ) * lambdaRate Λ b.val k *
        (V (b.val - k + 1) - V b.val) := by
      apply Finset.sum_bij (fun j _ => b.val - j.val + 1)
      · intro j hj
        obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i hi j hj hij
        obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
        apply Fin.ext
        omega
      · intro k hk
        obtain ⟨hk, hkb⟩ := Finset.mem_Icc.mp hk
        have hbn : b.val ≤ n := Nat.lt_succ_iff.mp b.isLt
        refine ⟨⟨b.val - k + 1, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; constructor <;> omega⟩
        · dsimp
          omega
      · intro j hj
        obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
        have he : b.val - (b.val - j.val + 1) + 1 = j.val := by omega
        rw [he]

theorem lambdaBlockChain_Q_eq_zero_of_lt (Λ : Measure ℝ) (n : ℕ)
    (b j : Fin (n + 1)) (hbj : b < j) : (lambdaBlockChain Λ n).Q b j = 0 := by
  have hne : j ≠ b := ne_of_gt hbj
  rw [lambdaBlockChain_Q, lambdaBlockQ, ite_eq_right hne, sub_zero, lambdaMergeRate,
    ite_eq_right (by omega)]

theorem lambdaBlockChain_semigroup_eq_zero_of_lt (Λ : Measure ℝ) (n : ℕ) (t : ℝ)
    (b j : Fin (n + 1)) (hbj : b < j) : (lambdaBlockChain Λ n).semigroup t b j = 0 := by
  apply finiteChain_semigroup_eq_zero_of_not_le (S := OrderDual (Fin (n + 1)))
    (lambdaBlockChain Λ n)
  · intro a c hac
    exact lambdaBlockChain_Q_eq_zero_of_lt Λ n a c (lt_of_not_ge hac)
  · exact not_le_of_gt hbj

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaProcessLaw_blockCount {Λ : Measure ℝ}
    (hΛ : Λ (Icc 0 1) ≠ ⊤) (t : ℝ≥0) (n : ℕ) :
    (infiniteLambdaProcessLaw hΛ).map
      (fun p => (blockCount (finitePartitionOfSetoid (restrictInf n (p t))) : ℕ)) =
      (((lambdaBlockChain Λ n).semigroupChain t t.coe_nonneg).kernel (Fin.last n)).map
        Fin.val := by
  have h := congrArg (fun ν => ν.map blockCount)
    (infiniteLambdaProcessLaw_finiteKernel hΛ t n)
  have hm : Measurable (fun p : ℝ≥0 → EInf =>
      finitePartitionOfSetoid (restrictInf n (p t))) :=
    (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t))
  rw [Measure.map_map (Measurable.of_discrete (f := blockCount)) hm,
    (lambdaPartitionChain_lumps Λ (α := Fin n)).map_semigroupChain_kernel,
    blockCount_bot] at h
  have h' := congrArg (fun ν : Measure (Fin (Fintype.card (Fin n) + 1)) => ν.map Fin.val) h
  rw [Measure.map_map (Measurable.of_discrete (f := Fin.val))
    ((Measurable.of_discrete (f := blockCount)).comp hm)] at h'
  convert h' using 1
  · rfl
  · exact congrArg (fun k : ℕ =>
      (((lambdaBlockChain Λ k).semigroupChain t t.coe_nonneg).kernel (Fin.last k)).map Fin.val)
      (Fintype.card_fin n).symm

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem regularizedInfiniteLambdaProcess_blockCount {Λ : Measure ℝ}
    (hΛ : Λ (Icc 0 1) ≠ ⊤) (t : ℝ≥0) (n : ℕ) :
    (infiniteLambdaProcessLaw hΛ).map
      (fun p => (blockCount (finitePartitionOfSetoid
        (restrictInf n (regularizedInfiniteLambdaProcess t p))) : ℕ)) =
      (((lambdaBlockChain Λ n).semigroupChain t t.coe_nonneg).kernel (Fin.last n)).map
        Fin.val := by
  have he : (fun p => (blockCount (finitePartitionOfSetoid
      (restrictInf n (regularizedInfiniteLambdaProcess t p))) : ℕ)) =ᵐ[infiniteLambdaProcessLaw hΛ]
      (fun p => (blockCount (finitePartitionOfSetoid (restrictInf n (p t))) : ℕ)) := by
    filter_upwards [regularizedInfiniteLambdaProcess_ae_eq hΛ t] with p hp
    rw [hp]
  rw [Measure.map_congr he]
  exact infiniteLambdaProcessLaw_blockCount hΛ t n

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem infiniteLambdaEnvelopeObservation_blockCount {Λ : Measure ℝ}
    (hΛ : Λ (Icc 0 1) ≠ ⊤) (t : ℝ≥0) (n : ℕ) :
    (lambdaObservationLaw hΛ).map
      (fun y => (blockCount (finitePartitionOfSetoid (restrictInf n
        (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) : ℕ)) =
      (((lambdaBlockChain Λ n).semigroupChain t t.coe_nonneg).kernel (Fin.last n)).map
        Fin.val := by
  have h := regularizedInfiniteLambdaProcess_blockCount hΛ t n
  have hm : Measurable (fun p : ℝ≥0 → EInf => (blockCount
      (finitePartitionOfSetoid (restrictInf n (regularizedInfiniteLambdaProcess t p))) : ℕ)) :=
    (Measurable.of_discrete (f := fun P => (blockCount P : ℕ))).comp
      ((Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf n).comp (measurable_regularizedInfiniteLambdaProcess t)))
  rw [infiniteLambdaProcessLaw, Measure.map_map hm
    (measurable_pi_iff.mpr measurable_infiniteLambdaProcess)] at h
  exact h

end Rhone.Coalescent
