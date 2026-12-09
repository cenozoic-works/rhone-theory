/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.StarClockMemoryless
public import Rhone.MarkovChain.FiniteDimLaw

/-! # Finite-dimensional time laws of the exponential star coalescent -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory ProbabilityTheory MarkovChain Set
open scoped ExchangeablePartition NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
attribute [local instance] starFiniteStateMeasurableSpace starFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_absorb (π : Finpartition (univ : Finset α))
    (clock s t : ℝ) (hst : s ≤ t) (h : starFinitePartition π clock s = ⊤) :
    starFinitePartition π clock t = ⊤ := by
  by_cases hc : clock ≤ s
  · exact ite_eq_left (hc.trans hst)
  · have hπ : π = ⊤ := by simpa only [starFinitePartition, ite_eq_right hc] using h
    simp [starFinitePartition, hπ]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_initial_iff (π : Finpartition (univ : Finset α))
    (hπ : π ≠ ⊤) (clock t : ℝ) : starFinitePartition π clock t = π ↔ t < clock := by
  by_cases hc : clock ≤ t
  · simp [starFinitePartition, hc, Ne.symm hπ, not_lt.mpr hc]
  · simp [starFinitePartition, hc, lt_of_not_ge hc]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_shift (π : Finpartition (univ : Finset α)) (clock s t : ℝ) :
    starFinitePartition π (clock - s) (t - s) = starFinitePartition π clock t := by
  simp only [starFinitePartition, sub_le_sub_iff_right]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_event_measurable (π : Finpartition (univ : Finset α))
    {k : ℕ} (t : Fin k → ℝ) (y : Fin k → Finpartition (univ : Finset α)) :
    MeasurableSet {clock | ∀ i, starFinitePartition π clock (t i) = y i} := by
  simpa only [Set.ofPred_forall, Set.preimage, Set.mem_singleton_iff] using
    MeasurableSet.iInter fun i =>
      (measurable_starFinitePartition π (t i)) (measurableSet_singleton (y i))

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_event_mass (π σ : Finpartition (univ : Finset α))
    (t : ℝ) (ht : 0 ≤ t) :
    expMeasure 1 {clock | starFinitePartition π clock t = σ} =
      ENNReal.ofReal ((lambdaPartitionChain α (Measure.dirac 1)).semigroup t π σ) := by
  have h := congrArg (fun μ : Measure (Finpartition (univ : Finset α)) => μ {σ})
    (starFinitePartitionLaw_eq_kernel π t ht)
  rw [starFinitePartitionLaw,
    Measure.map_apply (measurable_starFinitePartition π t) (measurableSet_singleton σ),
    FinChain.kernel_apply_singleton] at h
  exact h

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem lambdaPartitionChain_dirac_one_semigroup_top (t : ℝ)
    (σ : Finpartition (univ : Finset α)) :
    (lambdaPartitionChain α (Measure.dirac 1)).semigroup t ⊤ σ =
      if σ = ⊤ then 1 else 0 := by
  rw [lambdaPartitionChain_dirac_one_semigroup]
  by_cases hσ : σ = ⊤ <;> simp [hσ, eq_comm]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem lambdaPartitionChain_dirac_one_fddMass_top {k : ℕ} (t : Fin k → ℝ)
    (y : Fin k → Finpartition (univ : Finset α)) :
    (lambdaPartitionChain α (Measure.dirac 1)).fddMass ⊤ t y =
      if ∀ i, y i = ⊤ then 1 else 0 := by
  induction k with
  | zero => simp [RateChain.fddMass]
  | succ k ih =>
    rw [RateChain.fddMass_succ, lambdaPartitionChain_dirac_one_semigroup_top]
    by_cases hy : y 0 = ⊤
    · rw [ite_eq_left hy, hy, one_mul, ih]
      simp only [Fin.forall_fin_succ, hy, true_and, Fin.tail]
      rfl
    · simp [hy, Fin.forall_fin_succ]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_joint_top (π : Finpartition (univ : Finset α))
    {k : ℕ} (t : Fin (k + 1) → ℝ) (hmono : Monotone t)
    (y : Fin (k + 1) → Finpartition (univ : Finset α)) (hy : y 0 = ⊤) :
    {clock | ∀ i, starFinitePartition π clock (t i) = y i} =
      if ∀ i : Fin k, y i.succ = ⊤ then
        {clock | starFinitePartition π clock (t 0) = ⊤} else ∅ := by
  by_cases htail : ∀ i : Fin k, y i.succ = ⊤
  · rw [ite_eq_left htail]
    ext clock
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      simpa only [hy] using h 0
    · intro h j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [hy] using h
      · rw [htail i]
        exact starFinitePartition_absorb π clock (t 0) (t i.succ)
          (hmono (Fin.zero_le _)) h
  · rw [ite_eq_right htail]
    apply Set.eq_empty_of_forall_notMem
    intro clock h
    apply htail
    intro i
    have hfirst : starFinitePartition π clock (t 0) = ⊤ := by
      simpa only [hy] using h 0
    exact (h i.succ).symm.trans
      (starFinitePartition_absorb π clock (t 0) (t i.succ)
        (hmono (Fin.zero_le _)) hfirst)

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_joint_initial (π : Finpartition (univ : Finset α))
    (hπ : π ≠ ⊤) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (y : Fin (k + 1) → Finpartition (univ : Finset α)) (hy : y 0 = π) :
    {clock | ∀ i, starFinitePartition π clock (t i) = y i} =
      Ioi (t 0) ∩ (fun clock => clock - t 0) ⁻¹'
        {clock | ∀ i : Fin k,
          starFinitePartition π clock (t i.succ - t 0) = y i.succ} := by
  ext clock
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Set.mem_inter_iff, Set.mem_Ioi,
    Set.mem_preimage,
    hy, starFinitePartition_initial_iff π hπ, starFinitePartition_shift]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_joint_mass (π : Finpartition (univ : Finset α))
    {k : ℕ} (t : Fin k → ℝ) (hmono : Monotone t) (h0 : ∀ i, 0 ≤ t i)
    (y : Fin k → Finpartition (univ : Finset α)) :
    expMeasure 1 {clock | ∀ i, starFinitePartition π clock (t i) = y i} =
      ENNReal.ofReal ((lambdaPartitionChain α (Measure.dirac 1)).fddMass π t y) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  induction k with
  | zero => simp [RateChain.fddMass]
  | succ k ih =>
    by_cases hy : y 0 = ⊤
    · rw [starFinitePartition_joint_top π t hmono y hy, RateChain.fddMass_succ,
        hy, lambdaPartitionChain_dirac_one_fddMass_top]
      by_cases htail : ∀ i : Fin k, y i.succ = ⊤
      · simpa [htail, Fin.tail] using
          starFinitePartition_event_mass π ⊤ (t 0) (h0 0)
      · simp [htail, Fin.tail]
    · by_cases hπy : π = y 0
      · have hπ : π ≠ ⊤ := fun h => hy (hπy.symm.trans h)
        have hm : Monotone (fun i : Fin k => t i.succ - t 0) :=
          fun i j hij => sub_le_sub_right (hmono (Fin.succ_le_succ_iff.mpr hij)) _
        have hp : ∀ i : Fin k, 0 ≤ t i.succ - t 0 :=
          fun i => sub_nonneg.mpr (hmono (Fin.zero_le _))
        have hih := ih _ hm hp (Fin.tail y)
        simp only [Fin.tail] at hih
        rw [starFinitePartition_joint_initial π hπ t y hπy.symm,
          starClock_memoryless_event (t 0) (h0 0) _
            (starFinitePartition_event_measurable π _ _),
          hih, RateChain.fddMass_succ, ← hπy]
        have hd : (lambdaPartitionChain α (Measure.dirac 1)).semigroup (t 0) π π =
            Real.exp (-(t 0)) := by
          simp [lambdaPartitionChain_dirac_one_semigroup, hπ]
        rw [hd, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · have heq : {clock | ∀ i, starFinitePartition π clock (t i) = y i} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro clock h
          have hh := h 0
          unfold starFinitePartition at hh
          split_ifs at hh with hc
          · exact hy hh.symm
          · exact hπy hh
        rw [heq, measure_empty, RateChain.fddMass_succ]
        simp [lambdaPartitionChain_dirac_one_semigroup, hy, hπy]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_map_fdd (π : Finpartition (univ : Finset α))
    {k : ℕ} (t : Fin k → ℝ) (hmono : Monotone t) (h0 : ∀ i, 0 ≤ t i) :
    (expMeasure 1).map (fun clock i => starFinitePartition π clock (t i)) =
      (lambdaPartitionChain α (Measure.dirac 1)).fdd π t := by
  have hm : Measurable (fun clock i => starFinitePartition π clock (t i)) :=
    Measurable.of_eval fun i => measurable_starFinitePartition π (t i)
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply hm (measurableSet_singleton y), RateChain.fdd_apply_singleton]
  have heq : (fun clock i => starFinitePartition π clock (t i)) ⁻¹' {y} =
      {clock | ∀ i, starFinitePartition π clock (t i) = y i} := by
    ext clock
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact starFinitePartition_joint_mass π t hmono h0 y

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_hasFDD (π : Finpartition (univ : Finset α)) :
    (lambdaPartitionChain α (Measure.dirac 1)).HasFDD π (expMeasure 1)
      (fun time clock => starFinitePartition π clock (time : ℝ)) := by
  refine ⟨fun time => measurable_starFinitePartition π time, ?_⟩
  intro k t hmono
  exact starFinitePartition_map_fdd π (fun i => (t i : ℝ))
    (NNReal.coe_mono.comp hmono) (fun i => (t i).coe_nonneg)

open scoped Classical in
/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starProcessLaw_hasFDD (n : ℕ) :
    (lambdaPartitionChain (Fin n) (Measure.dirac 1)).HasFDD ⊥ starProcessLaw
      (fun time path => Finpartition.ofSetoid
        (ExchangeablePartition.restrictInf n (path (time : ℝ)))) := by
  have hf : Measurable
      (fun R => Finpartition.ofSetoid (ExchangeablePartition.restrictInf n R)) := by
    have hf0 : Measurable (fun S : Setoid (Fin n) => Finpartition.ofSetoid S) :=
      Measurable.of_discrete
    exact hf0.comp (ExchangeablePartition.measurable_restrictInf n)
  refine ⟨fun time => hf.comp (measurable_pi_apply (time : ℝ)), ?_⟩
  intro k t hmono
  have hm : Measurable (fun path : ℝ → ExchangeablePartition.EInf => fun i : Fin k =>
      Finpartition.ofSetoid (ExchangeablePartition.restrictInf n (path (t i : ℝ)))) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply (t i : ℝ))
  rw [starProcessLaw, Measure.map_map hm measurable_starProcess]
  have heq : (fun path : ℝ → ExchangeablePartition.EInf => fun i : Fin k =>
      Finpartition.ofSetoid (ExchangeablePartition.restrictInf n (path (t i : ℝ)))) ∘
      (fun clock => fun time => starPartition clock time) =
      (fun clock i => starFinitePartition
        (⊥ : Finpartition (univ : Finset (Fin n))) clock (t i : ℝ)) :=
    funext fun clock => funext fun i => ofSetoid_restrict_starPartition n clock (t i)
  rw [heq]
  exact (starFinitePartition_hasFDD (⊥ : Finpartition (univ : Finset (Fin n)))).map_fdd
    k t hmono

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePathLaw_unique (π : Finpartition (univ : Finset α))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Finpartition (univ : Finset α))
    (hX : (lambdaPartitionChain α (Measure.dirac 1)).HasFDD π P X) :
    P.map (fun ω time => X time ω) =
      (expMeasure 1).map (fun (clock : ℝ) (time : ℝ≥0) =>
        starFinitePartition π clock (time : ℝ)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  exact hX.map_eq (starFinitePartition_hasFDD π)

open scoped Classical in
/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starProcessLaw_finitePathLaw_unique (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Finpartition (univ : Finset (Fin n)))
    (hX : (lambdaPartitionChain (Fin n) (Measure.dirac 1)).HasFDD ⊥ P X) :
    starProcessLaw.map (fun (path : ℝ → ExchangeablePartition.EInf) (time : ℝ≥0) =>
      Finpartition.ofSetoid
      (ExchangeablePartition.restrictInf n (path (time : ℝ)))) =
      P.map (fun ω time => X time ω) := by
  let : IsProbabilityMeasure starProcessLaw := starProcessLaw_isProbabilityMeasure
  exact (starProcessLaw_hasFDD n).map_eq hX

end Rhone.Coalescent
