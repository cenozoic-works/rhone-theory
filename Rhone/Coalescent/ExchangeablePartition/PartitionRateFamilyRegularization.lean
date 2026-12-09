/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamily

/-! # Coarsening modifications of consistent partition rate families -/

@[expose] public section

namespace Rhone.Coalescent.PartitionRateFamily

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

theorem processLaw_finite_ae_le (F : PartitionRateFamily) (hF : Coarsens F)
    (n : ℕ) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ p ∂processLaw F, finitePartitionOfSetoid (restrictInf n (p s)) ≤
      finitePartitionOfSetoid (restrictInf n (p t)) :=
  finiteChain_hasFDD_ae_le (hF n) (processLaw_hasFDD F n) s t hst

theorem processLaw_ae_le (F : PartitionRateFamily) (hF : Coarsens F) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ p ∂processLaw F, p s ≤ p t := by
  have h : ∀ᵐ p ∂processLaw F,
      ∀ n, finitePartitionOfSetoid (restrictInf n (p s)) ≤
        finitePartitionOfSetoid (restrictInf n (p t)) :=
    ae_all_iff.mpr fun n => processLaw_finite_ae_le F hF n s t hst
  filter_upwards [h] with p hp
  intro i j hij
  let n := max i j + 1
  let a : Fin n := ⟨i, by dsimp [n]; omega⟩
  let b : Fin n := ⟨j, by dsimp [n]; omega⟩
  have hpart : b ∈ (finitePartitionOfSetoid (restrictInf n (p s))).part a :=
    (finitePartitionOfSetoid_mem_part _ a b).mpr hij
  have htpart : b ∈ (finitePartitionOfSetoid (restrictInf n (p t))).part a := by
    have hblock := hp n
    obtain ⟨B, hB, hsub⟩ := hblock
      ((finitePartitionOfSetoid (restrictInf n (p s))).part_mem.mpr (Finset.mem_univ a))
    have haB : a ∈ B := hsub
      ((finitePartitionOfSetoid (restrictInf n (p s))).mem_part (Finset.mem_univ a))
    have hBa : (finitePartitionOfSetoid (restrictInf n (p t))).part a = B :=
      (finitePartitionOfSetoid (restrictInf n (p t))).part_eq_of_mem hB haB
    rw [hBa]
    exact hsub hpart
  exact (finitePartitionOfSetoid_mem_part _ a b).mp htpart

theorem processLaw_exists_rat_small_gain (F : PartitionRateFamily) (s : ℝ≥0) (i j : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧
      processLaw F
        {p | (p (Real.toNNReal q)).r i j ∧ ¬(p s).r i j} < ε := by
  let n := max i j + 1
  let a : Fin n := ⟨i, by dsimp [n]; omega⟩
  let b : Fin n := ⟨j, by dsimp [n]; omega⟩
  let B : Finpartition (univ : Finset (Fin n)) →
      Finpartition (univ : Finset (Fin n)) → Prop :=
    fun π σ => (finpartitionSetoid σ).r a b ∧ ¬(finpartitionSetoid π).r a b
  obtain ⟨q, hq, he⟩ := finiteChain_hasFDD_exists_rat_small_event
    (processLaw_hasFDD F n) s B (fun y h => h.2 h.1) ε hε
  refine ⟨q, hq, ?_⟩
  have hs : {p : ℝ≥0 → EInf | B
      (finitePartitionOfSetoid (restrictInf n (p s)))
      (finitePartitionOfSetoid (restrictInf n (p (Real.toNNReal q))))} =
      {p | (p (Real.toNNReal q)).r i j ∧ ¬(p s).r i j} := by
    ext p
    change (finpartitionSetoid
      (finitePartitionOfSetoid (restrictInf n (p (Real.toNNReal q))))).r a b ∧
        ¬(finpartitionSetoid (finitePartitionOfSetoid (restrictInf n (p s)))).r a b ↔ _
    rw [finpartitionSetoid_finitePartitionOfSetoid, finpartitionSetoid_finitePartitionOfSetoid]
    rfl
  rw [hs] at he
  exact he

@[instance_reducible]
def regularizedProcess (_F : PartitionRateFamily) (t : ℝ≥0) (p : ℝ≥0 → EInf) : EInf :=
  regularizedInfiniteLambdaProcess t p

theorem regularizedProcess_mono (F : PartitionRateFamily) (p : ℝ≥0 → EInf) :
    Monotone (fun t => regularizedProcess F t p) := regularizedInfiniteLambdaProcess_mono p

theorem measurable_regularizedProcess (F : PartitionRateFamily) (t : ℝ≥0) :
    Measurable (regularizedProcess F t) := measurable_regularizedInfiniteLambdaProcess t

theorem measurable_regularizedProcess_joint (F : PartitionRateFamily) :
    Measurable (fun z : ℝ≥0 × (ℝ≥0 → EInf) => regularizedProcess F z.1 z.2) :=
  measurable_regularizedInfiniteLambdaProcess_joint

theorem regularizedProcess_ae_eq (F : PartitionRateFamily) (hF : Coarsens F) (t : ℝ≥0) :
    regularizedProcess F t =ᵐ[processLaw F] fun p => p t := by
  apply rationalRightEnvelope_ae_eq (processLaw F)
    (fun (s : ℝ≥0) (p : ℝ≥0 → EInf) => p s) t
  · intro q hq
    apply processLaw_ae_le F hF
    change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)]
    exact hq.le
  · exact fun i j ε hε => processLaw_exists_rat_small_gain F t i j ε hε

theorem regularizedProcess_hasFDD (F : PartitionRateFamily) (hF : Coarsens F) (n : ℕ) :
    (F.chains n).HasFDD ⊥ (processLaw F)
      (fun t p =>
        finitePartitionOfSetoid (restrictInf n (regularizedProcess F t p))) := by
  refine ⟨fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
    ((measurable_restrictInf n).comp (measurable_regularizedProcess F t)), ?_⟩
  intro k times hmono
  have he : (fun p i =>
      finitePartitionOfSetoid (restrictInf n (regularizedProcess F (times i) p))) =ᵐ[
        processLaw F]
      (fun p i => finitePartitionOfSetoid (restrictInf n (p (times i)))) := by
    have h : ∀ᵐ p ∂processLaw F,
        ∀ i, regularizedProcess F (times i) p = p (times i) :=
      ae_all_iff.mpr fun i => regularizedProcess_ae_eq F hF (times i)
    filter_upwards [h] with p hp
    funext i
    rw [hp i]
  rw [Measure.map_congr he]
  exact (processLaw_hasFDD F n).map_fdd k times hmono

theorem regularizedProcess_law (F : PartitionRateFamily) (hF : Coarsens F) :
    (processLaw F).map (fun p t => regularizedProcess F t p) =
      processLaw F := by
  let : IsProbabilityMeasure (processLaw F) :=
    processLaw_probability F
  have h := ProbabilityTheory.map_eq_of_forall_ae_eq
    (X := fun t p => regularizedProcess F t p)
    (Y := fun (t : ℝ≥0) (p : ℝ≥0 → EInf) => p t)
    (P := processLaw F)
    (measurable_pi_iff.2 (measurable_regularizedProcess F)).aemeasurable
    measurable_id.aemeasurable (regularizedProcess_ae_eq F hF)
  exact h.trans Measure.map_id

theorem regularizedProcess_hasFDD_sampling (F : PartitionRateFamily) (hF : Coarsens F)
    {n : ℕ} (e : Fin n ↪ ℕ) :
    (F.chains n).HasFDD ⊥ (processLaw F)
      (fun t p => finitePartitionOfSetoid (Setoid.comap e (regularizedProcess F t p))) := by
  obtain ⟨N, f, hf⟩ : ∃ (N : ℕ) (f : Fin n ↪ Fin N), ∀ i, (f i).val = e i := by
    let N := Finset.univ.sup fun i : Fin n => e i + 1
    have hN (i : Fin n) : e i < N := lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun i : Fin n => e i + 1) (Finset.mem_univ i))
    exact ⟨N, ⟨fun i => ⟨e i, hN i⟩, fun i j h => e.injective (congrArg Fin.val h)⟩,
      fun _ => rfl⟩
  have h := (F.sampling f).hasFDD_comp (regularizedProcess_hasFDD F hF N)
  rw [restrictAlong_bot f.injective] at h
  convert h using 1
  funext t p
  rw [finitePartitionOfSetoid_restrictAlong]
  congr 1
  apply Setoid.ext
  intro i j
  change (regularizedProcess F t p).r (e i) (e j) ↔
    (regularizedProcess F t p).r (f i).val (f j).val
  rw [hf, hf]

theorem regularizedProcess_prefix_locally_constant_right (F : PartitionRateFamily)
    (p : ℝ≥0 → EInf) (t : ℝ≥0) (n : ℕ) :
    ∃ u : ℝ≥0, t < u ∧ ∀ s : ℝ≥0, t ≤ s → s < u →
      restrictInf n (regularizedProcess F s p) = restrictInf n (regularizedProcess F t p) := by
  classical
  have hfin (A : Finset (Fin n × Fin n)) :
      ∃ u : ℝ≥0, t < u ∧ ∀ s : ℝ≥0, t ≤ s → s < u → ∀ a ∈ A,
        ((regularizedProcess F s p).r a.1.val a.2.val ↔
          (regularizedProcess F t p).r a.1.val a.2.val) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨t + 1, by simp, by simp⟩
    | @insert a A ha ih =>
      obtain ⟨u, hu, hA⟩ := ih
      obtain ⟨v, hv, hrel⟩ := rationalRightEnvelope_locally_constant_right p t a.1.val a.2.val
      refine ⟨min u v, lt_min hu hv, ?_⟩
      intro s hts hsu b hb
      rcases Finset.mem_insert.mp hb with hb | hb
      · subst b
        exact hrel s hts (lt_min_iff.mp hsu).2
      · exact hA s hts (lt_min_iff.mp hsu).1 b hb
  obtain ⟨u, hu, hrel⟩ := hfin Finset.univ
  refine ⟨u, hu, fun s hts hsu => ?_⟩
  apply Setoid.ext
  intro a b
  exact hrel s hts hsu (a, b) (Finset.mem_univ _)

theorem regularizedProcess_correct (F : PartitionRateFamily) (hF : Coarsens F) :
    IsProbabilityMeasure (processLaw F) ∧
      Measurable (fun z : ℝ≥0 × (ℝ≥0 → EInf) => regularizedProcess F z.1 z.2) ∧
      (∀ p : ℝ≥0 → EInf, Monotone (fun t => regularizedProcess F t p)) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ), (F.chains n).HasFDD ⊥ (processLaw F)
        (fun t p => finitePartitionOfSetoid (Setoid.comap e (regularizedProcess F t p)))) :=
  ⟨processLaw_probability F, measurable_regularizedProcess_joint F,
    regularizedProcess_mono F, fun _ e => regularizedProcess_hasFDD_sampling F hF e⟩

end Rhone.Coalescent.PartitionRateFamily
