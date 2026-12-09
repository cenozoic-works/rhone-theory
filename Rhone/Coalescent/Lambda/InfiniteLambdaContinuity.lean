/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaCoarsening
public import Rhone.Coalescent.Lambda.InfiniteLambdaRegularization

/-! # Finite-coordinate continuity and a coarsening infinite Lambda realization -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition Set Filter
open scoped NNReal ENNReal ExchangeablePartition Topology
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def finiteChainTwoTimeEventMass (R : RateChain S) (x : S) (s : ℝ)
    (B : S → S → Prop) (u : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑ y : Fin 2 → S, if B (y 0) (y 1) then
    ENNReal.ofReal (R.semigroup s x (y 0) * R.semigroup (u - s) (y 0) (y 1)) else 0

theorem continuous_finiteChainTwoTimeEventMass (R : RateChain S) (x : S) (s : ℝ)
    (B : S → S → Prop) : Continuous (finiteChainTwoTimeEventMass R x s B) := by
  classical
  unfold finiteChainTwoTimeEventMass
  apply continuous_finsetSum
  intro y _
  by_cases hB : B (y 0) (y 1)
  · simp only [hB, ↓reduceIte]
    apply ENNReal.continuous_ofReal.comp
    apply continuous_const.mul
    have hc : Continuous (fun u : ℝ => R.semigroup u (y 0) (y 1)) :=
      continuous_iff_continuousAt.mpr fun u => (R.hasDerivAt_semigroup u _ _).continuousAt
    exact hc.comp (continuous_id.sub continuous_const)
  · simp only [hB, ↓reduceIte]
    exact continuous_const

theorem finiteChainTwoTimeEventMass_diag (R : RateChain S) (x : S) (s : ℝ)
    (B : S → S → Prop) (hB : ∀ y, ¬B y y) :
    finiteChainTwoTimeEventMass R x s B s = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro y _
  by_cases hb : B (y 0) (y 1)
  · have hne : y 0 ≠ y 1 := fun h => hB _ (h ▸ hb)
    simp only [hb, ↓reduceIte, sub_self, R.semigroup_zero, Matrix.one_apply_ne hne,
      mul_zero, ENNReal.ofReal_zero]
  · simp only [hb, ↓reduceIte]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem finiteChain_hasFDD_twoTimeEvent {Ω : Type*} [MeasurableSpace Ω]
    {R : RateChain S} {x : S} {P : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hX : R.HasFDD x P X) (s t : ℝ≥0) (hst : s ≤ t) (B : S → S → Prop) :
    P {ω | B (X s ω) (X t ω)} = finiteChainTwoTimeEventMass R x s B t := by
  classical
  let times : Fin 2 → ℝ≥0 := Fin.cons s (fun _ => t)
  have ht : Monotone times := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    exact hst
  have h := congrArg (fun ν : Measure (Fin 2 → S) => ν {y | B (y 0) (y 1)})
    (hX.map_fdd 2 times ht)
  have hm : Measurable (fun ω i => X (times i) ω) :=
    measurable_pi_iff.2 fun i => hX.measurable _
  rw [Measure.map_apply hm MeasurableSet.of_discrete, RateChain.fdd,
    Measure.finsetSum_apply] at h
  change P {ω | B (X s ω) (X t ω)} = _ at h
  rw [h]
  unfold finiteChainTwoTimeEventMass
  apply Finset.sum_congr rfl
  intro y _
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases hb : B (y 0) (y 1)
  · simp only [hb, ↓reduceIte, mul_one]
    congr 1
    rw [RateChain.fddMass_succ, RateChain.fddMass_one]
    rfl
  · simp only [hb, ↓reduceIte, mul_zero]

theorem finiteChain_hasFDD_exists_rat_small_event {Ω : Type*} [MeasurableSpace Ω]
    {R : RateChain S} {x : S} {P : Measure Ω} {X : ℝ≥0 → Ω → S}
    (hX : R.HasFDD x P X) (s : ℝ≥0) (B : S → S → Prop) (hB : ∀ y, ¬B y y)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧
      P {ω | B (X s ω) (X (Real.toNNReal q) ω)} < ε := by
  have hc : ContinuousAt (finiteChainTwoTimeEventMass R x s B) (s : ℝ) :=
    (continuous_finiteChainTwoTimeEventMass R x s B).continuousAt
  have hF : finiteChainTwoTimeEventMass R x s B s < ε := by
    rw [finiteChainTwoTimeEventMass_diag R x s B hB]
    exact hε
  have hn : {u : ℝ | finiteChainTwoTimeEventMass R x s B u < ε} ∈ 𝓝 (s : ℝ) :=
    hc.preimage_mem_nhds (Iio_mem_nhds hF)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨q, hsq, hqδ⟩ := exists_rat_btwn (show (s : ℝ) < s + δ by linarith)
  have hq0 : 0 ≤ (q : ℝ) := s.coe_nonneg.trans hsq.le
  have hst : s ≤ Real.toNNReal (q : ℝ) := by
    change (s : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ hq0]
    exact hsq.le
  refine ⟨q, hsq, ?_⟩
  rw [finiteChain_hasFDD_twoTimeEvent hX s _ hst B]
  have hb : (q : ℝ) ∈ Metric.ball (s : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]
    linarith
  have he : finiteChainTwoTimeEventMass R x s B (q : ℝ) < ε := hball hb
  simpa only [Real.coe_toNNReal _ hq0] using he

theorem infiniteLambdaProcessLaw_exists_rat_small_gain {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (s : ℝ≥0) (i j : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧
      infiniteLambdaProcessLaw hΛ
        {p | (p (Real.toNNReal q)).r i j ∧ ¬(p s).r i j} < ε := by
  let n := max i j + 1
  let a : Fin n := ⟨i, by dsimp [n]; omega⟩
  let b : Fin n := ⟨j, by dsimp [n]; omega⟩
  let B : Finpartition (univ : Finset (Fin n)) →
      Finpartition (univ : Finset (Fin n)) → Prop :=
    fun π σ => (finpartitionSetoid σ).r a b ∧ ¬(finpartitionSetoid π).r a b
  obtain ⟨q, hq, he⟩ := finiteChain_hasFDD_exists_rat_small_event
    (infiniteLambdaProcessLaw_hasFDD hΛ n) s B (fun y h => h.2 h.1) ε hε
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
def regularizedInfiniteLambdaProcess (t : ℝ≥0) (p : ℝ≥0 → EInf) : EInf :=
  rationalRightEnvelope p t

theorem regularizedInfiniteLambdaProcess_mono (p : ℝ≥0 → EInf) :
    Monotone (fun t => regularizedInfiniteLambdaProcess t p) := rationalRightEnvelope_mono p

theorem measurable_regularizedInfiniteLambdaProcess (t : ℝ≥0) :
    Measurable (regularizedInfiniteLambdaProcess t) :=
  measurable_rationalRightEnvelope (fun (s : ℝ≥0) (p : ℝ≥0 → EInf) => p s)
    (fun q => measurable_pi_apply (Real.toNNReal q)) t

theorem measurable_regularizedInfiniteLambdaProcess_joint :
    Measurable (fun z : ℝ≥0 × (ℝ≥0 → EInf) => regularizedInfiniteLambdaProcess z.1 z.2) :=
  measurable_rationalRightEnvelope_joint (fun (s : ℝ≥0) (p : ℝ≥0 → EInf) => p s)
    (fun q => measurable_pi_apply (Real.toNNReal q))

theorem regularizedInfiniteLambdaProcess_ae_eq {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) :
    regularizedInfiniteLambdaProcess t =ᵐ[infiniteLambdaProcessLaw hΛ] fun p => p t := by
  apply rationalRightEnvelope_ae_eq (infiniteLambdaProcessLaw hΛ)
    (fun (s : ℝ≥0) (p : ℝ≥0 → EInf) => p s) t
  · intro q hq
    apply infiniteLambdaProcessLaw_ae_le hΛ
    change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)]
    exact hq.le
  · exact fun i j ε hε => infiniteLambdaProcessLaw_exists_rat_small_gain hΛ t i j ε hε

/-- Source: berestycki2009, sec. 3.1, Definition 3.1, p. 65. -/
theorem regularizedInfiniteLambdaProcess_hasFDD {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (n : ℕ) :
    (lambdaPartitionChain (Fin n) Λ).HasFDD ⊥ (infiniteLambdaProcessLaw hΛ)
      (fun t p =>
        finitePartitionOfSetoid (restrictInf n (regularizedInfiniteLambdaProcess t p))) := by
  refine ⟨fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
    ((measurable_restrictInf n).comp (measurable_regularizedInfiniteLambdaProcess t)), ?_⟩
  intro k times hmono
  have he : (fun p i =>
      finitePartitionOfSetoid (restrictInf n (regularizedInfiniteLambdaProcess (times i) p))) =ᵐ[
        infiniteLambdaProcessLaw hΛ]
      (fun p i => finitePartitionOfSetoid (restrictInf n (p (times i)))) := by
    have h : ∀ᵐ p ∂infiniteLambdaProcessLaw hΛ,
        ∀ i, regularizedInfiniteLambdaProcess (times i) p = p (times i) :=
      ae_all_iff.mpr fun i => regularizedInfiniteLambdaProcess_ae_eq hΛ (times i)
    filter_upwards [h] with p hp
    funext i
    rw [hp i]
  rw [Measure.map_congr he]
  exact (infiniteLambdaProcessLaw_hasFDD hΛ n).map_fdd k times hmono

theorem regularizedInfiniteLambdaProcess_law {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    (infiniteLambdaProcessLaw hΛ).map (fun p t => regularizedInfiniteLambdaProcess t p) =
      infiniteLambdaProcessLaw hΛ := by
  let : IsProbabilityMeasure (infiniteLambdaProcessLaw hΛ) :=
    infiniteLambdaProcessLaw_probability hΛ
  have h := ProbabilityTheory.map_eq_of_forall_ae_eq
    (X := fun t p => regularizedInfiniteLambdaProcess t p)
    (Y := fun (t : ℝ≥0) (p : ℝ≥0 → EInf) => p t)
    (P := infiniteLambdaProcessLaw hΛ)
    (measurable_pi_iff.2 measurable_regularizedInfiniteLambdaProcess).aemeasurable
    measurable_id.aemeasurable (regularizedInfiniteLambdaProcess_ae_eq hΛ)
  exact h.trans Measure.map_id

end Rhone.Coalescent
