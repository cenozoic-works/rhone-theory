/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyTransition
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyRegularization

/-! # Infinite partition rate-family laws from arbitrary initial partitions -/

@[expose] public section

namespace Rhone.Coalescent.PartitionRateFamily

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

noncomputable def observationFamily_from (F : PartitionRateFamily) (R : EInf)
    (I : Finset LambdaObservationIndex) :
    Measure (∀ i : I, LambdaObservationState i.val) :=
  ((F.chains (lambdaObservationSize I)).fddFinset (transitionPrefix (lambdaObservationSize I) R)
    (lambdaObservationTimes I)).map (lambdaObservationMap I)

instance observationFamily_probability_from (F : PartitionRateFamily) (R : EInf)
    (I : Finset LambdaObservationIndex) :
    IsProbabilityMeasure (observationFamily_from F R I) := by
  let : IsProbabilityMeasure
      ((F.chains (lambdaObservationSize I)).fddFinset (transitionPrefix (lambdaObservationSize I) R)
        (lambdaObservationTimes I)) := finiteChain_fddFinset_probability _ _ _
  refine ⟨?_⟩
  rw [observationFamily_from,
    Measure.map_apply (Measurable.of_discrete (f := lambdaObservationMap I)) MeasurableSet.univ]
  simp

theorem observationFamily_projective_from (F : PartitionRateFamily) (R : EInf) :
    IsProjectiveMeasureFamily (α := LambdaObservationState) (observationFamily_from F R) := by
  intro I J hJI
  have hN : lambdaObservationSize J ≤ lambdaObservationSize I := Finset.sup_mono hJI
  have hT : lambdaObservationTimes J ⊆ lambdaObservationTimes I := Finset.image_mono _ hJI
  let C := F.chains (lambdaObservationSize I)
  let D := F.chains (lambdaObservationSize J)
  let f : Fin (lambdaObservationSize J) ↪ Fin (lambdaObservationSize I) := Fin.castLEEmb hN
  let timeMap := Finset.restrict₂ (π := fun _ : ℝ≥0 =>
    Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) hT
  let spaceMap : (lambdaObservationTimes J →
      Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) →
      (lambdaObservationTimes J → Finpartition (univ : Finset (Fin (lambdaObservationSize J)))) :=
    fun y t => restrictAlong f (y t)
  let x := transitionPrefix (lambdaObservationSize I) R
  have ht : (C.fddFinset x (lambdaObservationTimes I)).map timeMap =
      C.fddFinset (transitionPrefix (lambdaObservationSize I) R) (lambdaObservationTimes J) :=
    (finiteChain_fddFinset_projective C (transitionPrefix (lambdaObservationSize I) R) _ _ hT).symm
  have hs : (C.fddFinset x (lambdaObservationTimes J)).map spaceMap =
      D.fddFinset (transitionPrefix (lambdaObservationSize J) R) (lambdaObservationTimes J) := by
    have h := finiteChain_fddFinset_map_lumps
      (F.sampling f) (transitionPrefix (lambdaObservationSize I) R) (lambdaObservationTimes J)
    rw [restrictAlong_transitionPrefix] at h
    exact h
  have h := congrArg (fun μ => μ.map (lambdaObservationMap J)) hs
  rw [← ht, Measure.map_map (Measurable.of_discrete (f := spaceMap))
    (Measurable.of_discrete (f := timeMap)),
    Measure.map_map (Measurable.of_discrete (f := lambdaObservationMap J))
      (Measurable.of_discrete (f := spaceMap ∘ timeMap))] at h
  rw [observationFamily_from, ← h, observationFamily_from,
    Measure.map_map (Finset.measurable_restrict₂ hJI)
      (Measurable.of_discrete (f := lambdaObservationMap I))]
  congr 1
  funext y i
  change restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) i.property))
      (restrictAlong f (y _)) =
    restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) (hJI i.property))) (y _)
  rw [← restrictAlong_comp]
  rfl

theorem observationLaw_existsUnique_from (F : PartitionRateFamily) (R : EInf) :
    ∃! μ : Measure (∀ i, LambdaObservationState i),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (observationFamily_from F R) := by
  let : ∀ I, IsProbabilityMeasure (observationFamily_from F R I) :=
    observationFamily_probability_from F R
  exact finite_projectiveLimit_existsUnique (X := LambdaObservationState)
    (observationFamily_from F R) (observationFamily_projective_from F R)

noncomputable def observationLaw_from (F : PartitionRateFamily) (R : EInf) :
    Measure (∀ i, LambdaObservationState i) :=
  Classical.choose (observationLaw_existsUnique_from F R).exists

instance observationLaw_probability_from (F : PartitionRateFamily) (R : EInf) :
    IsProbabilityMeasure (observationLaw_from F R) :=
  (Classical.choose_spec (observationLaw_existsUnique_from F R).exists).1

theorem observationLaw_projective_from (F : PartitionRateFamily) (R : EInf) :
    IsProjectiveLimit (observationLaw_from F R) (observationFamily_from F R) :=
  (Classical.choose_spec (observationLaw_existsUnique_from F R).exists).2

theorem observationFamily_sample_from (F : PartitionRateFamily) (R : EInf)
    (I : Finset LambdaObservationIndex) (T : Finset ℝ≥0) (n : ℕ)
    (hn : n ≤ lambdaObservationSize I) (hI : ∀ t : T, (t.val, n) ∈ I) :
    (observationFamily_from F R I).map (fun y t => y ⟨(t.val, n), hI t⟩) =
      (F.chains n).fddFinset (transitionPrefix n R) T := by
  have hT : T ⊆ lambdaObservationTimes I := by
    intro t ht
    exact Finset.mem_image.mpr ⟨(t, n), hI ⟨t, ht⟩, rfl⟩
  let C := F.chains (lambdaObservationSize I)
  let f : Fin n ↪ Fin (lambdaObservationSize I) := Fin.castLEEmb hn
  let timeMap := Finset.restrict₂ (π := fun _ : ℝ≥0 =>
    Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) hT
  let spaceMap : (T → Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) →
      (T → Finpartition (univ : Finset (Fin n))) := fun y t => restrictAlong f (y t)
  let x := transitionPrefix (lambdaObservationSize I) R
  have ht : (C.fddFinset x (lambdaObservationTimes I)).map timeMap = C.fddFinset x T :=
    (finiteChain_fddFinset_projective C (transitionPrefix (lambdaObservationSize I) R) _ _ hT).symm
  have hs : (C.fddFinset (transitionPrefix (lambdaObservationSize I) R) T).map spaceMap =
      (F.chains n).fddFinset (transitionPrefix n R) T := by
    have h := finiteChain_fddFinset_map_lumps
      (F.sampling f) (transitionPrefix (lambdaObservationSize I) R) T
    rw [restrictAlong_transitionPrefix] at h
    exact h
  rw [← ht, Measure.map_map (Measurable.of_discrete (f := spaceMap))
    (Measurable.of_discrete (f := timeMap))] at hs
  rw [observationFamily_from, Measure.map_map (Measurable.of_discrete
    (f := fun (y : ∀ i : I, LambdaObservationState i.val) (t : T) => y ⟨(t.val, n), hI t⟩))
    (Measurable.of_discrete (f := lambdaObservationMap I))]
  exact hs

theorem observationLaw_sample_from (F : PartitionRateFamily) (R : EInf)
    (T : Finset ℝ≥0) (n : ℕ) :
    (observationLaw_from F R).map
      (fun (y : ∀ i, LambdaObservationState i) (t : T) => y (t.val, n)) =
      (F.chains n).fddFinset (transitionPrefix n R) T := by
  classical
  let I : Finset LambdaObservationIndex := (insert 0 T).product {n}
  have hI (t : T) : (t.val, n) ∈ I := by simp [I, t.property]
  have hn : n ≤ lambdaObservationSize I :=
    Finset.le_sup (f := Prod.snd) (show (0, n) ∈ I by simp [I])
  have h := congrArg (fun μ : Measure (∀ i : I, LambdaObservationState i.val) =>
    μ.map (fun y t => y ⟨(t.val, n), hI t⟩)) (observationLaw_projective_from F R I)
  rw [Measure.map_map (Measurable.of_discrete (f := fun
    (y : ∀ i : I, LambdaObservationState i.val) (t : T) => y ⟨(t.val, n), hI t⟩))
    (Finset.measurable_restrict I)] at h
  exact h.trans (observationFamily_sample_from F R I T n hn hI)

theorem observationLaw_step_from (F : PartitionRateFamily) (R : EInf)
    (t : ℝ≥0) (n : ℕ) :
    ∀ᵐ y ∂observationLaw_from F R, restrictLast (y (t, n + 1)) = y (t, n) := by
  classical
  let I : Finset LambdaObservationIndex := {(t, n), (t, n + 1)}
  let i : I := ⟨(t, n), by simp [I]⟩
  let j : I := ⟨(t, n + 1), by simp [I]⟩
  let S : Set (∀ a : I, LambdaObservationState a.val) :=
    {y | restrictLast (y j) = y i}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((Measurable.of_discrete (f := restrictLast)).comp (measurable_pi_apply j))
    (measurable_pi_apply i)
  have hobs : ∀ z, lambdaObservationMap I z ∈ S := by
    intro z
    change restrictLast (restrictAlong (Fin.castLE _) (z _)) =
      restrictAlong (Fin.castLE _) (z _)
    rw [restrictLast_eq_restrictAlong, ← restrictAlong_comp]
    rfl
  have hfamily : ∀ᵐ z ∂observationFamily_from F R I, z ∈ S := by
    unfold observationFamily_from
    apply (ae_map_iff (Measurable.of_discrete (f := lambdaObservationMap I)).aemeasurable hS).mpr
    exact Filter.Eventually.of_forall hobs
  rw [← observationLaw_projective_from F R I] at hfamily
  have h := (ae_map_iff (Finset.measurable_restrict I).aemeasurable hS).mp hfamily
  exact h

theorem observationLaw_compatible_from (F : PartitionRateFamily) (R : EInf)
    (t : ℝ≥0) :
    ∀ᵐ y ∂observationLaw_from F R, CompatiblePartitionObservations (fun n => y (t, n)) := by
  simpa only [CompatiblePartitionObservations] using
    (ae_all_iff.mpr (fun n => observationLaw_step_from F R t n))

noncomputable def processLaw_from (F : PartitionRateFamily) (R : EInf) :
    Measure (ℝ≥0 → EInf) :=
  (observationLaw_from F R).map (fun y t => infiniteLambdaProcess t y)

instance processLaw_probability_from (F : PartitionRateFamily) (R : EInf) :
    IsProbabilityMeasure (processLaw_from F R) := by
  let : IsProbabilityMeasure (observationLaw_from F R) := observationLaw_probability_from F R
  refine ⟨?_⟩
  rw [processLaw_from, Measure.map_apply
    (measurable_pi_iff.2 measurable_infiniteLambdaProcess) MeasurableSet.univ]
  simp

theorem processLaw_finiteTimeSample_from (F : PartitionRateFamily) (R : EInf)
    (T : Finset ℝ≥0) (n : ℕ) :
    (processLaw_from F R).map
      (fun (p : ℝ≥0 → EInf) (t : T) =>
        finitePartitionOfSetoid (restrictInf n (p t.val))) =
      (F.chains n).fddFinset (transitionPrefix n R) T := by
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (p t.val))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t.val))
  rw [processLaw_from, Measure.map_map hm
    (measurable_pi_iff.2 measurable_infiniteLambdaProcess)]
  have hae : (fun (y : ∀ i, LambdaObservationState i) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (infiniteLambdaProcess t.val y))) =ᵐ[
        observationLaw_from F R]
      (fun (y : ∀ i, LambdaObservationState i) (t : T) => y (t.val, n)) := by
    have h : ∀ᵐ y ∂observationLaw_from F R,
        ∀ t : T, CompatiblePartitionObservations (fun n => y (t.val, n)) :=
      ae_all_iff.mpr fun t => observationLaw_compatible_from F R t.val
    filter_upwards [h] with y hy
    funext t
    rw [infiniteLambdaProcess, infinitePartitionOfObservations_restrict _ (hy t),
      finitePartitionOfSetoid_finpartitionSetoid]
  change (observationLaw_from F R).map (fun (y : ∀ i, LambdaObservationState i) (t : T) =>
    finitePartitionOfSetoid (restrictInf n (infiniteLambdaProcess t.val y))) = _
  rw [Measure.map_congr hae]
  exact observationLaw_sample_from F R T n

theorem processLaw_hasFDD_from (F : PartitionRateFamily) (R : EInf) (n : ℕ) :
    (F.chains n).HasFDD (transitionPrefix n R) (processLaw_from F R)
      (fun t p => finitePartitionOfSetoid (restrictInf n (p t))) := by
  apply finiteChain_hasFDD_of_fddFinset
  · intro t
    exact (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t))
  · exact fun T => processLaw_finiteTimeSample_from F R T n

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_observationLaw_from (F : PartitionRateFamily) :
    Measurable (observationLaw_from F) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro S hS
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders S).mp hS
  have he (R : EInf) : observationLaw_from F R (cylinder I A) =
      observationFamily_from F R I A := by
    change observationLaw_from F R (I.restrict ⁻¹' A) = _
    rw [← Measure.map_apply (Finset.measurable_restrict I) hA, observationLaw_projective_from]
  simp_rw [he]
  let q (π : Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) :=
    ((F.chains (lambdaObservationSize I)).fddFinset π
      (lambdaObservationTimes I)).map (lambdaObservationMap I) A
  have hq : Measurable q := Measurable.of_discrete
  exact hq.comp (measurable_transitionPrefix _)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_processLaw_from (F : PartitionRateFamily) : Measurable (processLaw_from F) :=
  (Measure.measurable_map _ (measurable_pi_iff.2 measurable_infiniteLambdaProcess)).comp
    (measurable_observationLaw_from F)

theorem processLaw_finite_ae_le_from (F : PartitionRateFamily) (R : EInf)
    (hF : Coarsens F)
    (n : ℕ) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ p ∂processLaw_from F R, finitePartitionOfSetoid (restrictInf n (p s)) ≤
      finitePartitionOfSetoid (restrictInf n (p t)) :=
  finiteChain_hasFDD_ae_le (hF n) (processLaw_hasFDD_from F R n) s t hst

theorem processLaw_ae_le_from (F : PartitionRateFamily) (R : EInf)
    (hF : Coarsens F) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ p ∂processLaw_from F R, p s ≤ p t := by
  have h : ∀ᵐ p ∂processLaw_from F R,
      ∀ n, finitePartitionOfSetoid (restrictInf n (p s)) ≤
        finitePartitionOfSetoid (restrictInf n (p t)) :=
    ae_all_iff.mpr fun n => processLaw_finite_ae_le_from F R hF n s t hst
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

private theorem processLaw_exists_rat_small_gain_from (F : PartitionRateFamily) (R : EInf)
    (s : ℝ≥0) (i j : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧
      processLaw_from F R
        {p | (p (Real.toNNReal q)).r i j ∧ ¬(p s).r i j} < ε := by
  let n := max i j + 1
  let a : Fin n := ⟨i, by dsimp [n]; omega⟩
  let b : Fin n := ⟨j, by dsimp [n]; omega⟩
  let B : Finpartition (univ : Finset (Fin n)) →
      Finpartition (univ : Finset (Fin n)) → Prop :=
    fun π σ => (finpartitionSetoid σ).r a b ∧ ¬(finpartitionSetoid π).r a b
  obtain ⟨q, hq, he⟩ := finiteChain_hasFDD_exists_rat_small_event
    (processLaw_hasFDD_from F R n) s B (fun y h => h.2 h.1) ε hε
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

theorem regularizedProcess_ae_eq_from (F : PartitionRateFamily) (R : EInf)
    (hF : Coarsens F) (t : ℝ≥0) :
    regularizedProcess F t =ᵐ[processLaw_from F R] fun p => p t := by
  apply rationalRightEnvelope_ae_eq (processLaw_from F R)
    (fun (s : ℝ≥0) (p : ℝ≥0 → EInf) => p s) t
  · intro q hq
    apply processLaw_ae_le_from F R hF
    change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)]
    exact hq.le
  · exact fun i j ε hε => processLaw_exists_rat_small_gain_from F R t i j ε hε

end Rhone.Coalescent.PartitionRateFamily
