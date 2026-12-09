/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaContinuity

/-! # Infinite laws of sampling-consistent finite partition rate families -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

structure PartitionRateFamily where
  chains : ∀ n : ℕ, RateChain (Finpartition (univ : Finset (Fin n)))
  sampling : ∀ {m n : ℕ} (e : Fin m ↪ Fin n),
    (chains n).Lumps (restrictAlong e) (chains m)

namespace PartitionRateFamily

noncomputable def observationFamily (F : PartitionRateFamily) (I : Finset LambdaObservationIndex) :
    Measure (∀ i : I, LambdaObservationState i.val) :=
  ((F.chains (lambdaObservationSize I)).fddFinset ⊥
    (lambdaObservationTimes I)).map (lambdaObservationMap I)

theorem observationFamily_probability (F : PartitionRateFamily)
    (I : Finset LambdaObservationIndex) :
    IsProbabilityMeasure (observationFamily F I) := by
  let : IsProbabilityMeasure
      ((F.chains (lambdaObservationSize I)).fddFinset ⊥
        (lambdaObservationTimes I)) := finiteChain_fddFinset_probability _ _ _
  refine ⟨?_⟩
  rw [observationFamily,
    Measure.map_apply (Measurable.of_discrete (f := lambdaObservationMap I)) MeasurableSet.univ]
  simp

theorem observationFamily_projective (F : PartitionRateFamily) :
    IsProjectiveMeasureFamily (α := LambdaObservationState) (observationFamily F) := by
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
  have ht : (C.fddFinset ⊥ (lambdaObservationTimes I)).map timeMap =
      C.fddFinset ⊥ (lambdaObservationTimes J) :=
    (finiteChain_fddFinset_projective C ⊥ _ _ hT).symm
  have hs : (C.fddFinset ⊥ (lambdaObservationTimes J)).map spaceMap =
      D.fddFinset ⊥ (lambdaObservationTimes J) := by
    have h := finiteChain_fddFinset_map_lumps
      (F.sampling f) ⊥ (lambdaObservationTimes J)
    rw [restrictAlong_bot f.injective] at h
    exact h
  have h := congrArg (fun μ => μ.map (lambdaObservationMap J)) hs
  rw [← ht, Measure.map_map (Measurable.of_discrete (f := spaceMap))
    (Measurable.of_discrete (f := timeMap)),
    Measure.map_map (Measurable.of_discrete (f := lambdaObservationMap J))
      (Measurable.of_discrete (f := spaceMap ∘ timeMap))] at h
  rw [observationFamily, ← h, observationFamily,
    Measure.map_map (Finset.measurable_restrict₂ hJI)
      (Measurable.of_discrete (f := lambdaObservationMap I))]
  congr 1
  funext y i
  change restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) i.property))
      (restrictAlong f (y _)) =
    restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) (hJI i.property))) (y _)
  rw [← restrictAlong_comp]
  rfl

theorem observationLaw_existsUnique (F : PartitionRateFamily) :
    ∃! μ : Measure (∀ i, LambdaObservationState i),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (observationFamily F) := by
  let : ∀ I, IsProbabilityMeasure (observationFamily F I) :=
    observationFamily_probability F
  exact finite_projectiveLimit_existsUnique (X := LambdaObservationState)
    (observationFamily F) (observationFamily_projective F)

noncomputable def observationLaw (F : PartitionRateFamily) :
    Measure (∀ i, LambdaObservationState i) :=
  Classical.choose (observationLaw_existsUnique F).exists

theorem observationLaw_probability (F : PartitionRateFamily) :
    IsProbabilityMeasure (observationLaw F) :=
  (Classical.choose_spec (observationLaw_existsUnique F).exists).1

theorem observationLaw_projective (F : PartitionRateFamily) :
    IsProjectiveLimit (observationLaw F) (observationFamily F) :=
  (Classical.choose_spec (observationLaw_existsUnique F).exists).2

theorem observationFamily_sample (F : PartitionRateFamily)
    (I : Finset LambdaObservationIndex) (T : Finset ℝ≥0) (n : ℕ)
    (hn : n ≤ lambdaObservationSize I) (hI : ∀ t : T, (t.val, n) ∈ I) :
    (observationFamily F I).map (fun y t => y ⟨(t.val, n), hI t⟩) =
      (F.chains n).fddFinset ⊥ T := by
  have hT : T ⊆ lambdaObservationTimes I := by
    intro t ht
    exact Finset.mem_image.mpr ⟨(t, n), hI ⟨t, ht⟩, rfl⟩
  let C := F.chains (lambdaObservationSize I)
  let f : Fin n ↪ Fin (lambdaObservationSize I) := Fin.castLEEmb hn
  let timeMap := Finset.restrict₂ (π := fun _ : ℝ≥0 =>
    Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) hT
  let spaceMap : (T → Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) →
      (T → Finpartition (univ : Finset (Fin n))) := fun y t => restrictAlong f (y t)
  have ht : (C.fddFinset ⊥ (lambdaObservationTimes I)).map timeMap = C.fddFinset ⊥ T :=
    (finiteChain_fddFinset_projective C ⊥ _ _ hT).symm
  have hs : (C.fddFinset ⊥ T).map spaceMap =
      (F.chains n).fddFinset ⊥ T := by
    have h := finiteChain_fddFinset_map_lumps
      (F.sampling f) ⊥ T
    rw [restrictAlong_bot f.injective] at h
    exact h
  rw [← ht, Measure.map_map (Measurable.of_discrete (f := spaceMap))
    (Measurable.of_discrete (f := timeMap))] at hs
  rw [observationFamily, Measure.map_map (Measurable.of_discrete
    (f := fun (y : ∀ i : I, LambdaObservationState i.val) (t : T) => y ⟨(t.val, n), hI t⟩))
    (Measurable.of_discrete (f := lambdaObservationMap I))]
  exact hs

theorem observationLaw_sample (F : PartitionRateFamily)
    (T : Finset ℝ≥0) (n : ℕ) :
    (observationLaw F).map
      (fun (y : ∀ i, LambdaObservationState i) (t : T) => y (t.val, n)) =
      (F.chains n).fddFinset ⊥ T := by
  classical
  let I : Finset LambdaObservationIndex := (insert 0 T).product {n}
  have hI (t : T) : (t.val, n) ∈ I := by simp [I, t.property]
  have hn : n ≤ lambdaObservationSize I :=
    Finset.le_sup (f := Prod.snd) (show (0, n) ∈ I by simp [I])
  have h := congrArg (fun μ : Measure (∀ i : I, LambdaObservationState i.val) =>
    μ.map (fun y t => y ⟨(t.val, n), hI t⟩)) (observationLaw_projective F I)
  rw [Measure.map_map (Measurable.of_discrete (f := fun
    (y : ∀ i : I, LambdaObservationState i.val) (t : T) => y ⟨(t.val, n), hI t⟩))
    (Finset.measurable_restrict I)] at h
  exact h.trans (observationFamily_sample F I T n hn hI)

theorem observationLaw_step (F : PartitionRateFamily)
    (t : ℝ≥0) (n : ℕ) :
    ∀ᵐ y ∂observationLaw F, restrictLast (y (t, n + 1)) = y (t, n) := by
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
  have hfamily : ∀ᵐ z ∂observationFamily F I, z ∈ S := by
    unfold observationFamily
    apply (ae_map_iff (Measurable.of_discrete (f := lambdaObservationMap I)).aemeasurable hS).mpr
    exact Filter.Eventually.of_forall hobs
  rw [← observationLaw_projective F I] at hfamily
  have h := (ae_map_iff (Finset.measurable_restrict I).aemeasurable hS).mp hfamily
  exact h

theorem observationLaw_compatible (F : PartitionRateFamily)
    (t : ℝ≥0) :
    ∀ᵐ y ∂observationLaw F, CompatiblePartitionObservations (fun n => y (t, n)) := by
  simpa only [CompatiblePartitionObservations] using
    (ae_all_iff.mpr (fun n => observationLaw_step F t n))

noncomputable def processLaw (F : PartitionRateFamily) :
    Measure (ℝ≥0 → EInf) :=
  (observationLaw F).map (fun y t => infiniteLambdaProcess t y)

theorem processLaw_probability (F : PartitionRateFamily) :
    IsProbabilityMeasure (processLaw F) := by
  let : IsProbabilityMeasure (observationLaw F) := observationLaw_probability F
  refine ⟨?_⟩
  rw [processLaw, Measure.map_apply
    (measurable_pi_iff.2 measurable_infiniteLambdaProcess) MeasurableSet.univ]
  simp

theorem processLaw_finiteTimeSample (F : PartitionRateFamily) (T : Finset ℝ≥0) (n : ℕ) :
    (processLaw F).map
      (fun (p : ℝ≥0 → EInf) (t : T) =>
        finitePartitionOfSetoid (restrictInf n (p t.val))) =
      (F.chains n).fddFinset ⊥ T := by
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (p t.val))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t.val))
  rw [processLaw, Measure.map_map hm
    (measurable_pi_iff.2 measurable_infiniteLambdaProcess)]
  have hae : (fun (y : ∀ i, LambdaObservationState i) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (infiniteLambdaProcess t.val y))) =ᵐ[
        observationLaw F]
      (fun (y : ∀ i, LambdaObservationState i) (t : T) => y (t.val, n)) := by
    have h : ∀ᵐ y ∂observationLaw F,
        ∀ t : T, CompatiblePartitionObservations (fun n => y (t.val, n)) :=
      ae_all_iff.mpr fun t => observationLaw_compatible F t.val
    filter_upwards [h] with y hy
    funext t
    rw [infiniteLambdaProcess, infinitePartitionOfObservations_restrict _ (hy t),
      finitePartitionOfSetoid_finpartitionSetoid]
  change (observationLaw F).map (fun (y : ∀ i, LambdaObservationState i) (t : T) =>
    finitePartitionOfSetoid (restrictInf n (infiniteLambdaProcess t.val y))) = _
  rw [Measure.map_congr hae]
  exact observationLaw_sample F T n

theorem processLaw_finiteSampling (F : PartitionRateFamily) (T : Finset ℝ≥0)
    {n : ℕ} (e : Fin n ↪ ℕ) :
    (processLaw F).map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (Setoid.comap e (p t.val))) =
      (F.chains n).fddFinset ⊥ T := by
  let N : ℕ := Finset.univ.sup fun i : Fin n => e i + 1
  have heN (i : Fin n) : e i < N := lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun i : Fin n => e i + 1) (Finset.mem_univ i))
  let f : Fin n ↪ Fin N :=
    ⟨fun i => ⟨e i, heN i⟩, fun i j h => e.injective (congrArg Fin.val h)⟩
  have hfun : (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (Setoid.comap e (p t.val))) =
      (fun (y : T → Finpartition (univ : Finset (Fin N))) (t : T) => restrictAlong f (y t)) ∘
        (fun (p : ℝ≥0 → EInf) (t : T) =>
          finitePartitionOfSetoid (restrictInf N (p t.val))) := by
    funext p t
    rw [Function.comp_apply, finitePartitionOfSetoid_restrictAlong]
    rfl
  have hm0 : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf N (p t.val))) :=
    measurable_pi_iff.2 fun t =>
      (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf N).comp (measurable_pi_apply t.val))
  have hm1 : Measurable (fun (y : T → Finpartition (univ : Finset (Fin N))) (t : T) =>
      restrictAlong f (y t)) := Measurable.of_discrete
  rw [hfun, ← Measure.map_map hm1 hm0, processLaw_finiteTimeSample F T N]
  have h := finiteChain_fddFinset_map_lumps
    (F.sampling f) ⊥ T
  rw [restrictAlong_bot f.injective] at h
  exact h

theorem processLaw_unique (F : PartitionRateFamily)
    (μ : Measure (ℝ≥0 → EInf))
    (hμ : ∀ (T : Finset ℝ≥0) (n : ℕ), μ.map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (restrictInf n (p t.val))) =
        (F.chains n).fddFinset ⊥ T) :
    μ = processLaw F := by
  have hjoint : IsProjectiveLimit (μ.map lambdaProcessObservation)
      (observationFamily F) := by
    intro I
    have h := congrArg (fun ν => ν.map (lambdaObservationMap I))
      (hμ (lambdaObservationTimes I) (lambdaObservationSize I))
    have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : lambdaObservationTimes I) =>
        finitePartitionOfSetoid (restrictInf (lambdaObservationSize I) (p t.val))) :=
      measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf _).comp (measurable_pi_apply t.val))
    rw [Measure.map_map (Measurable.of_discrete (f := lambdaObservationMap I)) hm] at h
    have he : lambdaObservationMap I ∘
        (fun (p : ℝ≥0 → EInf) (t : lambdaObservationTimes I) =>
          finitePartitionOfSetoid (restrictInf (lambdaObservationSize I) (p t.val))) =
        I.restrict ∘ lambdaProcessObservation := by
      funext p i
      change restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) i.property))
        (finitePartitionOfSetoid (restrictInf (lambdaObservationSize I) (p i.val.1))) = _
      exact finitePartitionOfSetoid_restrictAlong
        (Fin.castLEEmb (Finset.le_sup (f := Prod.snd) i.property))
        (restrictInf (lambdaObservationSize I) (p i.val.1))
    rw [he] at h
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_lambdaProcessObservation]
    exact h
  let : ∀ I, IsProbabilityMeasure (observationFamily F I) :=
    observationFamily_probability F
  have hobs : μ.map lambdaProcessObservation = observationLaw F :=
    hjoint.unique (observationLaw_projective F)
  have h := congrArg (fun ν => ν.map (fun y t => infiniteLambdaProcess t y)) hobs
  rw [Measure.map_map (measurable_pi_iff.2 measurable_infiniteLambdaProcess)
    measurable_lambdaProcessObservation] at h
  have he : (fun y t => infiniteLambdaProcess t y) ∘ lambdaProcessObservation = id :=
    funext infiniteLambdaProcess_observe
  rw [he, Measure.map_id] at h
  exact h

theorem processLaw_exchangeable (F : PartitionRateFamily) (σ : Equiv.Perm ℕ) :
    (processLaw F).map (fun p t => permAction σ (p t)) = processLaw F := by
  apply processLaw_unique F
  intro T n
  have hp : Measurable (fun (p : ℝ≥0 → EInf) t => permAction σ (p t)) :=
    measurable_pi_iff.2 fun t => (measurable_permAction σ).comp (measurable_pi_apply t)
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (p t.val))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t.val))
  rw [Measure.map_map hm hp]
  let e : Fin n ↪ ℕ :=
    ⟨fun i => σ.symm i, σ.symm.injective.comp Fin.val_injective⟩
  exact processLaw_finiteSampling F T e

theorem processLaw_hasFDD (F : PartitionRateFamily) (n : ℕ) :
    (F.chains n).HasFDD ⊥ (processLaw F)
      (fun t p => finitePartitionOfSetoid (restrictInf n (p t))) := by
  apply finiteChain_hasFDD_of_fddFinset
  · intro t
    exact (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t))
  · exact fun T => processLaw_finiteTimeSample F T n

theorem processLaw_hasFDD_sampling (F : PartitionRateFamily) {n : ℕ} (e : Fin n ↪ ℕ) :
    (F.chains n).HasFDD ⊥ (processLaw F)
      (fun t p => finitePartitionOfSetoid (Setoid.comap e (p t))) := by
  obtain ⟨N, f, hf⟩ : ∃ (N : ℕ) (f : Fin n ↪ Fin N), ∀ i, (f i).val = e i := by
    let N := Finset.univ.sup fun i : Fin n => e i + 1
    have hN (i : Fin n) : e i < N := lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun i : Fin n => e i + 1) (Finset.mem_univ i))
    exact ⟨N, ⟨fun i => ⟨e i, hN i⟩, fun i j h => e.injective (congrArg Fin.val h)⟩,
      fun _ => rfl⟩
  have h := (F.sampling f).hasFDD_comp (processLaw_hasFDD F N)
  rw [restrictAlong_bot f.injective] at h
  convert h using 1
  funext t p
  rw [finitePartitionOfSetoid_restrictAlong]
  congr 1
  apply Setoid.ext
  intro i j
  change (p t).r (e i) (e j) ↔ (p t).r (f i).val (f j).val
  rw [hf, hf]

theorem processLaw_existsUnique (F : PartitionRateFamily) :
    ∃! μ : Measure (ℝ≥0 → EInf), IsProbabilityMeasure μ ∧
      ∀ n : ℕ, (F.chains n).HasFDD ⊥ μ
        (fun t p => finitePartitionOfSetoid (restrictInf n (p t))) := by
  refine ⟨processLaw F, ⟨processLaw_probability F, processLaw_hasFDD F⟩, ?_⟩
  intro μ hμ
  apply processLaw_unique F
  intro T n
  have h := (hμ.2 n).map_restrict T
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : ℝ≥0) =>
      finitePartitionOfSetoid (restrictInf n (p t))) :=
    measurable_pi_iff.mpr fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t))
  rw [Measure.map_map (Finset.measurable_restrict T) hm] at h
  exact h

def Coarsens (F : PartitionRateFamily) : Prop :=
  ∀ n : ℕ, ∀ π σ : Finpartition (univ : Finset (Fin n)), ¬π ≤ σ → (F.chains n).Q π σ = 0

end PartitionRateFamily
end Rhone.Coalescent
