/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaTimeLaw
public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit

/-! # Infinite Lambda partition processes from their joint finite observations -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

abbrev LambdaObservationIndex := ℝ≥0 × ℕ

abbrev LambdaObservationState (i : LambdaObservationIndex) :=
  Finpartition (univ : Finset (Fin i.2))

abbrev lambdaObservationSize (I : Finset LambdaObservationIndex) : ℕ := I.sup Prod.snd

noncomputable def lambdaObservationTimes (I : Finset LambdaObservationIndex) : Finset ℝ≥0 :=
  I.image Prod.fst

def lambdaObservationMap (I : Finset LambdaObservationIndex)
    (y : lambdaObservationTimes I → Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) :
    ∀ i : I, LambdaObservationState i.val :=
  fun i => restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) i.property))
    (y ⟨i.val.1, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩)

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
noncomputable def lambdaObservationFamily (Λ : Measure ℝ) (I : Finset LambdaObservationIndex) :
    Measure (∀ i : I, LambdaObservationState i.val) :=
  ((lambdaPartitionChain (Fin (lambdaObservationSize I)) Λ).fddFinset ⊥
    (lambdaObservationTimes I)).map (lambdaObservationMap I)

theorem lambdaObservationFamily_probability (Λ : Measure ℝ) (I : Finset LambdaObservationIndex) :
    IsProbabilityMeasure (lambdaObservationFamily Λ I) := by
  let : IsProbabilityMeasure
      ((lambdaPartitionChain (Fin (lambdaObservationSize I)) Λ).fddFinset ⊥
        (lambdaObservationTimes I)) := finiteChain_fddFinset_probability _ _ _
  refine ⟨?_⟩
  rw [lambdaObservationFamily,
    Measure.map_apply (Measurable.of_discrete (f := lambdaObservationMap I)) MeasurableSet.univ]
  simp

theorem lambdaObservationFamily_projective {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    IsProjectiveMeasureFamily (α := LambdaObservationState) (lambdaObservationFamily Λ) := by
  intro I J hJI
  have hN : lambdaObservationSize J ≤ lambdaObservationSize I := Finset.sup_mono hJI
  have hT : lambdaObservationTimes J ⊆ lambdaObservationTimes I := Finset.image_mono _ hJI
  let C := lambdaPartitionChain (Fin (lambdaObservationSize I)) Λ
  let D := lambdaPartitionChain (Fin (lambdaObservationSize J)) Λ
  let f : Fin (lambdaObservationSize J) → Fin (lambdaObservationSize I) := Fin.castLE hN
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
      (lambdaPartitionChain_lumps_restrictAlong hΛ f) ⊥ (lambdaObservationTimes J)
    rw [restrictAlong_bot (Fin.castLE_injective hN)] at h
    exact h
  have h := congrArg (fun μ => μ.map (lambdaObservationMap J)) hs
  rw [← ht, Measure.map_map (Measurable.of_discrete (f := spaceMap))
    (Measurable.of_discrete (f := timeMap)),
    Measure.map_map (Measurable.of_discrete (f := lambdaObservationMap J))
      (Measurable.of_discrete (f := spaceMap ∘ timeMap))] at h
  rw [lambdaObservationFamily, ← h, lambdaObservationFamily,
    Measure.map_map (Finset.measurable_restrict₂ hJI)
      (Measurable.of_discrete (f := lambdaObservationMap I))]
  congr 1
  funext y i
  change restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) i.property))
      (restrictAlong f (y _)) =
    restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.snd) (hJI i.property))) (y _)
  rw [← restrictAlong_comp]
  rfl

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
theorem lambdaObservationLaw_existsUnique {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    ∃! μ : Measure (∀ i, LambdaObservationState i),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (lambdaObservationFamily Λ) := by
  let : ∀ I, IsProbabilityMeasure (lambdaObservationFamily Λ I) :=
    lambdaObservationFamily_probability Λ
  exact finite_projectiveLimit_existsUnique (X := LambdaObservationState)
    (lambdaObservationFamily Λ) (lambdaObservationFamily_projective hΛ)

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
noncomputable def lambdaObservationLaw {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    Measure (∀ i, LambdaObservationState i) :=
  Classical.choose (lambdaObservationLaw_existsUnique hΛ).exists

theorem lambdaObservationLaw_probability {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    IsProbabilityMeasure (lambdaObservationLaw hΛ) :=
  (Classical.choose_spec (lambdaObservationLaw_existsUnique hΛ).exists).1

theorem lambdaObservationLaw_projective {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    IsProjectiveLimit (lambdaObservationLaw hΛ) (lambdaObservationFamily Λ) :=
  (Classical.choose_spec (lambdaObservationLaw_existsUnique hΛ).exists).2

theorem lambdaObservationFamily_sample {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (I : Finset LambdaObservationIndex) (T : Finset ℝ≥0) (n : ℕ)
    (hn : n ≤ lambdaObservationSize I) (hI : ∀ t : T, (t.val, n) ∈ I) :
    (lambdaObservationFamily Λ I).map (fun y t => y ⟨(t.val, n), hI t⟩) =
      (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T := by
  have hT : T ⊆ lambdaObservationTimes I := by
    intro t ht
    exact Finset.mem_image.mpr ⟨(t, n), hI ⟨t, ht⟩, rfl⟩
  let C := lambdaPartitionChain (Fin (lambdaObservationSize I)) Λ
  let f : Fin n → Fin (lambdaObservationSize I) := Fin.castLE hn
  let timeMap := Finset.restrict₂ (π := fun _ : ℝ≥0 =>
    Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) hT
  let spaceMap : (T → Finpartition (univ : Finset (Fin (lambdaObservationSize I)))) →
      (T → Finpartition (univ : Finset (Fin n))) := fun y t => restrictAlong f (y t)
  have ht : (C.fddFinset ⊥ (lambdaObservationTimes I)).map timeMap = C.fddFinset ⊥ T :=
    (finiteChain_fddFinset_projective C ⊥ _ _ hT).symm
  have hs : (C.fddFinset ⊥ T).map spaceMap =
      (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T := by
    have h := finiteChain_fddFinset_map_lumps
      (lambdaPartitionChain_lumps_restrictAlong hΛ f) ⊥ T
    rw [restrictAlong_bot (Fin.castLE_injective hn)] at h
    exact h
  rw [← ht, Measure.map_map (Measurable.of_discrete (f := spaceMap))
    (Measurable.of_discrete (f := timeMap))] at hs
  rw [lambdaObservationFamily, Measure.map_map (Measurable.of_discrete
    (f := fun (y : ∀ i : I, LambdaObservationState i.val) (t : T) => y ⟨(t.val, n), hI t⟩))
    (Measurable.of_discrete (f := lambdaObservationMap I))]
  exact hs

theorem lambdaObservationLaw_sample {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (T : Finset ℝ≥0) (n : ℕ) :
    (lambdaObservationLaw hΛ).map
      (fun (y : ∀ i, LambdaObservationState i) (t : T) => y (t.val, n)) =
      (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T := by
  classical
  let I : Finset LambdaObservationIndex := (insert 0 T).product {n}
  have hI (t : T) : (t.val, n) ∈ I := by simp [I, t.property]
  have hn : n ≤ lambdaObservationSize I :=
    Finset.le_sup (f := Prod.snd) (show (0, n) ∈ I by simp [I])
  have h := congrArg (fun μ : Measure (∀ i : I, LambdaObservationState i.val) =>
    μ.map (fun y t => y ⟨(t.val, n), hI t⟩)) (lambdaObservationLaw_projective hΛ I)
  rw [Measure.map_map (Measurable.of_discrete (f := fun
    (y : ∀ i : I, LambdaObservationState i.val) (t : T) => y ⟨(t.val, n), hI t⟩))
    (Finset.measurable_restrict I)] at h
  exact h.trans (lambdaObservationFamily_sample hΛ I T n hn hI)

theorem lambdaObservationLaw_step {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (t : ℝ≥0) (n : ℕ) :
    ∀ᵐ y ∂lambdaObservationLaw hΛ, restrictLast (y (t, n + 1)) = y (t, n) := by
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
  have hfamily : ∀ᵐ z ∂lambdaObservationFamily Λ I, z ∈ S := by
    unfold lambdaObservationFamily
    apply (ae_map_iff (Measurable.of_discrete (f := lambdaObservationMap I)).aemeasurable hS).mpr
    exact Filter.Eventually.of_forall hobs
  rw [← lambdaObservationLaw_projective hΛ I] at hfamily
  have h := (ae_map_iff (Finset.measurable_restrict I).aemeasurable hS).mp hfamily
  exact h

theorem lambdaObservationLaw_compatible {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (t : ℝ≥0) :
    ∀ᵐ y ∂lambdaObservationLaw hΛ, CompatiblePartitionObservations (fun n => y (t, n)) := by
  simpa only [CompatiblePartitionObservations] using
    (ae_all_iff.mpr (fun n => lambdaObservationLaw_step hΛ t n))

@[instance_reducible]
noncomputable def infiniteLambdaProcess (t : ℝ≥0)
    (y : ∀ i, LambdaObservationState i) : EInf :=
  infinitePartitionOfObservations (fun n => y (t, n))

theorem measurable_infiniteLambdaProcess (t : ℝ≥0) : Measurable (infiniteLambdaProcess t) :=
  measurable_infinitePartitionOfObservations.comp
    (measurable_pi_iff.2 fun n => measurable_pi_apply (t, n))

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
noncomputable def infiniteLambdaProcessLaw {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    Measure (ℝ≥0 → EInf) :=
  (lambdaObservationLaw hΛ).map (fun y t => infiniteLambdaProcess t y)

theorem infiniteLambdaProcessLaw_probability {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    IsProbabilityMeasure (infiniteLambdaProcessLaw hΛ) := by
  let : IsProbabilityMeasure (lambdaObservationLaw hΛ) := lambdaObservationLaw_probability hΛ
  refine ⟨?_⟩
  rw [infiniteLambdaProcessLaw, Measure.map_apply
    (measurable_pi_iff.2 measurable_infiniteLambdaProcess) MeasurableSet.univ]
  simp

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
theorem infiniteLambdaProcessLaw_finiteTimeSample {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (T : Finset ℝ≥0) (n : ℕ) :
    (infiniteLambdaProcessLaw hΛ).map
      (fun (p : ℝ≥0 → EInf) (t : T) =>
        finitePartitionOfSetoid (restrictInf n (p t.val))) =
      (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T := by
  have hm : Measurable (fun (p : ℝ≥0 → EInf) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (p t.val))) :=
    measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply t.val))
  rw [infiniteLambdaProcessLaw, Measure.map_map hm
    (measurable_pi_iff.2 measurable_infiniteLambdaProcess)]
  have hae : (fun (y : ∀ i, LambdaObservationState i) (t : T) =>
      finitePartitionOfSetoid (restrictInf n (infiniteLambdaProcess t.val y))) =ᵐ[
        lambdaObservationLaw hΛ]
      (fun (y : ∀ i, LambdaObservationState i) (t : T) => y (t.val, n)) := by
    have h : ∀ᵐ y ∂lambdaObservationLaw hΛ,
        ∀ t : T, CompatiblePartitionObservations (fun n => y (t.val, n)) :=
      ae_all_iff.mpr fun t => lambdaObservationLaw_compatible hΛ t.val
    filter_upwards [h] with y hy
    funext t
    rw [infiniteLambdaProcess, infinitePartitionOfObservations_restrict _ (hy t),
      finitePartitionOfSetoid_finpartitionSetoid]
  change (lambdaObservationLaw hΛ).map (fun (y : ∀ i, LambdaObservationState i) (t : T) =>
    finitePartitionOfSetoid (restrictInf n (infiniteLambdaProcess t.val y))) = _
  rw [Measure.map_congr hae]
  exact lambdaObservationLaw_sample hΛ T n

theorem finitePartitionOfSetoid_restrictAlong {n N : ℕ} (e : Fin n ↪ Fin N)
    (ξ : Setoid (Fin N)) :
    restrictAlong e (finitePartitionOfSetoid ξ) =
      finitePartitionOfSetoid (Setoid.comap e ξ) := by
  have h := congrArg finitePartitionOfSetoid
    (finpartitionSetoid_restrictAlong e (finitePartitionOfSetoid ξ))
  simpa only [finitePartitionOfSetoid_finpartitionSetoid,
    finpartitionSetoid_finitePartitionOfSetoid] using h

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
theorem infiniteLambdaProcessLaw_finiteSampling {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (T : Finset ℝ≥0) {n : ℕ} (e : Fin n ↪ ℕ) :
    (infiniteLambdaProcessLaw hΛ).map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (Setoid.comap e (p t.val))) =
      (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T := by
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
  rw [hfun, ← Measure.map_map hm1 hm0, infiniteLambdaProcessLaw_finiteTimeSample hΛ T N]
  have h := finiteChain_fddFinset_map_lumps
    (lambdaPartitionChain_lumps_restrictAlong hΛ f) ⊥ T
  rw [restrictAlong_bot f.injective] at h
  exact h

theorem infinitePartitionOfObservations_finitePrefixes (R : EInf) :
    infinitePartitionOfObservations
      (fun n => finitePartitionOfSetoid (restrictInf n R)) = R := by
  have hc : CompatiblePartitionObservations
      (fun n => finitePartitionOfSetoid (restrictInf n R)) := by
    intro n
    rw [restrictLast_eq_restrictAlong]
    exact finitePartitionOfSetoid_restrictAlong Fin.castSuccEmb (restrictInf (n + 1) R)
  apply eq_ofCompatible
  intro n
  rw [infinitePartitionOfObservations_restrict _ hc,
    finpartitionSetoid_finitePartitionOfSetoid]

noncomputable def lambdaProcessObservation (p : ℝ≥0 → EInf) (i : LambdaObservationIndex) :
    LambdaObservationState i := finitePartitionOfSetoid (restrictInf i.2 (p i.1))

theorem measurable_lambdaProcessObservation : Measurable lambdaProcessObservation :=
  measurable_pi_iff.2 fun i => (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
    ((measurable_restrictInf i.2).comp (measurable_pi_apply i.1))

theorem infiniteLambdaProcess_observe (p : ℝ≥0 → EInf) :
    (fun t => infiniteLambdaProcess t (lambdaProcessObservation p)) = p := by
  funext t
  exact infinitePartitionOfObservations_finitePrefixes (p t)

/-- Source: pitman1999, Thm 6; berestycki2009, sec. 3.1, Definition 3.1. -/
theorem infiniteLambdaProcessLaw_unique {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (μ : Measure (ℝ≥0 → EInf))
    (hμ : ∀ (T : Finset ℝ≥0) (n : ℕ), μ.map
      (fun (p : ℝ≥0 → EInf) (t : T) => finitePartitionOfSetoid (restrictInf n (p t.val))) =
        (lambdaPartitionChain (Fin n) Λ).fddFinset ⊥ T) :
    μ = infiniteLambdaProcessLaw hΛ := by
  have hjoint : IsProjectiveLimit (μ.map lambdaProcessObservation)
      (lambdaObservationFamily Λ) := by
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
  let : ∀ I, IsProbabilityMeasure (lambdaObservationFamily Λ I) :=
    lambdaObservationFamily_probability Λ
  have hobs : μ.map lambdaProcessObservation = lambdaObservationLaw hΛ :=
    hjoint.unique (lambdaObservationLaw_projective hΛ)
  have h := congrArg (fun ν => ν.map (fun y t => infiniteLambdaProcess t y)) hobs
  rw [Measure.map_map (measurable_pi_iff.2 measurable_infiniteLambdaProcess)
    measurable_lambdaProcessObservation] at h
  have he : (fun y t => infiniteLambdaProcess t y) ∘ lambdaProcessObservation = id :=
    funext infiniteLambdaProcess_observe
  rw [he, Measure.map_id] at h
  exact h

end Rhone.Coalescent
