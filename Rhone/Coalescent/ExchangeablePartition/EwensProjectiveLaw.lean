/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensSamplingConsistency
public import Rhone.Coalescent.ExchangeablePartition.FiniteProjectiveFamily

/-! # A projective probability law for finite Ewens observations -/

@[expose] public section

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance ewensFiniteStateMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) := ⊤

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance ewensFiniteStateDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def ewensObservationFamily (I : Finset ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin (I.sup id)))) :
    ∀ i : I, Finpartition (Finset.univ : Finset (Fin i.val)) :=
  fun i => pullbackPartition (Fin.castLEEmb (Finset.le_sup (f := id) i.property)) P

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def ewensJointPMF {θ : ℝ} (hθ : 0 < θ) (I : Finset ℕ) :
    PMF (∀ i : I, Finpartition (Finset.univ : Finset (Fin i.val))) :=
  (crpPartition hθ (I.sup id)).map (ewensObservationFamily I)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem ewensJointPMF_restrict {θ : ℝ} (hθ : 0 < θ) (I J : Finset ℕ) (hJI : J ⊆ I) :
    (ewensJointPMF hθ I).map
      (Finset.restrict₂ (π := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n))) hJI) =
      ewensJointPMF hθ J := by
  have hbound : J.sup id ≤ I.sup id := Finset.sup_mono hJI
  have hf :
      Finset.restrict₂ (π := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n))) hJI ∘
        ewensObservationFamily I =
      ewensObservationFamily J ∘ pullbackPartition (Fin.castLEEmb hbound) := by
    funext P i
    change pullbackPartition (Fin.castLEEmb (Finset.le_sup (f := id) (hJI i.property))) P =
      pullbackPartition (Fin.castLEEmb (Finset.le_sup (f := id) i.property))
        (pullbackPartition (Fin.castLEEmb hbound) P)
    rw [pullbackPartition_comp]
    rfl
  unfold ewensJointPMF
  rw [PMF.map_comp, hf, ← PMF.map_comp, crpPartition_pullback_castLE]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def ewensFiniteFamily {θ : ℝ} (hθ : 0 < θ) (I : Finset ℕ) :
    Measure (∀ i : I, Finpartition (Finset.univ : Finset (Fin i.val))) :=
  (ewensJointPMF hθ I).toMeasure

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem ewensFiniteFamily_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) (I : Finset ℕ) :
    IsProbabilityMeasure (ewensFiniteFamily hθ I) := by
  unfold ewensFiniteFamily
  infer_instance

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem ewensFiniteFamily_projective {θ : ℝ} (hθ : 0 < θ) :
    IsProjectiveMeasureFamily
      (α := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n)))
      (ewensFiniteFamily hθ) := by
  intro I J hJI
  unfold ewensFiniteFamily
  rw [PMF.toMeasure_map _ _ (Finset.measurable_restrict₂ hJI),
    ewensJointPMF_restrict]

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem ewensObservationLaw_existsUnique {θ : ℝ} (hθ : 0 < θ) :
    ∃! μ : Measure (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))),
      IsProbabilityMeasure μ ∧
        IsProjectiveLimit (α := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n)))
          μ (ewensFiniteFamily hθ) := by
  let : ∀ I, IsProbabilityMeasure (ewensFiniteFamily hθ I) :=
    ewensFiniteFamily_isProbabilityMeasure hθ
  exact finite_projectiveLimit_existsUnique
    (X := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n)))
    (ewensFiniteFamily hθ)
    (ewensFiniteFamily_projective hθ)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem ewensFiniteFamily_eval {θ : ℝ} (hθ : 0 < θ) (I : Finset ℕ) (i : I) :
    (ewensFiniteFamily hθ I).map (fun p => p i) = (crpPartition hθ i.val).toMeasure := by
  unfold ewensFiniteFamily ewensJointPMF
  rw [PMF.toMeasure_map _ _ (measurable_pi_apply i), PMF.map_comp]
  change ((crpPartition hθ (I.sup id)).map
    (pullbackPartition (Fin.castLEEmb (Finset.le_sup (f := id) i.property)))).toMeasure = _
  rw [crpPartition_pullback_castLE]
  rfl

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
noncomputable def ewensObservationLaw {θ : ℝ} (hθ : 0 < θ) :
    Measure (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) :=
  Classical.choose (ewensObservationLaw_existsUnique hθ).exists

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem ewensObservationLaw_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (ewensObservationLaw hθ) :=
  (Classical.choose_spec (ewensObservationLaw_existsUnique hθ).exists).1

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem ewensObservationLaw_projective {θ : ℝ} (hθ : 0 < θ) :
    IsProjectiveLimit (α := fun n : ℕ => Finpartition (Finset.univ : Finset (Fin n)))
      (ewensObservationLaw hθ) (ewensFiniteFamily hθ) :=
  (Classical.choose_spec (ewensObservationLaw_existsUnique hθ).exists).2

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Thm 1.6, pp. 17–19. -/
theorem ewensObservationLaw_marginal {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (ewensObservationLaw hθ).map (fun p => p n) = (crpPartition hθ n).toMeasure := by
  let I : Finset ℕ := {n}
  let i : I := ⟨n, by simp [I]⟩
  have h := congrArg
    (fun ν : Measure (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val))) =>
      ν.map (fun p => p i)) (ewensObservationLaw_projective hθ I)
  have hr : Measurable
      (I.restrict : (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) →
        (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val)))) :=
    Finset.measurable_restrict I
  have he : Measurable
      (fun p : (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val))) => p i) :=
    measurable_pi_apply i
  rw [Measure.map_map (μ := ewensObservationLaw hθ) he hr] at h
  exact h.trans (ewensFiniteFamily_eval hθ I i)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem ewensObservationFamily_step (I : Finset ℕ) (n : ℕ) (hn : n ∈ I) (hs : n + 1 ∈ I)
    (P : Finpartition (Finset.univ : Finset (Fin (I.sup id)))) :
    restrictLast (ewensObservationFamily I P ⟨n + 1, hs⟩) =
      ewensObservationFamily I P ⟨n, hn⟩ := by
  change restrictLast
    (pullbackPartition (Fin.castLEEmb (Finset.le_sup (f := id) hs)) P) = _
  rw [← pullbackPartition_castSucc, pullbackPartition_comp]
  rfl

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem ewensObservationLaw_step {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∀ᵐ p ∂ewensObservationLaw hθ, restrictLast (p (n + 1)) = p n := by
  classical
  let : IsProbabilityMeasure (ewensObservationLaw hθ) :=
    ewensObservationLaw_isProbabilityMeasure hθ
  let I : Finset ℕ := {n, n + 1}
  let i : I := ⟨n, by simp [I]⟩
  let j : I := ⟨n + 1, by simp [I]⟩
  let S : Set (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val))) :=
    {p | restrictLast (p j) = p i}
  have hstep : Measurable
      (restrictLast : Finpartition (Finset.univ : Finset (Fin (n + 1))) →
        Finpartition (Finset.univ : Finset (Fin n))) := Measurable.of_discrete
  have hi : Measurable
      (fun p : (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val))) => p i) :=
    measurable_pi_apply i
  have hj : Measurable
      (fun p : (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val))) => p j) :=
    measurable_pi_apply j
  have hS : MeasurableSet S := measurableSet_eq_fun (hstep.comp hj) hi
  have hr : Measurable
      (I.restrict : (∀ n : ℕ, Finpartition (Finset.univ : Finset (Fin n))) →
        (∀ k : I, Finpartition (Finset.univ : Finset (Fin k.val)))) :=
    Finset.measurable_restrict I
  have ho : Measurable (ewensObservationFamily I) := Measurable.of_discrete
  have hpre : ewensObservationFamily I ⁻¹' S = Set.univ := by
    ext P
    exact iff_true_intro (ewensObservationFamily_step I n i.property j.property P)
  have hfull : ewensObservationLaw hθ (I.restrict ⁻¹' S) = 1 := by
    rw [← Measure.map_apply hr hS,
      ewensObservationLaw_projective hθ I]
    unfold ewensFiniteFamily ewensJointPMF
    rw [← PMF.toMeasure_map (ewensObservationFamily I) _ ho,
      Measure.map_apply ho hS, hpre, measure_univ]
  exact (mem_ae_iff_prob_eq_one (hS.preimage hr)).mpr hfull

/-- Source: berestycki2009, “sec. 1.3.1, eq. (8), p. 17”. -/
theorem ewensObservationLaw_compatible {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ p ∂ewensObservationLaw hθ, ∀ n, restrictLast (p (n + 1)) = p n := by
  exact ae_all_iff.mpr (ewensObservationLaw_step hθ)

end Rhone.Coalescent
