/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamily
public import Mathlib.Probability.Kernel.Composition.Comp

/-! # Transition measures from arbitrary initial infinite partitions -/

@[expose] public section

namespace Rhone.Coalescent.PartitionRateFamily

open MeasureTheory ProbabilityTheory Finset ExchangeablePartition
open scoped NNReal ENNReal
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

noncomputable def transitionPrefix (n : ℕ) (R : EInf) : Finpartition (univ : Finset (Fin n)) :=
  finitePartitionOfSetoid (restrictInf n R)

theorem measurable_transitionPrefix (n : ℕ) : Measurable (transitionPrefix n) :=
  (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp (measurable_restrictInf n)

theorem restrictAlong_transitionPrefix {m n : ℕ} (h : m ≤ n) (R : EInf) :
    restrictAlong (Fin.castLEEmb h) (transitionPrefix n R) = transitionPrefix m R := by
  rw [transitionPrefix, finitePartitionOfSetoid_restrictAlong]
  rfl

noncomputable def transitionObservation (I : Finset ℕ)
    (π : Finpartition (univ : Finset (Fin (I.sup id)))) :
    ∀ i : I, Finpartition (univ : Finset (Fin i.val)) :=
  fun i => restrictAlong (Fin.castLEEmb (Finset.le_sup (f := id) i.property)) π

noncomputable def transitionFamily (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf)
    (I : Finset ℕ) : Measure (∀ i : I, Finpartition (univ : Finset (Fin i.val))) :=
  (((F.chains (I.sup id)).semigroupChain t t.coe_nonneg).kernel
    (transitionPrefix (I.sup id) R)).map (transitionObservation I)

instance transitionFamily_probability (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf)
    (I : Finset ℕ) : IsProbabilityMeasure (transitionFamily F t R I) := by
  unfold transitionFamily
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete).aemeasurable).mpr inferInstance

theorem transitionFamily_projective (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) :
    IsProjectiveMeasureFamily (α := fun n => Finpartition (univ : Finset (Fin n)))
      (transitionFamily F t R) := by
  intro I J hJI
  have hbound : J.sup id ≤ I.sup id := Finset.sup_mono hJI
  let f := Fin.castLEEmb hbound
  have hmap := (F.sampling f).map_semigroupChain_kernel (t : ℝ) t.coe_nonneg
    (transitionPrefix (I.sup id) R)
  rw [restrictAlong_transitionPrefix] at hmap
  have he : Finset.restrict₂ (π := fun n => Finpartition (univ : Finset (Fin n))) hJI ∘
      transitionObservation I = transitionObservation J ∘ restrictAlong f := by
    funext π i
    change restrictAlong (Fin.castLEEmb _) π =
      restrictAlong (Fin.castLEEmb _) (restrictAlong f π)
    rw [← restrictAlong_comp]
    rfl
  symm
  simp only [transitionFamily]
  rw [Measure.map_map (Finset.measurable_restrict₂ hJI)
    (Measurable.of_discrete), he, ← Measure.map_map (Measurable.of_discrete)
      (Measurable.of_discrete), hmap]

noncomputable def transitionObservationLaw (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) :
    Measure (∀ n : ℕ, Finpartition (univ : Finset (Fin n))) :=
  Classical.choose (finite_projectiveLimit_existsUnique
    (X := fun n : ℕ => Finpartition (univ : Finset (Fin n))) (transitionFamily F t R)
    (transitionFamily_projective F t R)).exists

instance transitionObservationLaw_probability (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) :
    IsProbabilityMeasure (transitionObservationLaw F t R) :=
  (Classical.choose_spec (finite_projectiveLimit_existsUnique
    (X := fun n : ℕ => Finpartition (univ : Finset (Fin n))) (transitionFamily F t R)
    (transitionFamily_projective F t R)).exists).1

theorem transitionObservationLaw_projective (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) :
    IsProjectiveLimit (transitionObservationLaw F t R) (transitionFamily F t R) :=
  (Classical.choose_spec (finite_projectiveLimit_existsUnique
    (X := fun n : ℕ => Finpartition (univ : Finset (Fin n))) (transitionFamily F t R)
    (transitionFamily_projective F t R)).exists).2

theorem transitionFamily_eval (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf)
    (I : Finset ℕ) (i : I) :
    (transitionFamily F t R I).map (fun y => y i) =
      ((F.chains i.val).semigroupChain t t.coe_nonneg).kernel (transitionPrefix i.val R) := by
  rw [transitionFamily, Measure.map_map (measurable_pi_apply i) (Measurable.of_discrete)]
  change Measure.map (restrictAlong (Fin.castLEEmb (Finset.le_sup (f := id) i.property))) _ = _
  rw [(F.sampling _).map_semigroupChain_kernel, restrictAlong_transitionPrefix]
  rfl

theorem transitionObservationLaw_eval (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf)
    (n : ℕ) :
    (transitionObservationLaw F t R).map (fun y => y n) =
      ((F.chains n).semigroupChain t t.coe_nonneg).kernel (transitionPrefix n R) := by
  let I : Finset ℕ := {n}
  let i : I := ⟨n, by simp [I]⟩
  have h := congrArg (fun μ => μ.map (fun y => y i))
    (transitionObservationLaw_projective F t R I)
  have hi : Measurable
      (fun y : (∀ k : I, Finpartition (univ : Finset (Fin k.val))) => y i) :=
    measurable_pi_apply i
  have hr : Measurable
      (I.restrict : (∀ n : ℕ, Finpartition (univ : Finset (Fin n))) →
        (∀ k : I, Finpartition (univ : Finset (Fin k.val)))) := Finset.measurable_restrict I
  rw [Measure.map_map hi hr] at h
  exact h.trans (transitionFamily_eval F t R I i)

theorem transitionObservationLaw_compatible (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) :
    ∀ᵐ y ∂transitionObservationLaw F t R, CompatiblePartitionObservations y := by
  apply ae_all_iff.mpr
  intro n
  let I : Finset ℕ := {n, n + 1}
  let i : I := ⟨n, by simp [I]⟩
  let j : I := ⟨n + 1, by simp [I]⟩
  let S : Set (∀ a : I, Finpartition (univ : Finset (Fin a.val))) :=
    {y | restrictLast (y j) = y i}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((Measurable.of_discrete (f := restrictLast)).comp (measurable_pi_apply j))
    (measurable_pi_apply i)
  have hobs (π) : transitionObservation I π ∈ S := by
    change restrictLast (restrictAlong (Fin.castLEEmb _) π) =
      restrictAlong (Fin.castLEEmb _) π
    rw [restrictLast_eq_restrictAlong, ← restrictAlong_comp]
    rfl
  have hfull : ∀ᵐ y ∂transitionFamily F t R I, y ∈ S := by
    unfold transitionFamily
    exact (ae_map_iff (Measurable.of_discrete).aemeasurable hS).mpr
      (Filter.Eventually.of_forall hobs)
  rw [← transitionObservationLaw_projective F t R I] at hfull
  exact (ae_map_iff (Finset.measurable_restrict I).aemeasurable hS).mp hfull

theorem measurable_finiteTransition (F : PartitionRateFamily) (n : ℕ) :
    Measurable (fun z : ℝ≥0 × Finpartition (univ : Finset (Fin n)) =>
      ((F.chains n).semigroupChain z.1 z.1.coe_nonneg).kernel z.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro π
  apply Measure.measurable_measure.mpr
  intro S hS
  have he (t : ℝ≥0) : ((F.chains n).semigroupChain t t.coe_nonneg).kernel π S =
      ∑' σ, S.indicator (fun σ => ENNReal.ofReal ((F.chains n).semigroup t π σ)) σ := by
    rw [← Measure.tsum_indicator_apply_singleton _ S hS]
    congr 1
    funext σ
    simp only [Rhone.MarkovChain.FinChain.kernel_apply_singleton]
    rfl
  simp_rw [he]
  apply Measurable.tsum
  intro σ
  by_cases hσ : σ ∈ S
  · simp only [Set.indicator_of_mem hσ]
    have hc : Continuous (fun t : ℝ => (F.chains n).semigroup t π σ) :=
      continuous_iff_continuousAt.mpr fun t =>
        ((F.chains n).hasDerivAt_semigroup t π σ).continuousAt
    exact ENNReal.measurable_ofReal.comp (hc.measurable.comp measurable_subtype_coe)
  · simp only [Set.indicator_of_notMem hσ]
    exact measurable_const

theorem measurable_transitionFamily (F : PartitionRateFamily) (I : Finset ℕ) :
    Measurable (fun z : ℝ≥0 × EInf => transitionFamily F z.1 z.2 I) := by
  have hp : Measurable (fun z : ℝ≥0 × EInf =>
      (z.1, transitionPrefix (I.sup id) z.2)) :=
    measurable_fst.prodMk ((measurable_transitionPrefix _).comp measurable_snd)
  have hk := (measurable_finiteTransition F (I.sup id)).comp hp
  exact (Measure.measurable_map (transitionObservation I) (Measurable.of_discrete)).comp hk

theorem measurable_transitionObservationLaw (F : PartitionRateFamily) :
    Measurable (fun z : ℝ≥0 × EInf => transitionObservationLaw F z.1 z.2) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro S hS
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders S).mp hS
  have he (z : ℝ≥0 × EInf) : transitionObservationLaw F z.1 z.2 (cylinder I A) =
      transitionFamily F z.1 z.2 I A := by
    change transitionObservationLaw F z.1 z.2 (I.restrict ⁻¹' A) = _
    rw [← Measure.map_apply (Finset.measurable_restrict I) hA,
      transitionObservationLaw_projective]
  simp_rw [he]
  exact (Measure.measurable_coe hA).comp (measurable_transitionFamily F I)

@[irreducible]
noncomputable def transitionLaw (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) : Measure EInf :=
  (transitionObservationLaw F t R).map infinitePartitionOfObservations

instance transitionLaw_probability (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) :
    IsProbabilityMeasure (transitionLaw F t R) := by
  unfold transitionLaw
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_infinitePartitionOfObservations.aemeasurable).mpr inferInstance

theorem transitionLaw_prefix (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf) (n : ℕ) :
    (transitionLaw F t R).map (transitionPrefix n) =
      ((F.chains n).semigroupChain t t.coe_nonneg).kernel (transitionPrefix n R) := by
  rw [transitionLaw, Measure.map_map (measurable_transitionPrefix n)
    measurable_infinitePartitionOfObservations]
  have he : transitionPrefix n ∘ infinitePartitionOfObservations =ᵐ[
      transitionObservationLaw F t R] fun y => y n := by
    filter_upwards [transitionObservationLaw_compatible F t R] with y hy
    rw [Function.comp_apply, transitionPrefix, infinitePartitionOfObservations_restrict y hy,
      finitePartitionOfSetoid_finpartitionSetoid]
  rw [Measure.map_congr he, transitionObservationLaw_eval]

theorem transitionLaw_unique (F : PartitionRateFamily) (t : ℝ≥0) (R : EInf)
    (μ : Measure EInf)
    (hμ : ∀ n : ℕ, μ.map (transitionPrefix n) =
      ((F.chains n).semigroupChain t t.coe_nonneg).kernel (transitionPrefix n R)) :
    μ = transitionLaw F t R := by
  let obs : EInf → ∀ n : ℕ, Finpartition (univ : Finset (Fin n)) :=
    fun S n => transitionPrefix n S
  have hm : Measurable obs := measurable_pi_iff.mpr measurable_transitionPrefix
  have hj : IsProjectiveLimit (μ.map obs) (transitionFamily F t R) := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hm]
    have he : I.restrict ∘ obs = transitionObservation I ∘ transitionPrefix (I.sup id) := by
      funext S i
      exact (restrictAlong_transitionPrefix (Finset.le_sup (f := id) i.property) S).symm
    rw [he, ← Measure.map_map (Measurable.of_discrete) (measurable_transitionPrefix _), hμ]
    rfl
  have heq := hj.unique (transitionObservationLaw_projective F t R)
  have h := congrArg (fun ν => ν.map infinitePartitionOfObservations) heq
  rw [Measure.map_map measurable_infinitePartitionOfObservations hm] at h
  have hid : infinitePartitionOfObservations ∘ obs = id := by
    funext S
    exact infinitePartitionOfObservations_finitePrefixes S
  rw [hid, Measure.map_id] at h
  simpa only [transitionLaw] using h

theorem measurable_transitionLaw (F : PartitionRateFamily) :
    Measurable (fun z : ℝ≥0 × EInf => transitionLaw F z.1 z.2) := by
  unfold transitionLaw
  exact (Measure.measurable_map infinitePartitionOfObservations
    measurable_infinitePartitionOfObservations).comp (measurable_transitionObservationLaw F)

noncomputable def transitionKernel (F : PartitionRateFamily) (t : ℝ≥0) : Kernel EInf EInf where
  toFun R := transitionLaw F t R
  measurable' := by
    have h : Measurable (fun R : EInf => (t, R)) :=
      measurable_const.prodMk measurable_id
    exact (measurable_transitionLaw F).comp h

instance transitionKernel_markov (F : PartitionRateFamily) (t : ℝ≥0) :
    IsMarkovKernel (transitionKernel F t) := ⟨fun R => transitionLaw_probability F t R⟩

theorem transitionLaw_zero (F : PartitionRateFamily) (R : EInf) :
    transitionLaw F 0 R = Measure.dirac R := by
  symm
  apply transitionLaw_unique
  intro n
  rw [Measure.map_dirac' (measurable_transitionPrefix n) R]
  apply Measure.ext_of_singleton
  intro σ
  rw [Measure.dirac_apply' _ (measurableSet_singleton σ),
    Rhone.MarkovChain.FinChain.kernel_apply_singleton]
  change _ = ENNReal.ofReal ((F.chains n).semigroup 0 (transitionPrefix n R) σ)
  rw [Rhone.MarkovChain.RateChain.semigroup_zero]
  by_cases h : transitionPrefix n R = σ <;> simp [Matrix.one_apply, h]

theorem transitionKernel_zero (F : PartitionRateFamily) : transitionKernel F 0 = Kernel.id := by
  apply Kernel.ext
  intro R
  change transitionLaw F 0 R = Measure.dirac R
  exact transitionLaw_zero F R

theorem transitionKernel_add (F : PartitionRateFamily) (s t : ℝ≥0) :
    transitionKernel F (s + t) = transitionKernel F t ∘ₖ transitionKernel F s := by
  have hmeasure (R : EInf) :
      (transitionKernel F t ∘ₖ transitionKernel F s) R = transitionLaw F (s + t) R := by
    apply transitionLaw_unique
    intro n
    apply Measure.ext_of_singleton
    intro σ
    rw [Measure.map_apply (measurable_transitionPrefix n) (measurableSet_singleton σ),
      Kernel.comp_apply' _ _ _ ((measurable_transitionPrefix n) (measurableSet_singleton σ))]
    have he (S : EInf) : transitionKernel F t S ((transitionPrefix n) ⁻¹' {σ}) =
        ((F.chains n).semigroupChain t t.coe_nonneg).kernel (transitionPrefix n S) {σ} := by
      have h := congrArg (fun μ => μ {σ}) (transitionLaw_prefix F t S n)
      rw [Measure.map_apply (measurable_transitionPrefix n) (measurableSet_singleton σ)] at h
      exact h
    simp_rw [he]
    have hlin := lintegral_map
      (show Measurable (fun π : Finpartition (univ : Finset (Fin n)) =>
        ((F.chains n).semigroupChain t t.coe_nonneg).kernel π {σ}) from
          Measurable.of_discrete) (measurable_transitionPrefix n)
          (μ := (transitionKernel F s) R)
    rw [← hlin]
    change (∫⁻ π, ((F.chains n).semigroupChain t t.coe_nonneg).kernel π {σ}
      ∂(transitionLaw F s R).map (transitionPrefix n)) = _
    rw [transitionLaw_prefix, lintegral_fintype]
    simp only [Rhone.MarkovChain.FinChain.kernel_apply_singleton]
    change (∑ π, ENNReal.ofReal ((F.chains n).semigroup t π σ) *
      ENNReal.ofReal ((F.chains n).semigroup s (transitionPrefix n R) π)) =
        ENNReal.ofReal ((F.chains n).semigroup (s + t) (transitionPrefix n R) σ)
    rw [Rhone.MarkovChain.RateChain.semigroup_add, Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg
        ((F.chains n).semigroup_nonneg s.coe_nonneg _ _)
        ((F.chains n).semigroup_nonneg t.coe_nonneg _ _))]
    apply Finset.sum_congr rfl
    intro π _
    rw [ENNReal.ofReal_mul ((F.chains n).semigroup_nonneg s.coe_nonneg _ _), mul_comm]
  apply Kernel.ext
  intro R
  exact (hmeasure R).symm

end Rhone.Coalescent.PartitionRateFamily
