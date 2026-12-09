/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.FiniteProjectiveFamily
public import Rhone.Coalescent.Xi.InfinitePath

/-! # Projective laws of discrete generation paths across finite samples -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory Rhone.MarkovChain
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
abbrev DiscreteSamplePathSpace := ∀ i : ℕ × ℕ, XiPrefixState i.1

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
def discreteSampleBound (I : Finset (ℕ × ℕ)) : ℕ := I.sup Prod.fst

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
def discreteSampleObservation (I : Finset (ℕ × ℕ)) {n : ℕ} (hn : discreteSampleBound I ≤ n)
    (w : ℕ → XiPrefixState n) (i : I) : XiPrefixState i.1.1 :=
  restrictAlong (Fin.castLE ((Finset.le_sup (f := Prod.fst) i.2).trans hn)) (w i.1.2)

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem measurable_discreteSampleObservation (I : Finset (ℕ × ℕ)) {n : ℕ}
    (hn : discreteSampleBound I ≤ n) : Measurable (discreteSampleObservation I hn) :=
  Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := restrictAlong (Fin.castLE
      ((Finset.le_sup (f := Prod.fst) i.2).trans hn)))).comp (measurable_pi_apply i.1.2)

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem discreteSampleObservation_comp_prefix (I : Finset (ℕ × ℕ)) {m n : ℕ}
    (hm : discreteSampleBound I ≤ m) (hn : m ≤ n) :
    discreteSampleObservation I hm ∘ (fun (w : ℕ → XiPrefixState n) t =>
      restrictAlong (Fin.castLE hn) (w t)) = discreteSampleObservation I (hm.trans hn) := by
  funext w i
  unfold discreteSampleObservation
  simp only [Function.comp_apply, ← restrictAlong_comp]
  rfl

variable (D : ∀ n, FinChain (XiPrefixState n))

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
noncomputable def discreteSampleMarginal (I : Finset (ℕ × ℕ)) :
    Measure (∀ i : I, XiPrefixState i.1.1) :=
  ((D (discreteSampleBound I)).pathLaw ⊥).map (discreteSampleObservation I le_rfl)

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
instance isProbabilityMeasure_discreteSampleMarginal (I : Finset (ℕ × ℕ)) :
    IsProbabilityMeasure (discreteSampleMarginal D I) := by
  unfold discreteSampleMarginal
  exact (Measure.isProbabilityMeasure_map_iff (measurable_discreteSampleObservation I
    le_rfl).aemeasurable).mpr inferInstance

variable (hD : ∀ {m n} (h : m ≤ n), (D n).Lumps (restrictAlong (Fin.castLE h)) (D m))
include hD

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem map_pathLaw_discreteSampleObservation (I : Finset (ℕ × ℕ)) {n : ℕ}
    (hn : discreteSampleBound I ≤ n) :
    ((D n).pathLaw ⊥).map (discreteSampleObservation I hn) = discreteSampleMarginal D I := by
  let f (w : ℕ → XiPrefixState n) (t : ℕ) := restrictAlong (Fin.castLE hn) (w t)
  have hf : Measurable f := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := restrictAlong (Fin.castLE hn))).comp (measurable_pi_apply t)
  have hmap := (hD hn).map_pathLaw ⊥
  rw [restrictAlong_bot (Fin.castLE_injective hn)] at hmap
  rw [← discreteSampleObservation_comp_prefix I le_rfl hn,
    ← Measure.map_map (measurable_discreteSampleObservation I le_rfl) hf, hmap]
  rfl

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem discreteSampleMarginal_projective :
    IsProjectiveMeasureFamily (α := fun i : ℕ × ℕ => XiPrefixState i.1)
      (discreteSampleMarginal D) := by
  intro I J hJI
  have hbound : discreteSampleBound J ≤ discreteSampleBound I := Finset.sup_mono hJI
  have he :
      Finset.restrict₂ (π := fun i : ℕ × ℕ => XiPrefixState i.1) hJI ∘
        discreteSampleObservation I le_rfl = discreteSampleObservation J hbound := rfl
  symm
  change Measure.map (Finset.restrict₂ (π := fun i : ℕ × ℕ => XiPrefixState i.1) hJI)
    (((D (discreteSampleBound I)).pathLaw ⊥).map (discreteSampleObservation I le_rfl)) = _
  have hr : Measurable (Finset.restrict₂ (π := fun i : ℕ × ℕ => XiPrefixState i.1) hJI) :=
    Measurable.of_eval fun j => measurable_pi_apply (⟨j, hJI j.2⟩ : I)
  rw [Measure.map_map hr (measurable_discreteSampleObservation I le_rfl), he,
    map_pathLaw_discreteSampleObservation D hD J hbound]

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
noncomputable def discreteSamplePathLaw : Measure DiscreteSamplePathSpace :=
  Classical.choose (finite_projectiveLimit_existsUnique (X := fun i : ℕ × ℕ => XiPrefixState i.1)
    (discreteSampleMarginal D) (discreteSampleMarginal_projective D hD)).exists

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
instance isProbabilityMeasure_discreteSamplePathLaw :
    IsProbabilityMeasure (discreteSamplePathLaw D hD) :=
  (Classical.choose_spec (finite_projectiveLimit_existsUnique
    (X := fun i : ℕ × ℕ => XiPrefixState i.1) (discreteSampleMarginal D)
    (discreteSampleMarginal_projective D hD)).exists).1

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem discreteSamplePathLaw_projective :
    IsProjectiveLimit (discreteSamplePathLaw D hD) (discreteSampleMarginal D) :=
  (Classical.choose_spec (finite_projectiveLimit_existsUnique
    (X := fun i : ℕ × ℕ => XiPrefixState i.1) (discreteSampleMarginal D)
    (discreteSampleMarginal_projective D hD)).exists).2

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem map_discreteSamplePathLaw_sample (n : ℕ) :
    (discreteSamplePathLaw D hD).map (fun p t => p (n, t)) = (D n).pathLaw ⊥ := by
  have hrow : Measurable (fun (p : DiscreteSamplePathSpace) (t : ℕ) => p (n, t)) :=
    Measurable.of_eval fun t => measurable_pi_apply (n, t)
  have : IsProbabilityMeasure ((discreteSamplePathLaw D hD).map (fun p t => p (n, t))) :=
    (Measure.isProbabilityMeasure_map_iff hrow.aemeasurable).mpr inferInstance
  refine measure_ext_of_cylinder (T := XiPrefixState n)
    (μ := (discreteSamplePathLaw D hD).map (fun p t => p (n, t)))
    (ν := (D n).pathLaw ⊥) ?_
  intro k z
  let I := (Finset.Iic k).image (fun t => (n, t))
  have ht (t : ℕ) (h : t ≤ k) : (n, t) ∈ I :=
    Finset.mem_image.mpr ⟨t, Finset.mem_Iic.mpr h, rfl⟩
  have hb : discreteSampleBound I ≤ n := by
    apply Finset.sup_le
    intro i hi
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact le_rfl
  let A : Set (∀ i : I, XiPrefixState i.1.1) :=
    {p | ∀ t (h : t ≤ k), p ⟨(n, t), ht t h⟩ = z t}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hπ : Measurable (I.restrict : DiscreteSamplePathSpace → _) := Finset.measurable_restrict I
  have he : (fun (p : DiscreteSamplePathSpace) t => p (n, t)) ⁻¹'
      {w | ∀ t ≤ k, w t = z t} = I.restrict ⁻¹' A := rfl
  have he' : discreteSampleObservation I hb ⁻¹' A = {w | ∀ t ≤ k, w t = z t} := by
    ext w
    change (∀ t (h : t ≤ k), restrictAlong (Fin.castLE (_ : n ≤ n)) (w t) = z t) ↔
      ∀ t ≤ k, w t = z t
    simp only [show (Fin.castLE (le_rfl : n ≤ n) : Fin n → Fin n) = id from rfl,
      restrictAlong_id]
  have hset : MeasurableSet {w : ℕ → XiPrefixState n | ∀ t ≤ k, w t = z t} := by
    rw [← he']
    exact hA.preimage (measurable_discreteSampleObservation I hb)
  rw [Measure.map_apply hrow hset, he, ← Measure.map_apply hπ hA,
    discreteSamplePathLaw_projective D hD I,
    ← map_pathLaw_discreteSampleObservation D hD I hb,
    Measure.map_apply (measurable_discreteSampleObservation I hb) hA, he']

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem ae_discreteSamplePathLaw_restrict :
    ∀ᵐ p ∂discreteSamplePathLaw D hD, ∀ m n t : ℕ, ∀ h : m ≤ n,
      restrictAlong (Fin.castLE h) (p (n, t)) = p (m, t) := by
  simp only [ae_all_iff]
  intro m n t h
  let I : Finset (ℕ × ℕ) := {(m, t), (n, t)}
  let im : I := ⟨(m, t), Finset.mem_insert_self _ _⟩
  let inat : I := ⟨(n, t), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let A : Set (∀ i : I, XiPrefixState i.1.1) :=
    {p | restrictAlong (Fin.castLE h) (p inat) = p im}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hπ : Measurable (I.restrict : DiscreteSamplePathSpace → _) := Finset.measurable_restrict I
  change ∀ᵐ p ∂discreteSamplePathLaw D hD,
    I.restrict (π := fun i : ℕ × ℕ => XiPrefixState i.1) p ∈ A
  apply (ae_map_iff hπ.aemeasurable hA).mp
  rw [discreteSamplePathLaw_projective D hD I]
  change ∀ᵐ p ∂((D (discreteSampleBound I)).pathLaw ⊥).map
    (discreteSampleObservation I le_rfl), p ∈ A
  apply (ae_map_iff (measurable_discreteSampleObservation I le_rfl).aemeasurable hA).mpr
  exact Eventually.of_forall fun w => by
    change restrictAlong (Fin.castLE h)
      (restrictAlong (Fin.castLE (_ : n ≤ discreteSampleBound I)) (w t)) =
        restrictAlong (Fin.castLE (_ : m ≤ discreteSampleBound I)) (w t)
    rw [← restrictAlong_comp]
    rfl

omit hD

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
@[instance_reducible]
noncomputable def decodeDiscreteSamplePath (p : DiscreteSamplePathSpace) : ℕ → EInf :=
  fun t => infinitePartitionOfObservations (fun n => p (n, t))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem measurable_decodeDiscreteSamplePath :
    Measurable decodeDiscreteSamplePath :=
  Measurable.of_eval fun t => measurable_infinitePartitionOfObservations.comp
    (Measurable.of_eval fun n => measurable_pi_apply (n, t))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def observeDiscretePartitionPath (p : ℕ → EInf) : DiscreteSamplePathSpace :=
  fun i => finitePartitionOfSetoid (restrictInf i.1 (p i.2))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem measurable_observeDiscretePartitionPath :
    Measurable observeDiscretePartitionPath :=
  Measurable.of_eval fun i => Measurable.of_discrete.comp
    ((measurable_restrictInf i.1).comp (measurable_pi_apply i.2))

include hD

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def infiniteDiscretePartitionPathLaw : Measure (ℕ → EInf) :=
  (discreteSamplePathLaw D hD).map decodeDiscreteSamplePath

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
instance isProbabilityMeasure_infiniteDiscretePartitionPathLaw :
    IsProbabilityMeasure (infiniteDiscretePartitionPathLaw D hD) :=
  (Measure.isProbabilityMeasure_map_iff measurable_decodeDiscreteSamplePath.aemeasurable).mpr
    inferInstance

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem map_infiniteDiscretePartitionPathLaw_observe :
    (infiniteDiscretePartitionPathLaw D hD).map observeDiscretePartitionPath =
      discreteSamplePathLaw D hD := by
  unfold infiniteDiscretePartitionPathLaw
  rw [Measure.map_map measurable_observeDiscretePartitionPath measurable_decodeDiscreteSamplePath]
  conv_rhs => rw [← Measure.map_id (μ := discreteSamplePathLaw D hD)]
  apply Measure.map_congr
  filter_upwards [ae_discreteSamplePathLaw_restrict D hD] with p hp
  funext i
  have hcomp : CompatiblePartitionObservations (fun n => p (n, i.2)) := by
    intro n
    rw [restrictLast_eq_restrictAlong]
    exact hp n (n + 1) i.2 (Nat.le_succ n)
  change finitePartitionOfSetoid
    (restrictInf i.1 (infinitePartitionOfObservations (fun n => p (n, i.2)))) = p i
  rw [infinitePartitionOfObservations_restrict _ hcomp,
    finitePartitionOfSetoid_finpartitionSetoid]

end Rhone.Coalescent.ExchangeablePartition
