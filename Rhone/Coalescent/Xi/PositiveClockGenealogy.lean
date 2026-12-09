/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PositiveClock
public import Rhone.Coalescent.Xi.DiscreteClockLimit

/-! # A common iid paintbox drive for the positive-clock Xi genealogy -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped ENNReal NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiLeastRepresentative {n : ℕ} (π : XiPrefixState n) (i : Fin n) : Fin n :=
  (π.part i).min' ⟨i, π.mem_part (mem_univ i)⟩

private theorem xiLeastRepresentative_mem {n : ℕ} (π : XiPrefixState n) (i : Fin n) :
    xiLeastRepresentative π i ∈ π.part i :=
  min'_mem _ _

private theorem xiLeastRepresentative_le {n : ℕ} (π : XiPrefixState n) {i j : Fin n}
    (hj : j ∈ π.part i) : xiLeastRepresentative π i ≤ j :=
  min'_le _ _ hj

private theorem xiLeastRepresentative_eq_iff {n : ℕ} (π : XiPrefixState n) (i j : Fin n) :
    xiLeastRepresentative π i = xiLeastRepresentative π j ↔ π.part i = π.part j := by
  constructor
  · intro h
    have hi := π.part_eq_of_mem (π.part_mem.mpr (mem_univ i)) (xiLeastRepresentative_mem π i)
    have hj := π.part_eq_of_mem (π.part_mem.mpr (mem_univ j)) (xiLeastRepresentative_mem π j)
    rw [h, hj] at hi
    exact hi.symm
  · intro h
    exact le_antisymm
      (xiLeastRepresentative_le π (h.symm ▸ xiLeastRepresentative_mem π j))
      (xiLeastRepresentative_le π (h ▸ xiLeastRepresentative_mem π i))

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiLeastRepresentative_restrictAlong {m n : ℕ} (h : m ≤ n)
    (π : XiPrefixState n) (i : Fin m) :
    Fin.castLE h (xiLeastRepresentative (restrictAlong (Fin.castLE h) π) i) =
      xiLeastRepresentative π (Fin.castLE h i) := by
  let j := xiLeastRepresentative π (Fin.castLE h i)
  have hji : j ≤ Fin.castLE h i := xiLeastRepresentative_le π (π.mem_part (mem_univ _))
  have hjm : j.val < m := lt_of_le_of_lt hji i.isLt
  let j' : Fin m := ⟨j.val, hjm⟩
  have he : Fin.castLE h j' = j := Fin.ext rfl
  have hjmem : j' ∈ (restrictAlong (Fin.castLE h) π).part i := by
    rw [part_restrictAlong, mem_pullBlock, he]
    exact xiLeastRepresentative_mem π _
  have hrmem := xiLeastRepresentative_mem (restrictAlong (Fin.castLE h) π) i
  rw [part_restrictAlong, mem_pullBlock] at hrmem
  apply le_antisymm
  · change Fin.castLE h (xiLeastRepresentative (restrictAlong (Fin.castLE h) π) i) ≤ j
    rw [← he]
    exact xiLeastRepresentative_le _ hjmem
  · exact xiLeastRepresentative_le π hrmem

open Classical in
/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiLeastCoagulate {n : ℕ} (π : XiPrefixState n) (z : ℕ → ℕ) : XiPrefixState n :=
  Finpartition.ofSetoid (Setoid.comap (fun i => (xiLeastRepresentative π i).val) (paintboxRel z))

private theorem xiLeastCoagulate_mem_part_iff {n : ℕ} (π : XiPrefixState n)
    (z : ℕ → ℕ) (i j : Fin n) :
    j ∈ (xiLeastCoagulate π z).part i ↔
      (paintboxRel z).r (xiLeastRepresentative π i).val (xiLeastRepresentative π j).val := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiLeastCoagulate_restrictAlong {m n : ℕ} (h : m ≤ n)
    (π : XiPrefixState n) (z : ℕ → ℕ) :
    restrictAlong (Fin.castLE h) (xiLeastCoagulate π z) =
      xiLeastCoagulate (restrictAlong (Fin.castLE h) π) z := by
  apply eq_of_part_eq
  intro i
  ext j
  rw [part_restrictAlong, mem_pullBlock, xiLeastCoagulate_mem_part_iff,
    xiLeastCoagulate_mem_part_iff, ← xiLeastRepresentative_restrictAlong h π i,
    ← xiLeastRepresentative_restrictAlong h π j]
  rfl

private theorem exists_perm_xiLeastRepresentative {n : ℕ} (π : XiPrefixState n) :
    ∃ τ : Equiv.Perm ℕ, ∀ i : Fin n,
      τ (xiBlockIndex π i).val = (xiLeastRepresentative π i).val := by
  let b := Fintype.card π.parts
  let f (j : Fin b) := (xiBlockIndex_surjective π j).choose
  have hf (j : Fin b) : xiBlockIndex π (f j) = j := (xiBlockIndex_surjective π j).choose_spec
  let g (j : Fin b) := (xiLeastRepresentative π (f j)).val
  have hg : Function.Injective g := by
    intro i j hij
    have hpart := (xiLeastRepresentative_eq_iff π (f i) (f j)).mp (Fin.ext hij)
    exact (hf i).symm.trans (((xiBlockIndex_eq_iff π _ _).mpr hpart).trans (hf j))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin b => i.val) g
    Fin.val_injective hg
  refine ⟨τ, fun i => ?_⟩
  rw [hτ]
  apply congrArg Fin.val
  apply (xiLeastRepresentative_eq_iff π _ _).mpr
  exact (xiBlockIndex_eq_iff π _ _).mp (hf (xiBlockIndex π i))

private theorem xiLeastCoagulate_perm {n : ℕ} (π : XiPrefixState n) (τ : Equiv.Perm ℕ)
    (hτ : ∀ i : Fin n, τ (xiBlockIndex π i).val = (xiLeastRepresentative π i).val)
    (z : ℕ → ℕ) : xiLeastCoagulate π z = xiCoagulate π (z ∘ τ) := by
  apply eq_of_part_eq
  intro i
  ext j
  rw [xiLeastCoagulate_mem_part_iff, xiCoagulate_mem_part_iff, xiColourTag_eq_iff, paintboxRel_rel]
  simp only [Function.comp_apply, hτ]
  apply or_congr _ Iff.rfl
  rw [← hτ, ← hτ, τ.injective.eq_iff]
  exact Fin.ext_iff.symm

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem measurable_xiLeastCoagulate {n : ℕ} (π : XiPrefixState n) :
    Measurable (xiLeastCoagulate π) := by
  obtain ⟨τ, hτ⟩ := exists_perm_xiLeastRepresentative π
  have he : xiLeastCoagulate π = xiCoagulate π ∘ (fun z => z ∘ τ) :=
    funext (xiLeastCoagulate_perm π τ hτ)
  rw [he]
  exact (measurable_xiCoagulate π).comp (Measurable.of_eval fun i => measurable_pi_apply (τ i))

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem iidColourMeasure_map_xiLeastCoagulate {n : ℕ} (p : RankedMass) (π : XiPrefixState n) :
    (iidColourMeasure p.1).map (xiLeastCoagulate π) = xiPaintboxLaw p π := by
  obtain ⟨τ, hτ⟩ := exists_perm_xiLeastRepresentative π
  have he : xiLeastCoagulate π = xiCoagulate π ∘ (fun z => z ∘ τ) :=
    funext (xiLeastCoagulate_perm π τ hτ)
  rw [he, ← Measure.map_map (measurable_xiCoagulate π)
    (Measurable.of_eval fun i => measurable_pi_apply (τ i))]
  rw [show (iidColourMeasure p.1).map (fun z => z ∘ τ) = iidColourMeasure p.1 from
    iidColourMeasure_map_perm p.1 τ.symm]
  rfl

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiLeastCoagulate_zero {n : ℕ} (π : XiPrefixState n) :
    xiLeastCoagulate π (fun _ => 0) = π := by
  obtain ⟨τ, hτ⟩ := exists_perm_xiLeastRepresentative π
  rw [xiLeastCoagulate_perm π τ hτ]
  exact xiCoagulate_zero π


/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def rankedColourKernel : Kernel RankedMass (ℕ → ℕ) where
  toFun p := iidColourMeasure p.1
  measurable' := measurable_iidColourMeasure (fun p : RankedMass => p.1)
    measurable_rankedMass_apply

instance : IsMarkovKernel rankedColourKernel :=
  ⟨fun p => (show IsProbabilityMeasure (iidColourMeasure p.1) from inferInstance)⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiGenerationColourLaw (Ξ : Measure RankedMass) (a : ℝ≥0) : Measure (ℕ → ℕ) :=
  let ν := xiEventIntensityMeasure Ξ
  (1 - (a : ℝ≥0∞) * ν Set.univ) • Measure.dirac (fun _ => 0) +
    (a : ℝ≥0∞) • ν.bind rankedColourKernel

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiGenerationColourLaw_isProbabilityMeasure (Ξ : Measure RankedMass) (a : ℝ≥0)
    (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    IsProbabilityMeasure (xiGenerationColourLaw Ξ a) := by
  have hb : ((xiEventIntensityMeasure Ξ).bind rankedColourKernel) Set.univ =
      xiEventIntensityMeasure Ξ Set.univ := by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp
  constructor
  simp only [xiGenerationColourLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, hb]
  exact tsub_add_cancel_of_le h

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiGenerationColourLaw_map (Ξ : Measure RankedMass) (a : ℝ≥0)
    {n : ℕ} (π : XiPrefixState n) :
    (xiGenerationColourLaw Ξ a).map (xiLeastCoagulate π) = xiPositiveClockLaw Ξ a π := by
  have hm := measurable_xiLeastCoagulate π
  have hb : ((xiEventIntensityMeasure Ξ).bind rankedColourKernel).map (xiLeastCoagulate π) =
      (xiEventIntensityMeasure Ξ).bind (xiPaintboxKernel π) := by
    ext A hA
    rw [Measure.map_apply hm hA, Measure.bind_apply (hm hA) (Kernel.aemeasurable _),
      Measure.bind_apply hA (Kernel.aemeasurable _)]
    apply lintegral_congr
    intro p
    have hp := congrArg (fun μ : Measure (XiPrefixState n) => μ A)
      (iidColourMeasure_map_xiLeastCoagulate p π)
    rwa [Measure.map_apply hm hA] at hp
  rw [xiGenerationColourLaw, xiPositiveClockLaw, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, xiLeastCoagulate_zero, hb]

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiGenerationColourStream (Ξ : Measure RankedMass) (a : ℝ≥0) :
    Measure (ℕ → ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ a)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiGenerationColourStream_iid (Ξ : Measure RankedMass) (a : ℝ≥0)
    (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    iIndepFun (fun t (z : ℕ → ℕ → ℕ) => z t) (xiGenerationColourStream Ξ a) ∧
      ∀ t, (xiGenerationColourStream Ξ a).map (fun z => z t) = xiGenerationColourLaw Ξ a := by
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ a h
  exact ⟨iIndepFun_infinitePi (X := fun _ (z : ℕ → ℕ) => z) (fun _ => measurable_id),
    Measure.infinitePi_map_eval (fun _ : ℕ => xiGenerationColourLaw Ξ a)⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiGenerationPrefix (n : ℕ) (z : ℕ → ℕ → ℕ) : ℕ → XiPrefixState n
  | 0 => ⊥
  | t + 1 => xiLeastCoagulate (xiGenerationPrefix n z t) (z t)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiGenerationPrefix_restrictAlong {m n : ℕ} (h : m ≤ n) (z : ℕ → ℕ → ℕ) (t : ℕ) :
    restrictAlong (Fin.castLE h) (xiGenerationPrefix n z t) = xiGenerationPrefix m z t := by
  induction t with
  | zero => exact restrictAlong_bot (Fin.castLE_injective h)
  | succ t ih =>
    simp only [xiGenerationPrefix, xiLeastCoagulate_restrictAlong h, ih]

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem measurable_xiGenerationPrefix (n : ℕ) : Measurable (xiGenerationPrefix n) := by
  apply Measurable.of_eval
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hm : Measurable (fun p : XiPrefixState n × (ℕ → ℕ) => xiLeastCoagulate p.1 p.2) :=
      measurable_from_prod_countable_right measurable_xiLeastCoagulate
    have hprev : Measurable (fun z : ℕ → ℕ → ℕ => xiGenerationPrefix n z t) := ih
    have hcol : Measurable (fun z : ℕ → ℕ → ℕ => z t) := measurable_pi_apply t
    change Measurable (fun z : ℕ → ℕ → ℕ => xiLeastCoagulate (xiGenerationPrefix n z t) (z t))
    have hpair : Measurable (fun z : ℕ → ℕ → ℕ => (xiGenerationPrefix n z t, z t)) :=
      hprev.prodMk hcol
    exact hm.comp (f := fun z : ℕ → ℕ → ℕ => (xiGenerationPrefix n z t, z t)) hpair

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiGenerationSamplePath (z : ℕ → ℕ → ℕ) : DiscreteSamplePathSpace :=
  fun i => xiGenerationPrefix i.1 z i.2

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem measurable_xiGenerationSamplePath : Measurable xiGenerationSamplePath :=
  Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_xiGenerationPrefix i.1)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
@[instance_reducible]
def xiGenerationInfinitePath (z : ℕ → ℕ → ℕ) : ℕ → EInf :=
  decodeDiscreteSamplePath (xiGenerationSamplePath z)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem measurable_xiGenerationInfinitePath : Measurable xiGenerationInfinitePath :=
  measurable_decodeDiscreteSamplePath.comp measurable_xiGenerationSamplePath

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem observe_xiGenerationInfinitePath (z : ℕ → ℕ → ℕ) :
    observeDiscretePartitionPath (xiGenerationInfinitePath z) = xiGenerationSamplePath z := by
  funext i
  have hcomp : CompatiblePartitionObservations (fun n => xiGenerationPrefix n z i.2) := by
    intro n
    rw [restrictLast_eq_restrictAlong]
    exact xiGenerationPrefix_restrictAlong (Nat.le_succ n) z i.2
  change finitePartitionOfSetoid
    (restrictInf i.1 (infinitePartitionOfObservations (fun n => xiGenerationPrefix n z i.2))) = _
  rw [infinitePartitionOfObservations_restrict _ hcomp, finitePartitionOfSetoid_finpartitionSetoid]
  rfl


private theorem xiGenerationPrefix_preimage_cylinder {n : ℕ} (k : ℕ)
    (w : ℕ → XiPrefixState n) :
    xiGenerationPrefix n ⁻¹' {x | ∀ i ≤ k, x i = w i} =
      if (⊥ : XiPrefixState n) = w 0 then
        Set.pi (range k : Set ℕ) (fun t => xiLeastCoagulate (w t) ⁻¹' {w (t+1)})
      else ∅ := by
  classical
  ext z
  change (∀ t ≤ k, xiGenerationPrefix n z t = w t) ↔ _
  split_ifs with h
  · simp only [Set.mem_pi, Finset.mem_coe, mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz t ht
      have he := hz (t+1) (by omega)
      change xiLeastCoagulate (xiGenerationPrefix n z t) (z t) = _ at he
      rwa [hz t (by omega)] at he
    · intro hz t ht
      induction t with
      | zero => exact h
      | succ t ih =>
        change xiLeastCoagulate (xiGenerationPrefix n z t) (z t) = w (t+1)
        rw [ih (by omega)]
        exact hz t (by omega)
  · simp only [Set.notMem_empty, iff_false]
    exact fun hz => h (hz 0 (Nat.zero_le _))

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
def xiPositiveClockFinChain (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (a : ℝ≥0)
    (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (n : ℕ) : FinChain (XiPrefixState n) :=
  FinChain.ofRowStochastic (1 + (a : ℝ) • (xiPartitionChain Ξ).Q)
    (xiPartitionChain_positiveClock_rowStochastic Ξ a ha h)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem map_xiGenerationColourStream_prefix (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (n : ℕ) :
    (xiGenerationColourStream Ξ a).map (xiGenerationPrefix n) =
      (xiPositiveClockFinChain Ξ a ha h n).pathLaw ⊥ := by
  classical
  let μ := xiGenerationColourLaw Ξ a
  let ν := xiGenerationColourStream Ξ a
  let C := xiPositiveClockFinChain Ξ a ha h n
  let _ : IsProbabilityMeasure μ := xiGenerationColourLaw_isProbabilityMeasure Ξ a h
  let _ : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => μ))
    infer_instance
  change ν.map (xiGenerationPrefix n) = C.pathLaw ⊥
  apply measure_ext_of_cylinder
  intro k w
  let A : Set (ℕ → XiPrefixState n) := {x | ∀ i ≤ k, x i = w i}
  have hA : MeasurableSet A := by
    have he : A = ⋂ i, ⋂ (_ : i ≤ k), (fun x : ℕ → XiPrefixState n => x i) ⁻¹' {w i} := by
      ext x
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurable_pi_apply i (measurableSet_singleton (w i))
  change ν.map (xiGenerationPrefix n) A = C.pathLaw ⊥ A
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change _ = (C.pathLaw ⊥).real {x | ∀ i ≤ k, x i = w i}
  rw [FinChain.pathLaw_real_cylinder, Measure.map_apply (measurable_xiGenerationPrefix n) hA]
  change (ν (xiGenerationPrefix n ⁻¹' {x | ∀ i ≤ k, x i = w i})).toReal = _
  rw [xiGenerationPrefix_preimage_cylinder]
  split_ifs with h₀
  · rw [show ν = Measure.infinitePi (fun _ : ℕ => μ) from rfl,
      Measure.infinitePi_pi (fun _ : ℕ => μ) (fun t _ => measurable_xiLeastCoagulate (w t)
        (measurableSet_singleton (w (t+1)))), ENNReal.toReal_prod, one_mul]
    apply prod_congr rfl
    intro t _
    change μ.real (xiLeastCoagulate (w t) ⁻¹' {w (t+1)}) = _
    rw [← map_measureReal_apply (measurable_xiLeastCoagulate (w t))
      (measurableSet_singleton (w (t+1)))]
    change ((xiGenerationColourLaw Ξ a).map (xiLeastCoagulate (w t))).real {w (t+1)} = _
    rw [xiGenerationColourLaw_map, xiPositiveClockLaw_matrix Ξ a ha h]
    rfl
  · rw [measure_empty, ENNReal.toReal_zero, zero_mul]


/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem map_xiGenerationColourStream_samplePath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    (xiGenerationColourStream Ξ a).map xiGenerationSamplePath =
      xiAffineDiscretePathLaw Ξ a (xiPositiveClockFinChain Ξ a ha h) (fun _ => rfl) := by
  let C := xiPositiveClockFinChain Ξ a ha h
  have hC : ∀ {m n : ℕ} (h : m ≤ n), (C n).Lumps (restrictAlong (Fin.castLE h)) (C m) :=
    CanningsModel.xi_affine_transition_lumps Ξ (a : ℝ) C (fun _ => rfl)
  let ν := xiGenerationColourStream Ξ a
  let _ : IsProbabilityMeasure (xiGenerationColourLaw Ξ a) :=
    xiGenerationColourLaw_isProbabilityMeasure Ξ a h
  let _ : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ a))
    infer_instance
  have hp : IsProjectiveLimit (ν.map xiGenerationSamplePath) (discreteSampleMarginal C) := by
    intro I
    let f := discreteSampleObservation I le_rfl
    have he : (I.restrict : DiscreteSamplePathSpace → _) ∘ xiGenerationSamplePath =
        f ∘ xiGenerationPrefix (discreteSampleBound I) := by
      funext z i
      exact (xiGenerationPrefix_restrictAlong (Finset.le_sup (f := Prod.fst) i.property) z _).symm
    change (ν.map xiGenerationSamplePath).map I.restrict = _
    rw [Measure.map_map (Finset.measurable_restrict _) measurable_xiGenerationSamplePath, he,
      ← Measure.map_map (measurable_discreteSampleObservation I le_rfl)
        (measurable_xiGenerationPrefix _), map_xiGenerationColourStream_prefix Ξ a ha h]
    rfl
  change ν.map xiGenerationSamplePath = discreteSamplePathLaw C hC
  exact (finite_projectiveLimit_existsUnique _ (discreteSampleMarginal_projective C hC)).unique
    ⟨inferInstance, hp⟩ ⟨inferInstance, discreteSamplePathLaw_projective C hC⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem map_xiGenerationColourStream_affinePath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + (a : ℝ) • (xiPartitionChain (α := Fin n) Ξ).Q) :
    (xiGenerationColourStream Ξ a).map xiGenerationSamplePath =
      xiAffineDiscretePathLaw Ξ a C hC := by
  have he : C = xiPositiveClockFinChain Ξ a ha h := by
    funext n
    have hInjective : Function.Injective (FinChain.P (S := XiPrefixState n)) := by
      intro A B hAB
      cases A
      cases B
      cases hAB
      rfl
    exact hInjective (hC n)
  subst C
  exact map_xiGenerationColourStream_samplePath Ξ a ha h

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem map_xiGenerationColourStream_infinitePath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    (xiGenerationColourStream Ξ a).map xiGenerationInfinitePath =
      infiniteDiscretePartitionPathLaw (xiPositiveClockFinChain Ξ a ha h)
        (CanningsModel.xi_affine_transition_lumps Ξ (a : ℝ) _ (fun _ => rfl)) := by
  change (xiGenerationColourStream Ξ a).map (decodeDiscreteSamplePath ∘ xiGenerationSamplePath) = _
  rw [← Measure.map_map measurable_decodeDiscreteSamplePath measurable_xiGenerationSamplePath,
    map_xiGenerationColourStream_samplePath Ξ a ha h]
  rfl


local notation "prefixOf[" n ", " r "]" => finitePartitionOfSetoid (restrictInf n r)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
@[instance_reducible]
def xiGenerationCoagulate (R : EInf) (z : ℕ → ℕ) : EInf :=
  infinitePartitionOfObservations
    (fun n => xiLeastCoagulate (prefixOf[n, R]) z)

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem measurable_xiGenerationCoagulate :
    Measurable (fun u : EInf × (ℕ → ℕ) => xiGenerationCoagulate u.1 u.2) := by
  let f (u : EInf × (ℕ → ℕ)) (n : ℕ) := xiLeastCoagulate prefixOf[n, u.1] u.2
  change Measurable (infinitePartitionOfObservations ∘ f)
  apply measurable_infinitePartitionOfObservations.comp
  apply Measurable.of_eval
  intro n
  have hm : Measurable (fun u : XiPrefixState n × (ℕ → ℕ) => xiLeastCoagulate u.1 u.2) :=
    measurable_from_prod_countable_right measurable_xiLeastCoagulate
  have hp : Measurable (fun u : EInf × (ℕ → ℕ) => prefixOf[n, u.1]) :=
    (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp measurable_fst)
  have hu : Measurable (fun u : EInf × (ℕ → ℕ) => (prefixOf[n, u.1], u.2)) :=
    hp.prodMk measurable_snd
  exact hm.comp (f := fun u : EInf × (ℕ → ℕ) => (prefixOf[n, u.1], u.2)) hu

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem transitionPrefix_xiGenerationCoagulate (n : ℕ) (R : EInf) (z : ℕ → ℕ) :
    prefixOf[n, xiGenerationCoagulate R z] =
      xiLeastCoagulate (prefixOf[n, R]) z := by
  let f := fun k => xiLeastCoagulate (prefixOf[k, R]) z
  have hcomp : CompatiblePartitionObservations f := by
    intro n
    change restrictLast (xiLeastCoagulate (prefixOf[n+1, R]) z) = _
    rw [restrictLast_eq_restrictAlong,
      show (Fin.castSucc : Fin n → Fin (n+1)) = Fin.castLE (Nat.le_succ n) from rfl,
      xiLeastCoagulate_restrictAlong]
    change xiLeastCoagulate (restrictAlong (Fin.castLEEmb (Nat.le_succ n))
      prefixOf[n+1, R]) z = f n
    rw [finitePartitionOfSetoid_restrictAlong]
    rfl
  change finitePartitionOfSetoid (restrictInf n (infinitePartitionOfObservations f)) = f n
  rw [infinitePartitionOfObservations_restrict _ hcomp, finitePartitionOfSetoid_finpartitionSetoid]

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiGenerationInfinitePath_succ (z : ℕ → ℕ → ℕ) (t : ℕ) :
    xiGenerationInfinitePath z (t+1) =
      xiGenerationCoagulate (xiGenerationInfinitePath z t) (z t) := by
  apply eq_ofCompatible
  intro n
  have h₀ := congrFun (observe_xiGenerationInfinitePath z) (n,t)
  have h₁ := congrFun (observe_xiGenerationInfinitePath z) (n,t+1)
  change prefixOf[n, xiGenerationInfinitePath z t] =
    xiGenerationPrefix n z t at h₀
  change prefixOf[n, xiGenerationInfinitePath z (t+1)] =
    xiGenerationPrefix n z (t+1) at h₁
  have he : prefixOf[n, xiGenerationInfinitePath z (t+1)] =
      prefixOf[n, xiGenerationCoagulate (xiGenerationInfinitePath z t) (z t)] := by
    rw [transitionPrefix_xiGenerationCoagulate, h₀, h₁]
    rfl
  simpa only [finpartitionSetoid_finitePartitionOfSetoid] using
    congrArg finpartitionSetoid he

/-- Source: schweinsberg2000, sec. 3, pp. 10–12. -/
theorem xiGenerationCoagulate_zero (R : EInf) : xiGenerationCoagulate R (fun _ => 0) = R := by
  apply eq_ofCompatible
  intro n
  have h := transitionPrefix_xiGenerationCoagulate n R (fun _ => 0)
  rw [xiLeastCoagulate_zero] at h
  simpa only [finpartitionSetoid_finitePartitionOfSetoid] using congrArg finpartitionSetoid h

end Rhone.Coalescent.ExchangeablePartition
