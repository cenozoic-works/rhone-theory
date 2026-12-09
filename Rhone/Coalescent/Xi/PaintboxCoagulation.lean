/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxCollision
public import Rhone.Coalescent.KingmanSamplingConsistency

/-! # Paintbox coagulation kernels on the current blocks of a finite partition -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockIndex (π : Finpartition (Finset.univ : Finset α)) (a : α) :
    Fin (Fintype.card π.parts) :=
  (Fintype.equivFin π.parts) ⟨π.part a, π.part_mem.mpr (Finset.mem_univ a)⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiBlockIndex_eq_iff (π : Finpartition (Finset.univ : Finset α)) (a b : α) :
    xiBlockIndex π a = xiBlockIndex π b ↔ π.part a = π.part b := by
  unfold xiBlockIndex
  rw [Equiv.apply_eq_iff_eq]
  exact Subtype.ext_iff

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiBlockIndex_surjective (π : Finpartition (Finset.univ : Finset α)) :
    Surjective (xiBlockIndex π) := by
  intro i
  let b := (Fintype.equivFin π.parts).symm i
  obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts b.property
  refine ⟨a, ?_⟩
  have hb : (⟨π.part a, π.part_mem.mpr (Finset.mem_univ a)⟩ : π.parts) = b :=
    Subtype.ext (π.part_eq_of_mem b.property ha)
  unfold xiBlockIndex
  rw [hb]
  exact Equiv.apply_symm_apply _ _

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
def xiColourTag {b : ℕ} (x : Fin b → ℕ) (i : Fin b) : Sum (Fin b) ℕ :=
  if x i = 0 then Sum.inl i else Sum.inr (x i)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiColourTag_eq_iff {b : ℕ} (x : Fin b → ℕ) (i j : Fin b) :
    xiColourTag x i = xiColourTag x j ↔ i = j ∨ (x i = x j ∧ 1 ≤ x i) := by
  by_cases hi : x i = 0 <;> by_cases hj : x j = 0
  · simp [xiColourTag, hi, hj]
  · have hij : i ≠ j := by intro h; exact hj (h ▸ hi)
    simp [xiColourTag, hi, hj, hij]
  · have hij : i ≠ j := by intro h; exact hi (h ▸ hj)
    simp [xiColourTag, hi, hj, hij]
  · have hipos : 1 ≤ x i := by omega
    simp only [xiColourTag, ite_eq_right hi, ite_eq_right hj, Sum.inr.injEq, hipos,
      and_true]
    exact ⟨fun h => Or.inr h, fun h => h.elim (congrArg x) id⟩

open Classical in
/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiCoagulateWithColours (π : Finpartition (Finset.univ : Finset α))
    (x : Fin (Fintype.card π.parts) → ℕ) : Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofSetoid (Setoid.ker (fun a => xiColourTag x (xiBlockIndex π a)))

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiCoagulate (π : Finpartition (Finset.univ : Finset α)) (z : ℕ → ℕ) :
    Finpartition (Finset.univ : Finset α) :=
  xiCoagulateWithColours π (fun i => z i.val)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiCoagulate_mem_part_iff (π : Finpartition (Finset.univ : Finset α))
    (z : ℕ → ℕ) (a b : α) : b ∈ (xiCoagulate π z).part a ↔
      xiColourTag (fun i => z i.val) (xiBlockIndex π a) =
        xiColourTag (fun i => z i.val) (xiBlockIndex π b) := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiCoagulate_eq_self_iff (π : Finpartition (Finset.univ : Finset α)) (z : ℕ → ℕ) :
    xiCoagulate π z = π ↔
      Injective (xiColourTag (fun i : Fin (Fintype.card π.parts) => z i.val)) := by
  constructor
  · intro h i j hij
    obtain ⟨a, rfl⟩ := xiBlockIndex_surjective π i
    obtain ⟨b, rfl⟩ := xiBlockIndex_surjective π j
    have hm : b ∈ (xiCoagulate π z).part a := (xiCoagulate_mem_part_iff π z a b).mpr hij
    rw [h] at hm
    apply (xiBlockIndex_eq_iff π a b).mpr
    exact ((π.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)).mp hm).symm
  · intro hinj
    apply Rhone.Coalescent.eq_of_part_eq
    intro a
    ext b
    rw [xiCoagulate_mem_part_iff,
      π.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)]
    constructor
    · intro h
      exact ((xiBlockIndex_eq_iff π a b).mp (hinj h)).symm
    · intro h
      exact congrArg _ ((xiBlockIndex_eq_iff π a b).mpr h.symm)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), p. 11. -/
theorem xiCoagulate_ne_self_iff (π : Finpartition (Finset.univ : Finset α)) (z : ℕ → ℕ) :
    xiCoagulate π z ≠ π ↔ z ∈ finitePaintboxCollision (Fintype.card π.parts) := by
  classical
  simp only [ne_eq, xiCoagulate_eq_self_iff]
  constructor
  · intro h
    have h' : ∃ i j, ∃ (_ : xiColourTag (fun i : Fin (Fintype.card π.parts) => z i.val) i =
        xiColourTag (fun i => z i.val) j), i ≠ j := by
      simpa only [Injective, not_forall] using h
    obtain ⟨i, j, hij, hne⟩ := h'
    rcases (xiColourTag_eq_iff _ i j).mp hij with heq | hc
    · exact False.elim (hne heq)
    · exact ⟨i, j, hne, hc⟩
  · rintro ⟨i, j, hne, heq, hpos⟩ hinj
    exact hne (hinj ((xiColourTag_eq_iff _ i j).mpr (Or.inr ⟨heq, hpos⟩)))

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem le_xiCoagulate (π : Finpartition (Finset.univ : Finset α)) (z : ℕ → ℕ) :
    π ≤ xiCoagulate π z := by
  intro B hB
  obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hB
  refine ⟨(xiCoagulate π z).part a,
    (xiCoagulate π z).part_mem.mpr (Finset.mem_univ a), ?_⟩
  intro b hb
  apply (xiCoagulate_mem_part_iff π z a b).mpr
  apply congrArg _
  apply (xiBlockIndex_eq_iff π a b).mpr
  rw [π.part_eq_of_mem hB ha, π.part_eq_of_mem hB hb]

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
scoped instance xiPartitionMeasurableSpace :
    MeasurableSpace (Finpartition (Finset.univ : Finset α)) := ⊤

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
scoped instance xiPartitionDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (Finpartition (Finset.univ : Finset α)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem measurable_xiCoagulate (π : Finpartition (Finset.univ : Finset α)) :
    Measurable (xiCoagulate π) := by
  have hf : Measurable (xiCoagulateWithColours π) := Measurable.of_discrete
  exact hf.comp (Measurable.of_eval (fun i => measurable_pi_apply i.val))

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiPaintboxLaw (p : RankedMass) (π : Finpartition (Finset.univ : Finset α)) :
    Measure (Finpartition (Finset.univ : Finset α)) :=
  (iidColourMeasure p.1).map (xiCoagulate π)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
instance xiPaintboxLaw_isProbabilityMeasure (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) : IsProbabilityMeasure (xiPaintboxLaw p π) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_xiCoagulate π).aemeasurable).mpr inferInstance

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem measurable_xiPaintboxLaw (π : Finpartition (Finset.univ : Finset α)) :
    Measurable (fun p => xiPaintboxLaw p π) :=
  (Measure.measurable_map (xiCoagulate π) (measurable_xiCoagulate π)).comp
    (measurable_iidColourMeasure (fun p : RankedMass => p.1) measurable_rankedMass_apply)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiPaintboxKernel (π : Finpartition (Finset.univ : Finset α)) :
    Kernel RankedMass (Finpartition (Finset.univ : Finset α)) :=
  ⟨fun p => xiPaintboxLaw p π, measurable_xiPaintboxLaw π⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
instance xiPaintboxKernel_isMarkovKernel (π : Finpartition (Finset.univ : Finset α)) :
    IsMarkovKernel (xiPaintboxKernel π) :=
  ⟨fun p => (show IsProbabilityMeasure (xiPaintboxLaw p π) from inferInstance)⟩

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxLaw_exit_mass (p : RankedMass) (π : Finpartition (Finset.univ : Finset α)) :
    xiPaintboxLaw p π {σ | σ ≠ π} =
      iidColourMeasure p.1 (finitePaintboxCollision (Fintype.card π.parts)) := by
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) (MeasurableSet.of_discrete)]
  congr 1
  ext z
  exact xiCoagulate_ne_self_iff π z

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxLaw_exit_bound (p : RankedMass) (π : Finpartition (Finset.univ : Finset α)) :
    xiPaintboxLaw p π {σ | σ ≠ π} ≤
      (Nat.choose π.parts.card 2 : ℝ≥0∞) * paintboxCollisionMass p := by
  rw [xiPaintboxLaw_exit_mass]
  simpa only [Fintype.card_coe] using iidColourMeasure_finite_collision_bound p
    (Fintype.card π.parts)

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxLaw_one_sub_self_bound (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) :
    1 - xiPaintboxLaw p π {π} ≤
      (Nat.choose π.parts.card 2 : ℝ≥0∞) * paintboxCollisionMass p := by
  have heq : {σ | σ ≠ π} = ({π} : Set (Finpartition (Finset.univ : Finset α)))ᶜ := rfl
  rw [← prob_compl_eq_one_sub (MeasurableSet.of_discrete), ← heq]
  exact xiPaintboxLaw_exit_bound p π

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiCoagulate_zero (π : Finpartition (Finset.univ : Finset α)) :
    xiCoagulate π (fun _ => 0) = π := by
  apply (xiCoagulate_eq_self_iff π _).mpr
  intro i j hij
  simpa only [xiColourTag, ite_true, Sum.inl.injEq] using hij

/-- Source: schweinsberg2000, sec. 3, eq. (14), p. 10. -/
theorem xiPaintboxLaw_of_zero (p : RankedMass) (hp : paintboxCollisionMass p = 0)
    (π : Finpartition (Finset.univ : Finset α)) :
    xiPaintboxLaw p π = Measure.dirac π := by
  rw [xiPaintboxLaw, iidColourMeasure, paintboxCollisionMass_zero_pmf p hp,
    PMF.toMeasure_pure, Measure.infinitePi_dirac,
    Measure.map_dirac' (measurable_xiCoagulate π), xiCoagulate_zero]

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPaintboxLaw_singleton_zero_of_not_le (p : RankedMass)
    (π σ : Finpartition (Finset.univ : Finset α)) (h : ¬ π ≤ σ) :
    xiPaintboxLaw p π {σ} = 0 := by
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) (measurableSet_singleton σ)]
  have heq : xiCoagulate π ⁻¹' {σ} = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
    intro hz
    exact h (hz ▸ le_xiCoagulate π z)
  rw [heq, measure_empty]

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxLaw_normalized_exit_bound (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) (hp : paintboxCollisionMass p ≠ 0) :
    xiPaintboxLaw p π {σ | σ ≠ π} / paintboxCollisionMass p ≤
      (Nat.choose π.parts.card 2 : ℝ≥0∞) := by
  apply (ENNReal.div_le_iff hp
    (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p))).mpr
  exact xiPaintboxLaw_exit_bound p π

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintboxLaw_normalized_singleton_bound (p : RankedMass)
    (π σ : Finpartition (Finset.univ : Finset α)) (hπσ : π ≠ σ)
    (hp : paintboxCollisionMass p ≠ 0) :
    xiPaintboxLaw p π {σ} / paintboxCollisionMass p ≤
      (Nat.choose π.parts.card 2 : ℝ≥0∞) := by
  apply le_trans (ENNReal.div_le_div_right ?_ _) (xiPaintboxLaw_normalized_exit_bound p π hp)
  apply measure_mono
  intro τ hτ
  have hτ' : τ = σ := hτ
  exact hτ' ▸ hπσ.symm

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPaintboxLaw_sum_singletons (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) :
    (∑ σ, xiPaintboxLaw p π {σ}) = 1 := by
  simpa only [Measure.toPMF_apply, tsum_fintype] using (xiPaintboxLaw p π).toPMF.tsum_coe

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPaintboxLaw_sum_toReal (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) :
    (∑ σ, (xiPaintboxLaw p π {σ}).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), xiPaintboxLaw_sum_singletons]
  rfl

open Classical in
/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiCoagulatePartition (π : Finpartition (Finset.univ : Finset α)) (R : EInf) :
    Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofSetoid (Setoid.comap (fun a => (xiBlockIndex π a).val) R)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem measurable_xiCoagulatePartition (π : Finpartition (Finset.univ : Finset α)) :
    Measurable (xiCoagulatePartition π) := by
  classical
  have hf : Measurable (fun S : Setoid (Fin (Fintype.card π.parts)) =>
      Finpartition.ofSetoid (Setoid.comap (xiBlockIndex π) S)) := Measurable.of_discrete
  exact hf.comp (measurable_restrictInf (Fintype.card π.parts))

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiCoagulatePartition_paintbox (π : Finpartition (Finset.univ : Finset α)) (z : ℕ → ℕ) :
    xiCoagulatePartition π (paintboxRel z) = xiCoagulate π z := by
  classical
  apply Rhone.Coalescent.eq_of_part_eq
  intro a
  ext b
  rw [xiCoagulatePartition, Finpartition.mem_part_ofSetoid_iff_rel,
    xiCoagulate_mem_part_iff, xiColourTag_eq_iff]
  change (paintboxRel z) (xiBlockIndex π a).val (xiBlockIndex π b).val ↔ _
  rw [paintboxRel_rel]
  exact or_congr Fin.ext_iff.symm Iff.rfl

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPaintboxLaw_eq_rankedPaintbox_map (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) :
    xiPaintboxLaw p π = (rankedPaintboxKernel p).map (xiCoagulatePartition π) := by
  change xiPaintboxLaw p π = (paintboxLaw p.1).map (xiCoagulatePartition π)
  rw [xiPaintboxLaw, paintboxLaw, colouringPartitionLaw,
    Measure.map_map (measurable_xiCoagulatePartition π)
    (measurable_paintboxRel (fun i => measurable_pi_apply i))]
  congr 1
  funext z
  exact (xiCoagulatePartition_paintbox π z).symm

end Rhone.Coalescent.ExchangeablePartition
