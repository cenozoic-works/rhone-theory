/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensPartitionLaw
public import Mathlib.Topology.Algebra.Order.Field

/-! # Singleton probabilities in finite and infinite Ewens partitions -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.Probability Rhone.Combinatorics ExchangeablePartition Filter
open scoped ExchangeablePartition Topology

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

local instance {α : Type*} : MeasurableSpace (Finset α) := ⊤
local instance {α : Type*} : DiscreteMeasurableSpace (Finset α) := ⟨fun _ => trivial⟩
local instance {α : Type*} : MeasurableSpace (Option α) := ⊤
local instance {α : Type*} : DiscreteMeasurableSpace (Option α) := ⟨fun _ => trivial⟩

private theorem crpStep_last_singleton {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    {ζ : Finset (Finset (Fin (n + 1)))} (hζ : IsSetPartition (initSeg (n + 1) n) ζ) :
    (crpStep θ (n + 1) n ζ).toMeasure {η | {Fin.last n} ∈ η} =
      ENNReal.ofReal (θ / (θ + n)) := by
  classical
  have hn : n < n + 1 := Nat.lt_succ_self n
  have hsize : ∑ B ∈ ζ, B.card = n := by
    rw [sum_card_of_isSetPartition hζ, card_initSeg hn.le]
  unfold crpStep
  rw [dite_eq_left ⟨hθ, hn, hsize⟩, PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
    MeasurableSet.of_discrete]
  let A : Set (Option (Finset (Fin (n + 1)))) :=
    (fun o => addElem (Fin.last n) ζ o) ⁻¹' {η | {Fin.last n} ∈ η}
  change PMF.toMeasure _ A = _
  rw [PMF.toMeasure_ofFinset_apply _ _ _ MeasurableSet.of_discrete]
  rw [tsum_eq_single none]
  · simp [A, addElem, crpWeight]
  · intro o ho
    cases o with
    | none => exact (ho rfl).elim
    | some B =>
      by_cases hB : B ∈ ζ
      · have ha : Fin.last n ∉ initSeg (n + 1) n := by simp [mem_initSeg]
        have hnot : {Fin.last n} ∉ ζ := fun h => ha (hζ.2.1 _ h (mem_singleton_self _))
        have hne : ({Fin.last n} : Finset (Fin (n + 1))) ≠ insert (Fin.last n) B := by
          obtain ⟨b, hb⟩ := hζ.nonempty_of_mem hB
          intro h
          have : b = Fin.last n := mem_singleton.mp (h ▸ (mem_insert_of_mem hb))
          exact ha (this ▸ hζ.2.1 B hB hb)
        simp [A, addElem, hne, hnot]
      · simp [Set.indicator, crpWeight, hB]

private theorem crp_last_singleton {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (crp θ (n + 1) (n + 1)).toMeasure {η | {Fin.last n} ∈ η} =
      ENNReal.ofReal (θ / (θ + n)) := by
  classical
  rw [crp, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
  have hs (ζ : Finset (Finset (Fin (n + 1)))) :
      crp θ (n + 1) n ζ * (crpStep θ (n + 1) n ζ).toMeasure {η | {Fin.last n} ∈ η} =
        crp θ (n + 1) n ζ * ENNReal.ofReal (θ / (θ + n)) := by
    by_cases hζ : IsSetPartition (initSeg (n + 1) n) ζ
    · rw [crpStep_last_singleton hθ n hζ]
    · rw [crp_apply hθ _ (Nat.le_succ _), ite_eq_right hζ, zero_mul, zero_mul]
  simp_rw [hs]
  rw [ENNReal.tsum_mul_right, (crp θ (n + 1) n).tsum_coe, one_mul]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17, Thm 1.5, pp. 17–18. -/
theorem crpPartition_singleton {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (a : Fin (n + 1)) :
    (crpPartition hθ (n + 1)).toMeasure {P | {a} ∈ P.parts} =
      ENNReal.ofReal (θ / (θ + n)) := by
  classical
  let σ := Equiv.swap a (Fin.last n)
  have hσ : σ a = Fin.last n := Equiv.swap_apply_left _ _
  have hevent : (fun P => (relabelPartition σ P).parts) ⁻¹' {η | {Fin.last n} ∈ η} =
      {P | {a} ∈ P.parts} := by
    ext P
    change {Fin.last n} ∈ (relabelPartition σ P).parts ↔ {a} ∈ P.parts
    rw [parts_relabelPartition, mapPartitionFamily, ← hσ]
    change {σ.toEmbedding a} ∈ _ ↔ _
    rw [← Finset.map_singleton, Finset.mem_image]
    constructor
    · rintro ⟨B, hB, hEq⟩
      exact (Finset.map_injective σ.toEmbedding hEq) ▸ hB
    · intro ha
      exact ⟨{a}, ha, rfl⟩
  rw [← hevent]
  change (crpPartition hθ (n + 1)).toMeasure
    ((fun P => P.parts) ∘ relabelPartition σ ⁻¹' {η | {Fin.last n} ∈ η}) = _
  rw [← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete,
    ← PMF.map_comp, crpPartition_relabel, crpPartition_map_parts, crp_last_singleton hθ]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17, Thm 1.5, pp. 17–18. -/
theorem infiniteEwensLaw_prefix_singleton {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (a : Fin (n + 1)) :
    infiniteEwensLaw hθ {R : EInf | ∀ j : Fin (n + 1), j ≠ a → ¬ R.r a j} =
      ENNReal.ofReal (θ / (θ + n)) := by
  classical
  have hevent : finitePartitionRestriction (n + 1) ⁻¹' {P | {a} ∈ P.parts} =
      {R : EInf | ∀ j : Fin (n + 1), j ≠ a → ¬ R.r a j} := by
    ext R
    let P := finitePartitionRestriction (n + 1) R
    change {a} ∈ P.parts ↔ ∀ j : Fin (n + 1), j ≠ a → ¬ R.r a j
    have hpart (j : Fin (n + 1)) : j ∈ P.part a ↔ R.r a j :=
      finitePartitionOfSetoid_mem_part (restrictInf (n + 1) R) a j
    constructor
    · intro ha j hja hj
      have hp := P.part_eq_of_mem ha (mem_singleton_self a)
      apply hja
      simpa only [hp, mem_singleton] using (hpart j).mpr hj
    · intro h
      have hp : P.part a = {a} := by
        ext j
        rw [hpart, mem_singleton]
        exact ⟨fun hj => Classical.byContradiction (fun hja => h j hja hj),
          fun hja => hja.symm ▸ R.refl (a : ℕ)⟩
      rw [← hp]
      exact P.part_mem.mpr (mem_univ _)
  rw [← hevent, ← Measure.map_apply (measurable_finitePartitionRestriction _) MeasurableSet.of_discrete,
    infiniteEwensLaw_finiteMarginal, crpPartition_singleton hθ]

/-- Source: berestycki2009, sec. 1.3.1, pp. 17–18. -/
theorem infiniteEwensLaw_singleton_zero {θ : ℝ} (hθ : 0 < θ) :
    infiniteEwensLaw hθ {R : EInf | ∀ j : ℕ, j ≠ 0 → ¬ R.r 0 j} = 0 := by
  have hlimit : Tendsto (fun n : ℕ => ENNReal.ofReal (θ / (θ + n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => θ + (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hθ.le) tendsto_natCast_atTop_atTop
    simpa only [ENNReal.ofReal_zero, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero.comp ht).const_mul θ)
  refine le_antisymm (ge_of_tendsto' hlimit fun n => ?_) bot_le
  rw [← infiniteEwensLaw_prefix_singleton hθ n 0]
  apply measure_mono
  intro R hR j hj
  exact hR j (fun hj' => hj (Fin.ext hj'))

end Rhone.Coalescent
