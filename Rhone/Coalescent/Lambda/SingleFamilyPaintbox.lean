/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.RankedSource
public import Rhone.Coalescent.Lambda.SingleFamilyCoagulation
public import Rhone.Coalescent.MohleSagitov.XiGenerator.LeafProbe
public import Rhone.Coalescent.TwoTypeAncestry.PartitionWord

/-! # Exact single-family paintbox probabilities -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.Coalescent Finset
open MohleSagitov.XiExpansion
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (π : Finpartition (univ : Finset α))

theorem ae_singleFamilyRankedMass_colour_le_one (x : unitInterval) :
    ∀ᵐ z ∂iidColourMeasure (singleFamilyRankedMass x).1, ∀ n : ℕ, z n ≤ 1 := by
  let p := (singleFamilyRankedMass x).1
  have hP : ∀ᵐ k ∂p.toMeasure, k ≤ 1 := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff p MeasurableSet.of_discrete]
    apply Set.disjoint_left.mpr
    intro k hk hn
    have hK : 2 ≤ k := by
      change ¬k ≤ 1 at hn
      omega
    obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [PMF.mem_support_iff] at hk
    subst k
    exact hk (singleFamilyRankedMass_tail x j)
  apply ae_all_iff.mpr
  intro n
  have hM : Measurable (fun z : ℕ → ℕ => z n) := measurable_pi_apply n
  change ∀ᵐ z ∂iidColourMeasure p, z n ≤ 1
  apply (ae_map_iff (μ := iidColourMeasure p) (p := fun k : ℕ => k ≤ 1)
    hM.aemeasurable MeasurableSet.of_discrete).mp
  rw [iidColourMeasure_map_eval]
  exact hP

private theorem singleFamily_word_mass (x : unitInterval) {s : Finset (Finset α)}
    (hs : s ⊆ π.parts) :
    (iidColourMeasure (singleFamilyRankedMass x).1
      {z | ∀ B : π.parts, z (xiSingleFamilyBlockIndex π B) = if B.val ∈ s then 1 else 0}).toReal =
      (x : ℝ) ^ s.card * (1 - (x : ℝ)) ^ (π.parts.card - s.card) := by
  classical
  let p := (singleFamilyRankedMass x).1
  let f (B : π.parts) : ℕ := if B.val ∈ s then 1 else 0
  let e := Fintype.equivFin π.parts
  let g (i : Fin (Fintype.card π.parts)) := f (e.symm i)
  have hWord :
      {z : ℕ → ℕ | ∀ B : π.parts, z (xiSingleFamilyBlockIndex π B) = f B} =
        {z : ℕ → ℕ | ∀ i : Fin (Fintype.card π.parts), z i.val = g i} := by
    ext z
    constructor
    · intro h i
      have h' := h (e.symm i)
      change z (e (e.symm i)).val = f (e.symm i) at h'
      simpa only [e.apply_symm_apply] using h'
    · intro h B
      have h' := h (e B)
      change z (e B).val = f (e.symm (e B)) at h'
      change z (e B).val = f B
      simpa only [e.symm_apply_apply] using h'
  have hEq := iidColourMeasure_cylinder p Fin.val Fin.val_injective g
  change (iidColourMeasure p {z | ∀ B : π.parts, z (xiSingleFamilyBlockIndex π B) = f B}).toReal = _
  rw [hWord, hEq, Fintype.prod_equiv e.symm (fun i => p (g i)) (fun B => p (f B))
    (fun _ => rfl), ENNReal.toReal_prod]
  unfold p f
  have hOne (B : π.parts) :
      ((singleFamilyRankedMass x).1 (if B.val ∈ s then 1 else 0)).toReal =
        if B.val ∈ s then (x : ℝ) else 1 - x := by
    by_cases h : B.val ∈ s
    · simp [h, ENNReal.toReal_ofReal, x.property.1]
    · simp [h, ENNReal.toReal_ofReal, sub_nonneg.mpr x.property.2]
  simp_rw [hOne]
  refine (Finset.prod_coe_sort π.parts
    (fun B : Finset α => if B ∈ s then (x : ℝ) else 1 - x)).trans ?_
  have hy : π.parts.filter (fun B => B ∈ s) = s := by
    ext B
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs h, h⟩⟩
  have hn : π.parts.filter (fun B => B ∉ s) = π.parts \ s := by
    ext B
    simp
  rw [Finset.prod_ite, hy, hn, prod_const, prod_const, card_sdiff_of_subset hs]

theorem xiPaintboxLaw_singleFamilyRankedMass_merge_toReal (x : unitInterval)
    {s : Finset (Finset α)} (hs : s ∈ mergeSets π) :
    (xiPaintboxLaw (singleFamilyRankedMass x) π {mergeBlocks π s}).toReal =
      (x : ℝ) ^ s.card * (1 - (x : ℝ)) ^ (π.parts.card - s.card) := by
  classical
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) MeasurableSet.of_discrete]
  refine (congrArg ENNReal.toReal (measure_congr ?_)).trans
    (singleFamily_word_mass π x (mem_mergeSets.mp hs).1)
  filter_upwards [ae_singleFamilyRankedMass_colour_le_one x] with z hz
  exact propext (xiCoagulate_eq_merge_singleFamily_iff π z hz hs)

theorem xiPaintboxLaw_singleFamilyRankedMass_toReal (x : unitInterval)
    (σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π) :
    (xiPaintboxLaw (singleFamilyRankedMass x) π {σ}).toReal =
      capturePartitionEntry π x σ := by
  classical
  by_cases h : ∃ s ∈ mergeSets π, mergeBlocks π s = σ
  · obtain ⟨s, hs, rfl⟩ := h
    rw [capturePartitionEntry_of_merge π _ hs]
    exact xiPaintboxLaw_singleFamilyRankedMass_merge_toReal π x hs
  · rw [capturePartitionEntry_eq_zero π _ σ (fun s hs he => h ⟨s, hs, he⟩)]
    rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) MeasurableSet.of_discrete]
    have hz : iidColourMeasure (singleFamilyRankedMass x).1 (xiCoagulate π ⁻¹' {σ}) = 0 := by
      have hAe : ∀ᵐ z ∂iidColourMeasure (singleFamilyRankedMass x).1, xiCoagulate π z ≠ σ := by
        filter_upwards [ae_singleFamilyRankedMass_colour_le_one x] with z hz he
        rcases xiCoagulate_eq_self_or_singleFamily_merge π z hz with hp | ⟨s, hs, hh⟩
        · exact hσ (he.symm.trans hp)
        · exact h ⟨s, hs, hh.symm.trans he⟩
      change iidColourMeasure (singleFamilyRankedMass x).1 {z | xiCoagulate π z = σ} = 0
      simpa only [not_not] using (ae_iff.mp hAe)
    rw [hz, ENNReal.toReal_zero]

end Rhone.Coalescent.ExchangeablePartition
