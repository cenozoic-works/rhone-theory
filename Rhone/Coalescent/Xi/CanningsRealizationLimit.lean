/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CanningsRealization

/-! # Pair-normalized realization of the finite Xi generator limits -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter Topology MeasureTheory Rhone.MarkovChain Rhone.Combinatorics
open Rhone.Coalescent.MohleSagitov

noncomputable section

private theorem top_part_fin_two (i : Fin 2) : (⊤ : SamplePartition 2).part i = univ :=
  mem_singleton.mp (Finpartition.parts_top_subset _
    ((⊤ : SamplePartition 2).part_mem.mpr (mem_univ i)))

private theorem eq_top_iff_fin_two (π : SamplePartition 2) :
    π = ⊤ ↔ (1 : Fin 2) ∈ π.part 0 := by
  constructor
  · rintro rfl
    simp [top_part_fin_two]
  · intro h
    apply finpartition_eq_of_mem_part_iff
    intro a b
    rw [top_part_fin_two]
    simp only [mem_univ, iff_true]
    fin_cases a <;> fin_cases b
    · exact π.mem_part (mem_univ _)
    · exact h
    · rw [mem_part_iff_part_eq] at h ⊢
      exact h.symm
    · exact π.mem_part (mem_univ _)

private theorem kerPartition_fin_two_top_iff {X : Type*} [DecidableEq X] (f : Fin 2 → X) :
    kerPartition f = ⊤ ↔ f 0 = f 1 := by
  rw [eq_top_iff_fin_two, mem_part_kerPartition]

private theorem ancestralMatrix_two_pairCoalProb {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) :
    M.ancestralMatrix (Fin 2) ⊥ ⊤ = M.pairCoalProb := by
  classical
  let π : SamplePartition 2 := ⊥
  let x : Fin 2 ↪ {B // B ∈ π.parts} := (discreteBlockEquiv (Fin 2)).toEmbedding
  have hcard : Fintype.card {B // B ∈ π.parts} = 2 :=
    (Fintype.card_congr (discreteBlockEquiv (Fin 2))).symm.trans (Fintype.card_fin 2)
  have hparts : π.parts.card = 2 := by simpa only [Fintype.card_coe] using hcard
  have hcount (ω : Ω) :
      (univ.filter fun e => M.parentPartition ω π e = ⊤).card = M.pairCount ω := by
    have heq :
        (univ.filter fun e => M.parentPartition ω π e = ⊤) =
          (univ.filter fun e : {B // B ∈ π.parts} ↪ M.Child ω =>
            ∀ y, (e (x y)).1 = (e (x 0)).1) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, CanningsModel.parentPartition,
        kerPartition_fin_two_top_iff, Fin.forall_fin_two, x,
        Equiv.toEmbedding_apply, discreteBlockEquiv_apply]
      exact eq_comm
    rw [heq]
    have h := card_filter_sameParent (M.ν ω) x (0 : Fin 2)
    simp only [Fintype.card_fin, hcard, Nat.sub_self, Nat.descFactorial_zero, mul_one] at h
    unfold CanningsModel.pairCount
    convert h using 1
    congr 1
    ext e
    simp
  rw [M.pairCoalProb_eq_sum]
  change (∑ ω, M.w ω * ((univ.filter fun e =>
    M.parentPartition ω π e = ⊤).card : ℝ) / (N.descFactorial π.parts.card : ℝ)) = _
  simp only [hcount, hparts, mul_div_assoc]

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiPaintboxQ_two_pair (p : RankedMass) :
    xiPaintboxQ p (⊥ : SamplePartition 2) ⊤ = 1 := by
  let π : SamplePartition 2 := ⊥
  have hne : (⊤ : SamplePartition 2) ≠ π := by
    intro h
    have hmem : (1 : Fin 2) ∈ (⊤ : SamplePartition 2).part 0 := by
      rw [top_part_fin_two]
      exact mem_univ _
    rw [h] at hmem
    change (1 : Fin 2) ∈ (⊥ : SamplePartition 2).part 0 at hmem
    simp [part_bot] at hmem
  by_cases hp : paintboxCollisionMass p = 0
  · let a := blockOf π 0
    let b := blockOf π 1
    have hab : a ≠ b :=
      fun h => (by decide : (0 : Fin 2) ≠ 1) ((discreteBlockEquiv (Fin 2)).injective h)
    have htop : mergeBlocks π {a.1, b.1} = ⊤ := by
      rw [eq_top_iff_fin_two, mem_part_mergeBlocks (pair_subset_parts a b) (by simp)]
      exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    have hm := mergeBlocks_pair_mem_merges hab
    rw [htop] at hm
    change xiPaintboxQ p π ⊤ = 1
    rw [xiPaintboxQ, ite_eq_left hp, partitionChain_Q, partitionQ, ite_eq_left hm,
      ite_eq_right hne, sub_zero]
  · let i := (xiBlockIndex π (0 : Fin 2)).val
    let j := (xiBlockIndex π (1 : Fin 2)).val
    have hij : i ≠ j := by
      intro he
      have he' := (xiBlockIndex_eq_iff π (0 : Fin 2) 1).mp (Fin.ext he)
      simp [π, part_bot] at he'
    have hpre : (xiCoagulate π) ⁻¹' ({⊤} : Set (SamplePartition 2)) =
        {z | z i = z j ∧ 1 ≤ z i} := by
      ext z
      rw [Set.mem_preimage, Set.mem_singleton_iff, eq_top_iff_fin_two, xiCoagulate_mem_part_iff,
        xiColourTag_eq_iff]
      simp only [show xiBlockIndex π (0 : Fin 2) ≠ xiBlockIndex π 1 from
        fun h => hij (congrArg Fin.val h), false_or]
      rfl
    have hprob : xiPaintboxLaw p π {⊤} = paintboxCollisionMass p := by
      rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) (measurableSet_singleton _),
        hpre, iidColourMeasure_pair_collision p i j hij]
    change xiPaintboxQ p π ⊤ = 1
    rw [xiPaintboxQ, ite_eq_right hp, ite_eq_right hne, sub_zero, hprob]
    exact div_self (ENNReal.toReal_ne_zero.mpr
      ⟨hp, ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)⟩)

/-- Source: schweinsberg2000, eq. (12), p. 5, Prop. 7, pp. 23--25. -/
theorem xiCanningsModelAtClock_pairCoalProb (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (d : ℝ) {N : ℕ} (hd : 0 ≤ d)
    (hcap : d * (xiPartitionChain Ξ).rate (⊥ : SamplePartition N) ≤ 1) (hN : 2 ≤ N) :
    (xiCanningsModelAtClock Ξ d N hd hcap).pairCoalProb = d * Ξ.real Set.univ := by
  rw [← ancestralMatrix_two_pairCoalProb, xiCanningsModelAtClock_ancestralMatrix Ξ d hd hcap hN,
    xiStep]
  have hne : (⊥ : SamplePartition 2) ≠ ⊤ := by
    rw [ne_eq, eq_top_iff_fin_two]
    simp [part_bot]
  have hQ : (xiPartitionChain (α := Fin 2) Ξ).Q ⊥ ⊤ = Ξ.real Set.univ := by
    change ∫ p, xiPaintboxQ p (⊥ : SamplePartition 2) ⊤ ∂Ξ = _
    simp [xiPaintboxQ_two_pair]
  simp [hne, hQ]

/-- Source: schweinsberg2000, eq. (12), p. 5, Prop. 7, pp. 23--25. -/
theorem xiCanningsModel_pairCoalProb (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ]
    {N : ℕ} (hN : 2 ≤ N) :
    (xiCanningsModel Ξ N).pairCoalProb = finiteXiClock N := by
  rw [xiCanningsModel, xiCanningsModelAtClock_pairCoalProb Ξ _ _ _ hN, probReal_univ, mul_one]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModel_pairClock_tendsto_zero (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ] :
    Tendsto (fun N => (xiCanningsModel Ξ N).pairCoalProb) atTop (𝓝 0) := by
  have ht₀ : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ht := (ht₀.comp (tendsto_add_atTop_nat 1)).pow 2
  have hc : Tendsto finiteXiClock atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1) ^ 2) atTop (𝓝 0)
    simpa [Function.comp_def, Nat.cast_add, one_div, inv_pow] using ht
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (xiCanningsModel_pairCoalProb Ξ hN).symm

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiCanningsModel_generator_limit (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ]
    (n : ℕ) :
    Tendsto (fun N => fun π σ : SamplePartition n =>
      ((xiCanningsModel Ξ N).ancestralMatrix (Fin n) π σ - (if π = σ then 1 else 0)) /
        (xiCanningsModel Ξ N).pairCoalProb)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop n] with N hN hn
  funext π σ
  rw [xiCanningsModel_pairCoalProb Ξ hN, xiCanningsModel_ancestralMatrix Ξ hn, xiStep]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (finiteXiClock_pos N).ne']

end

end Rhone.Coalescent.ExchangeablePartition
