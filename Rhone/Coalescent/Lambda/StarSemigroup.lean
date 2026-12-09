/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.StarCoalescent
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.KingmanRestriction
public import Rhone.MarkovChain.Semigroup
public import Rhone.MarkovChain.Trajectory

/-! # The finite transition semigroup of the star coalescent -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory MarkovChain
open scoped ExchangeablePartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem finpartition_eq_top_of_card_parts_le_one
    (π : Finpartition (univ : Finset α)) (hπ : π.parts.card ≤ 1) : π = ⊤ := by
  apply le_antisymm le_top
  intro B hB
  have hBu : B = univ := mem_singleton.mp ((Finpartition.parts_top_subset _) hB)
  subst B
  have hne : π.parts.Nonempty := by
    by_contra h
    have hp : π.parts = ∅ := not_nonempty_iff_eq_empty.mp h
    have hu : (univ : Finset α) = ∅ := by simpa [hp] using π.sup_parts.symm
    exact (⊤ : Finpartition (univ : Finset α)).ne_bot hB hu
  obtain ⟨C, hC⟩ := hne
  have hp : π.parts = {C} := eq_singleton_iff_unique_mem.mpr
    ⟨hC, fun D hD => (card_le_one.mp hπ) D hD C hC⟩
  have hCu : C = univ := by simpa [hp] using π.sup_parts
  exact ⟨C, hC, hCu.ge⟩

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem mergeBlocks_all_parts (π : Finpartition (univ : Finset α)) :
    mergeBlocks π π.parts = ⊤ := by
  by_cases hne : π.parts.Nonempty
  · apply le_antisymm le_top
    intro B hB
    have hBu : B = univ := mem_singleton.mp ((Finpartition.parts_top_subset _) hB)
    subst B
    refine ⟨univ, ?_, le_rfl⟩
    rw [parts_mergeBlocks (Subset.refl _) hne, π.sup_parts]
    simp
  · have hp : π.parts = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [mergeBlocks, dite_eq_right (by simp [hp])]
    exact finpartition_eq_top_of_card_parts_le_one π (by simp [hp])

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66; berestycki2009, sec. 3.1.4, 4, pp.
72–73. -/
theorem sum_mergeSets_dirac_one (π : Finpartition (univ : Finset α))
    (f : Finset (Finset α) → ℝ) :
    ∑ s ∈ mergeSets π, f s * lambdaRate (Measure.dirac 1) π.parts.card s.card =
      if 2 ≤ π.parts.card then f π.parts else 0 := by
  have he : ∀ s ∈ mergeSets π,
      f s * lambdaRate (Measure.dirac 1) π.parts.card s.card =
        if s = π.parts then f π.parts else 0 := by
    intro s hs
    have hsub := (mem_mergeSets.mp hs).1
    rw [lambdaRate_dirac_one_of_le (card_le_card hsub)]
    by_cases h : s = π.parts
    · simp [h]
    · have hc : s.card ≠ π.parts.card := fun hc =>
        h (eq_of_subset_of_card_le hsub hc.ge)
      simp [h, hc]
  rw [sum_congr rfl he]
  simp [mem_mergeSets]

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66; berestycki2009, sec. 3.1.4, 4, pp.
72–73. -/
theorem lambdaPartitionQ_dirac_one (π σ : Finpartition (univ : Finset α)) :
    lambdaPartitionQ (Measure.dirac 1) π σ =
      (if σ = ⊤ then 1 else 0) - (if π = σ then 1 else 0) := by
  have h1 := sum_mergeSets_dirac_one π
    (fun s => if mergeBlocks π s = σ then (1 : ℝ) else 0)
  have h2 := sum_mergeSets_dirac_one π (fun _ => (1 : ℝ))
  simp only [ite_mul, one_mul, zero_mul, mergeBlocks_all_parts] at h1
  simp only [one_mul] at h2
  unfold lambdaPartitionQ lambdaPartitionRate
  rw [h1, h2]
  by_cases hb : 2 ≤ π.parts.card
  · simp [hb, eq_comm]
  · have hp : π = ⊤ := finpartition_eq_top_of_card_parts_le_one π (by omega)
    subst π
    simp [hb, eq_comm]

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66; berestycki2009, sec. 3.1.4, 4, pp.
72–73. -/
theorem lambdaPartitionChain_dirac_one_semigroup (t : ℝ)
    (π σ : Finpartition (univ : Finset α)) :
    (lambdaPartitionChain α (Measure.dirac 1)).semigroup t π σ =
      Real.exp (-t) * (if π = σ then 1 else 0) +
        (1 - Real.exp (-t)) * (if σ = ⊤ then 1 else 0) := by
  let R := lambdaPartitionChain α (Measure.dirac 1)
  let c : ℝ := if σ = ⊤ then 1 else 0
  have hm (s : ℝ) : (R.semigroup s * R.Q) π σ = c - R.semigroup s π σ := by
    change (∑ τ, R.semigroup s π τ * lambdaPartitionQ (Measure.dirac 1) τ σ) = _
    simp_rw [lambdaPartitionQ_dirac_one, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, R.semigroup_row_sum]
    simp [c, mul_ite]
  have hd (s : ℝ) :
      HasDerivAt (fun u => Real.exp u * (R.semigroup u π σ - c)) 0 s := by
    convert (Real.hasDerivAt_exp s).mul ((R.hasDerivAt_semigroup s π σ).sub_const c) using 1
    rw [hm]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hv : Real.exp t * (R.semigroup t π σ - c) = (if π = σ then 1 else 0) - c := by
    simpa only [Real.exp_zero, R.semigroup_zero, Matrix.one_apply, one_mul] using hconst
  have hdiv : R.semigroup t π σ - c =
      ((if π = σ then 1 else 0) - c) / Real.exp t := by
    apply (eq_div_iff (Real.exp_ne_zero _)).mpr
    simpa only [mul_comm] using hv
  rw [Real.exp_neg]
  change R.semigroup t π σ =
    (Real.exp t)⁻¹ * (if π = σ then 1 else 0) + (1 - (Real.exp t)⁻¹) * c
  calc
    R.semigroup t π σ = (R.semigroup t π σ - c) + c := by ring
    _ = _ := by rw [hdiv]; simp only [div_eq_mul_inv]; ring

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
noncomputable def starFinitePartition (π : Finpartition (univ : Finset α))
    (clock time : ℝ) : Finpartition (univ : Finset α) :=
  if clock ≤ time then ⊤ else π

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance starFiniteStateMeasurableSpace :
    MeasurableSpace (Finpartition (univ : Finset α)) := ⊤

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance starFiniteStateDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (Finpartition (univ : Finset α)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem measurable_starFinitePartition (π : Finpartition (univ : Finset α)) (time : ℝ) :
    Measurable (fun clock => starFinitePartition π clock time) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
noncomputable def starFinitePartitionLaw (π : Finpartition (univ : Finset α)) (time : ℝ) :
    Measure (Finpartition (univ : Finset α)) :=
  (ProbabilityTheory.expMeasure 1).map (fun clock => starFinitePartition π clock time)

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartitionLaw_isProbabilityMeasure
    (π : Finpartition (univ : Finset α)) (time : ℝ) :
    IsProbabilityMeasure (starFinitePartitionLaw π time) := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  exact ⟨by rw [starFinitePartitionLaw, Measure.map_apply
    (measurable_starFinitePartition π time) MeasurableSet.univ]; simp⟩

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66; berestycki2009, sec. 3.1.4, 4, pp.
72–73. -/
theorem starFinitePartitionLaw_eq_kernel (π : Finpartition (univ : Finset α))
    (time : ℝ) (ht : 0 ≤ time) :
    starFinitePartitionLaw π time =
      ((lambdaPartitionChain α (Measure.dirac 1)).semigroupChain time ht).kernel π := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have hIic : ProbabilityTheory.expMeasure 1 (Set.Iic time) =
      ENNReal.ofReal (1 - Real.exp (-time)) := by
    rw [← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq (by norm_num)]
    simp [ht]
  have hIoi : ProbabilityTheory.expMeasure 1 (Set.Ioi time) =
      ENNReal.ofReal (Real.exp (-time)) := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (by finiteness), measure_univ, hIic]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))]
    congr 1
    ring
  apply Measure.ext_of_singleton
  intro σ
  rw [starFinitePartitionLaw,
    Measure.map_apply (measurable_starFinitePartition π time) (measurableSet_singleton σ),
    FinChain.kernel_apply_singleton]
  change ProbabilityTheory.expMeasure 1 _ =
    ENNReal.ofReal ((lambdaPartitionChain α (Measure.dirac 1)).semigroup time π σ)
  rw [lambdaPartitionChain_dirac_one_semigroup]
  by_cases hσ : σ = ⊤
  · subst σ
    by_cases hπ : π = ⊤
    · subst π
      simp [starFinitePartition]
    · have heq : (fun clock => starFinitePartition π clock time) ⁻¹' {⊤} = Set.Iic time := by
        ext clock
        by_cases hc : clock ≤ time <;> simp [starFinitePartition, hc, hπ]
      rw [heq, hIic]
      simp [hπ]
  · by_cases hπ : π = σ
    · subst σ
      have heq : (fun clock => starFinitePartition π clock time) ⁻¹' {π} = Set.Ioi time := by
        ext clock
        by_cases hc : clock ≤ time
        · simp [starFinitePartition, hc, hσ, eq_comm, not_lt.mpr hc]
        · simp [starFinitePartition, hc, lt_of_not_ge hc]
      rw [heq, hIoi]
      simp [hσ]
    · have heq : (fun clock => starFinitePartition π clock time) ⁻¹' {σ} = ∅ := by
        ext clock
        by_cases hc : clock ≤ time <;> simp [starFinitePartition, hc, hσ, hπ, eq_comm]
      rw [heq]
      simp [hσ, hπ]

/-- Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starFinitePartition_mem_part (clock time : ℝ) (a b : α) :
    b ∈ (starFinitePartition (⊥ : Finpartition (univ : Finset α)) clock time).part a ↔
      clock ≤ time ∨ a = b := by
  by_cases hc : clock ≤ time
  · have hp : (⊤ : Finpartition (univ : Finset α)).part a = univ :=
      mem_singleton.mp ((Finpartition.parts_top_subset _)
        ((⊤ : Finpartition (univ : Finset α)).part_mem.mpr (mem_univ a)))
    simp [starFinitePartition, hc, hp]
  · simp [starFinitePartition, hc, part_bot, eq_comm]

open scoped Classical in
/-- Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem ofSetoid_restrict_starPartition (n : ℕ) (clock time : ℝ) :
    Finpartition.ofSetoid (ExchangeablePartition.restrictInf n (starPartition clock time)) =
      starFinitePartition (⊥ : Finpartition (univ : Finset (Fin n))) clock time := by
  apply eq_of_part_eq
  intro a
  ext b
  rw [Finpartition.mem_part_ofSetoid_iff_rel, starFinitePartition_mem_part]
  change (starPartition clock time).r (a : ℕ) (b : ℕ) ↔ clock ≤ time ∨ a = b
  by_cases hc : clock ≤ time
  · have hs : starPartition clock time = ⊤ := ite_eq_left hc
    rw [hs]
    exact iff_of_true trivial (Or.inl hc)
  · have hs : starPartition clock time = ⊥ := ite_eq_right hc
    rw [hs]
    change (a : ℕ) = (b : ℕ) ↔ clock ≤ time ∨ a = b
    simp only [hc, false_or, Fin.val_injective.eq_iff]

open scoped Classical in
/-- Source: berestycki2009, sec. 1.1, Definition 1.1; berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem starPartitionLaw_finiteMarginal (n : ℕ) (time : ℝ) (ht : 0 ≤ time) :
    (starPartitionLaw time).map
        (fun R => Finpartition.ofSetoid (ExchangeablePartition.restrictInf n R)) =
      ((lambdaPartitionChain (Fin n) (Measure.dirac 1)).semigroupChain time ht).kernel ⊥ := by
  have hf : Measurable
      (fun R => Finpartition.ofSetoid (ExchangeablePartition.restrictInf n R)) := by
    have hf0 : Measurable (fun S : Setoid (Fin n) => Finpartition.ofSetoid S) :=
      Measurable.of_discrete
    exact hf0.comp (ExchangeablePartition.measurable_restrictInf n)
  rw [starPartitionLaw, Measure.map_map hf (measurable_starPartition time)]
  have heq : (fun R => Finpartition.ofSetoid (ExchangeablePartition.restrictInf n R)) ∘
      (fun clock => starPartition clock time) =
      (fun clock => starFinitePartition (⊥ : Finpartition (univ : Finset (Fin n))) clock time) :=
    funext fun clock => ofSetoid_restrict_starPartition n clock time
  rw [heq]
  exact starFinitePartitionLaw_eq_kernel ⊥ time ht

end Rhone.Coalescent
