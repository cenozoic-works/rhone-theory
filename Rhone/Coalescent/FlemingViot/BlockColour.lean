/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaRestriction
public import Rhone.Analysis.HausdorffMoment
public import Mathlib.Basic.NNReal.Defs

/-! # Mixed colour weights of a finite ancestral partition -/

@[expose] public section

open Finset MeasureTheory
open scoped fwdDiff NNReal ENNReal

namespace Rhone.Coalescent

variable {α : Type*} [Fintype α] [DecidableEq α]

def colourBlocks (π : Finpartition (univ : Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  A.image π.part

noncomputable def blockColourWeight (π : Finpartition (univ : Finset α))
    (x : ℝ) (A B : Finset α) : ℝ :=
  if Disjoint (colourBlocks π A) (colourBlocks π B) then
    x ^ (colourBlocks π A).card * (1 - x) ^ (colourBlocks π B).card else 0

theorem blockColourWeight_nonneg (π : Finpartition (univ : Finset α))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (A B : Finset α) :
    0 ≤ blockColourWeight π x A B := by
  unfold blockColourWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  · exact le_rfl

@[simp] theorem blockColourWeight_empty_right (π : Finpartition (univ : Finset α))
    (x : ℝ) (A : Finset α) :
    blockColourWeight π x A ∅ = x ^ (colourBlocks π A).card := by
  simp [blockColourWeight, colourBlocks]

theorem blockColourWeight_split (π : Finpartition (univ : Finset α))
    (x : ℝ) (A B : Finset α) (i : α) :
    blockColourWeight π x (insert i A) B + blockColourWeight π x A (insert i B) =
      blockColourWeight π x A B := by
  let a := colourBlocks π A
  let b := colourBlocks π B
  let s := π.part i
  simp only [blockColourWeight, colourBlocks, image_insert]
  change (if Disjoint (insert s a) b then x ^ (insert s a).card * (1 - x) ^ b.card else 0) +
    (if Disjoint a (insert s b) then x ^ a.card * (1 - x) ^ (insert s b).card else 0) =
      if Disjoint a b then x ^ a.card * (1 - x) ^ b.card else 0
  by_cases hd : Disjoint a b
  · by_cases ha : s ∈ a
    · simp [disjoint_insert_right, hd, ha, insert_eq_of_mem ha]
    · by_cases hb : s ∈ b
      · simp [disjoint_insert_left, hd, hb, insert_eq_of_mem hb]
      · simp only [disjoint_insert_left, disjoint_insert_right, hd, ha, hb, not_false_eq_true,
          and_self, ite_true, card_insert_of_notMem ha, card_insert_of_notMem hb, pow_succ]
        ring
  · simp [disjoint_insert_left, disjoint_insert_right, hd]

theorem sum_blockColourWeight_eq_fwdDiff (x : ℝ)
    (weight : Finpartition (univ : Finset α) → ℝ) (m : ℕ → ℝ)
    (h : ∀ A : Finset α, (∑ π, weight π * blockColourWeight π x A ∅) = m A.card)
    (A B : Finset α) (hAB : Disjoint A B) :
    (∑ π, weight π * blockColourWeight π x A B) =
      (-1 : ℝ) ^ B.card * (Δ_[1]^[B.card] m) A.card := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty => simpa using h A
  | @insert i B hi ih =>
    obtain ⟨hiA, hAB⟩ := disjoint_insert_right.mp hAB
    have hAB' := disjoint_insert_left.mpr ⟨hi, hAB⟩
    have hs :
        (∑ π, weight π * blockColourWeight π x (insert i A) B) +
          (∑ π, weight π * blockColourWeight π x A (insert i B)) =
            ∑ π, weight π * blockColourWeight π x A B := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun π _ => by rw [← mul_add, blockColourWeight_split]
    have hsub :
        (∑ π, weight π * blockColourWeight π x A (insert i B)) =
          (∑ π, weight π * blockColourWeight π x A B) -
            (∑ π, weight π * blockColourWeight π x (insert i A) B) := by
      linarith only [hs]
    rw [hsub, ih A hAB, ih (insert i A) hAB',
      card_insert_of_notMem hiA, card_insert_of_notMem hi, Function.iterate_succ_apply']
    simp only [fwdDiff]
    ring

theorem card_colourBlocks_eq_card_restrictAlong (π : Finpartition (univ : Finset α))
    (A : Finset α) {k : ℕ} (e : A ≃ Fin k) :
    (colourBlocks π A).card =
      (restrictAlong (fun i => (e.symm i : α)) π).parts.card := by
  let f : Fin k → α := fun i => e.symm i
  have he : colourBlocks π A = visibleParts f π := by
    ext B
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      simpa only [f, Equiv.symm_apply_apply] using part_mem_visibleParts f π (e ⟨a, ha⟩)
    · intro h
      obtain ⟨i, rfl⟩ := exists_part_eq_of_mem_visibleParts h
      exact mem_image_of_mem π.part (e.symm i).property
  rw [he, parts_restrictAlong, card_image_of_injOn (pullBlock_injOn f π)]

open Rhone.MarkovChain

noncomputable def lambdaFVMoment (Λ : Measure ℝ) (t : ℝ≥0) (x : ℝ) (n : ℕ) : ℝ :=
  ∫ π : Finpartition (univ : Finset (Fin n)), x ^ π.parts.card
    ∂((lambdaPartitionChain (Fin n) Λ).semigroupChain t t.coe_nonneg).kernel ⊥

theorem sum_lambdaBlockColourWeight_empty_right {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) (x : ℝ) (A : Finset α) :
    (∑ π, (((lambdaPartitionChain α Λ).semigroupChain t t.coe_nonneg).kernel ⊥).real {π}
      * blockColourWeight π x A ∅) = lambdaFVMoment Λ t x A.card := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let f : Fin A.card → α := fun i => e.symm i
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hmap := map_lambdaPartitionChain_law_restrictAlong hΛ f t.coe_nonneg ⊥
  rw [restrictAlong_bot hf] at hmap
  unfold lambdaFVMoment
  rw [← hmap, integral_map (Measurable.of_discrete (f := restrictAlong f)).aemeasurable
    (Measurable.of_discrete (f := fun π : Finpartition (univ : Finset (Fin A.card)) =>
      x ^ π.parts.card)).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro π _
  simp only [blockColourWeight_empty_right, card_colourBlocks_eq_card_restrictAlong π A e,
    smul_eq_mul, f]

theorem lambdaFVMoment_signed_fwdDiff_nonneg {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (j n : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * (Δ_[1]^[j] (lambdaFVMoment Λ t x)) n := by
  let A : Finset (Fin (n + j)) := univ.map (Fin.castLEEmb (Nat.le_add_right n j))
  let B : Finset (Fin (n + j)) := univ \ A
  have ha : A.card = n := by simp [A]
  have hb : B.card = j := by
    rw [show B = univ \ A by rfl, card_sdiff_of_subset (subset_univ A),
      card_univ, Fintype.card_fin, ha]
    omega
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hiB
    exact (mem_sdiff.mp hiB).2 hi
  let weight (π : Finpartition (univ : Finset (Fin (n + j)))) : ℝ :=
    (((lambdaPartitionChain (Fin (n + j)) Λ).semigroupChain t t.coe_nonneg).kernel ⊥).real {π}
  have h := sum_blockColourWeight_eq_fwdDiff x weight (lambdaFVMoment Λ t x)
    (sum_lambdaBlockColourWeight_empty_right hΛ t x) A B hAB
  rw [ha, hb] at h
  rw [← h]
  exact sum_nonneg fun π _ => mul_nonneg measureReal_nonneg (blockColourWeight_nonneg π hx A B)

theorem existsUnique_lambdaFVMoment_measure {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, lambdaFVMoment Λ t x n = ∫ y, y ^ n ∂μ :=
  Rhone.Analysis.HausdorffMoment.hausdorff_moment_existsUnique _
    (lambdaFVMoment_signed_fwdDiff_nonneg hΛ t hx)

@[simp] theorem lambdaFVMoment_zero (Λ : Measure ℝ) (t : ℝ≥0) (x : ℝ) :
    lambdaFVMoment Λ t x 0 = 1 := by
  have h (π : Finpartition (univ : Finset (Fin 0))) : x ^ π.parts.card = 1 := by
    have hcard : π.parts.card = 0 :=
      Nat.eq_zero_of_le_zero (by simp)
    rw [hcard, pow_zero]
  unfold lambdaFVMoment
  simp_rw [h]
  simp

theorem existsUnique_lambdaFVMoment_probability {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, lambdaFVMoment Λ t x n = ∫ y, y ^ n ∂μ := by
  obtain ⟨μ, hμ, hu⟩ := existsUnique_lambdaFVMoment_measure hΛ t hx
  let _ := hμ.1
  have hp : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    simpa [eq_comm] using hμ.2.2 0
  refine ⟨μ, ⟨hp, hμ.2⟩, ?_⟩
  intro ν hν
  let _ := hν.1
  exact hu ν ⟨inferInstance, hν.2⟩

end Rhone.Coalescent
