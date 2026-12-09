/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SfsMarkedSpectrum
public import Rhone.Coalescent.KingmanRestriction

/-! # Neutral block-count rewards under one-label deletion -/

@[expose] public section

namespace Rhone.Statistics

open Finset MeasureTheory Rhone.Coalescent Rhone.Combinatorics Rhone.MarkovChain

private theorem card_pullBlock_succAbove {n : ℕ} (x : Fin (n + 1))
    (B : Finset (Fin (n + 1))) : (pullBlock x.succAbove B).card = (B.erase x).card := by
  have h : (pullBlock x.succAbove B).image x.succAbove = B.erase x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨Fin.succAbove_ne _ _, mem_pullBlock.mp ha⟩
    · intro hy
      obtain ⟨hne, hb⟩ := mem_erase.mp hy
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
      exact mem_image.mpr ⟨a, mem_pullBlock.mpr hb, rfl⟩
  simpa only [card_image_of_injective _ x.succAbove_right_injective] using congrArg card h

private theorem sfsBlockCount_restrictAlong_as_sum {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (f : α → β) {i : ℕ} (hi : 0 < i)
    (π : Finpartition (univ : Finset β)) :
    (∑ B ∈ (restrictAlong f π).parts, if B.card = i then (1 : ℝ) else 0) =
      ∑ B ∈ π.parts, if (pullBlock f B).card = i then (1 : ℝ) else 0 := by
  classical
  rw [parts_restrictAlong, sum_image (fun _ ha _ hb h => pullBlock_injOn f π
    (mem_coe.mpr ha) (mem_coe.mpr hb) h), visibleParts, sum_filter]
  apply sum_congr rfl
  intro B _
  by_cases h : (pullBlock f B).Nonempty
  · simp [h]
  · have h0 : (pullBlock f B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    simp [h, h0, hi.ne]

private theorem sum_delete_label_block_indicator {n i : ℕ} (B : Finset (Fin (n + 1))) :
    (∑ x : Fin (n + 1), if (B.erase x).card = i then (1 : ℝ) else 0) =
      ((n + 1 - i : ℕ) : ℝ) * (if B.card = i then 1 else 0) +
      ((i + 1 : ℕ) : ℝ) * (if B.card = i + 1 then 1 else 0) := by
  classical
  have ht (x : Fin (n + 1)) :
      (if (B.erase x).card = i then (1 : ℝ) else 0) =
        if x ∈ B then (if B.card = i + 1 then 1 else 0)
        else (if B.card = i then 1 else 0) := by
    by_cases hx : x ∈ B
    · have hb := card_pos.mpr ⟨x, hx⟩
      rw [card_erase_of_mem hx, ite_eq_left hx]
      have he : B.card - 1 = i ↔ B.card = i + 1 := by omega
      simp only [he]
    · simp [hx]
  simp_rw [ht]
  have ha : (univ.filter fun x => x ∈ B) = B := by ext x; simp
  have hb : (univ.filter fun x => x ∉ B) = Bᶜ := by ext x; simp
  rw [sum_ite, ha, hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_compl,
    Fintype.card_fin]
  by_cases hi : B.card = i
  · simp [hi]
  · by_cases hi' : B.card = i + 1
    · simp [hi']
    · simp [hi, hi']

/-- Source: kingman1982, Thm. 3. -/
theorem sum_sfsBlockCount_delete_one {n i : ℕ} (hi : 0 < i)
    (π : Finpartition (univ : Finset (Fin (n + 1)))) :
    (∑ x : Fin (n + 1), sfsBlockCount n i (restrictAlong x.succAbove π)) =
      ((n + 1 - i : ℕ) : ℝ) * sfsBlockCount (n + 1) i π +
      ((i + 1 : ℕ) : ℝ) * sfsBlockCount (n + 1) (i + 1) π := by
  unfold sfsBlockCount
  simp_rw [sfsBlockCount_restrictAlong_as_sum _ hi, card_pullBlock_succAbove]
  rw [sum_comm]
  simp_rw [sum_delete_label_block_indicator]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

noncomputable def kingmanSfsSemigroupReward (n i : ℕ) (t : ℝ) : ℝ :=
  ∑ π, (partitionChain (Fin n)).semigroup t ⊥ π * sfsBlockCount n i π

private theorem sum_semigroup_sfsBlockCount_restrictAlong {n : ℕ} (x : Fin (n + 1))
    (i : ℕ) (t : ℝ) :
    ∑ π, (partitionChain (Fin (n + 1))).semigroup t ⊥ π *
      sfsBlockCount n i (restrictAlong x.succAbove π) = kingmanSfsSemigroupReward n i t := by
  classical
  let P := (partitionChain (Fin (n + 1))).semigroup t ⊥
  let f := restrictAlong x.succAbove
  let g := sfsBlockCount n i
  calc
    _ = ∑ σ, ∑ π with f π = σ, P π * g (f π) := (sum_fiberwise univ f _).symm
    _ = ∑ σ, (∑ π with f π = σ, P π) * g σ := by
      apply sum_congr rfl
      intro σ _
      rw [sum_mul]
      apply sum_congr rfl
      intro π hπ
      rw [(mem_filter.mp hπ).2]
    _ = _ := by
      unfold kingmanSfsSemigroupReward
      simp only [P, f, g, partitionChain_semigroup_restrictAlong,
        restrictAlong_bot x.succAbove_right_injective]

/-- Source: kingman1982, Thm. 3. -/
theorem kingmanSfsSemigroupReward_delete_one {n i : ℕ} (hi : 0 < i) (t : ℝ) :
    ((n + 1 : ℕ) : ℝ) * kingmanSfsSemigroupReward n i t =
      ((n + 1 - i : ℕ) : ℝ) * kingmanSfsSemigroupReward (n + 1) i t +
      ((i + 1 : ℕ) : ℝ) * kingmanSfsSemigroupReward (n + 1) (i + 1) t := by
  calc
    _ = ∑ x : Fin (n + 1), kingmanSfsSemigroupReward n i t := by
      simp [nsmul_eq_mul]
    _ = ∑ x : Fin (n + 1), ∑ π, (partitionChain (Fin (n + 1))).semigroup t ⊥ π *
        sfsBlockCount n i (restrictAlong x.succAbove π) := by
      exact sum_congr rfl fun x _ => (sum_semigroup_sfsBlockCount_restrictAlong x i t).symm
    _ = ∑ π, (partitionChain (Fin (n + 1))).semigroup t ⊥ π *
        ∑ x : Fin (n + 1), sfsBlockCount n i (restrictAlong x.succAbove π) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [sum_sfsBlockCount_delete_one hi, mul_add, sum_add_distrib, kingmanSfsSemigroupReward]
      congr 1 <;> rw [mul_sum] <;> apply sum_congr rfl <;> intros <;> ring

/-- Source: kingman1982, Thm. 3. -/
theorem integral_kingmanSfsSemigroupReward_delete_one {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (τ : T → ℝ) {n i : ℕ} (hi : 0 < i)
    (h₁ : Integrable (fun x => kingmanSfsSemigroupReward (n + 1) i (τ x)) μ)
    (h₂ : Integrable (fun x => kingmanSfsSemigroupReward (n + 1) (i + 1) (τ x)) μ) :
    ((n + 1 : ℕ) : ℝ) * (∫ x, kingmanSfsSemigroupReward n i (τ x) ∂μ) =
      ((n + 1 - i : ℕ) : ℝ) * (∫ x, kingmanSfsSemigroupReward (n + 1) i (τ x) ∂μ) +
      ((i + 1 : ℕ) : ℝ) * (∫ x, kingmanSfsSemigroupReward (n + 1) (i + 1) (τ x) ∂μ) := by
  rw [← integral_const_mul]
  simp_rw [kingmanSfsSemigroupReward_delete_one hi]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul]

end Rhone.Statistics
