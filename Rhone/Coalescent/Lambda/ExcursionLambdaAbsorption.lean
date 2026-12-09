/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.FounderCapture
public import Rhone.Coalescent.Lambda.InfiniteLambdaCoarsening
public import Rhone.Coalescent.Lambda.ExcursionLambdaRates
public import Rhone.MarkovChain.JumpProcesses.CoarseningAbsorption

/-! # Almost-sure sample absorption for the excursion Lambda law -/

@[expose] public section

namespace Rhone.Coalescent

open Filter MeasureTheory Finset Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal

theorem wordCaptureFraction_pos {φ : ℝ} (hφ : 0 < φ) (v : ExcursionWord) :
    0 < wordCaptureFraction φ v := by
  let f (i : Fin v.length) : ℝ := (1 + ((v.2 i).val : ℝ) * φ)⁻¹
  have hi (i : Fin v.length) : 0 ≤ f i := by
    dsimp [f]
    positivity
  have hs (i : Fin v.length) : f i < 1 := by
    have hpos : 0 < ((v.2 i).val : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (v.2 i).property
    dsimp [f]
    rw [← one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith [mul_pos hpos hφ])
  have hz : 0 < v.length := Nat.succ_pos _
  let i : Fin v.length := ⟨0, hz⟩
  unfold wordCaptureFraction
  have hp : (∏ j : Fin v.length, f j) < 1 := by
    rw [← mul_prod_erase univ f (mem_univ i)]
    exact (mul_le_of_le_one_right (hi i)
      (prod_le_one₀ (fun j _ => hi j) fun j _ => (hs j).le)).trans_lt (hs i)
  exact sub_pos.mpr hp

theorem lambdaRate_excursionLambda_founder_self_pos (η : ℝ≥0)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r) {b : ℕ} (hb : 2 ≤ b) :
    0 < lambdaRate (excursionLambda η (founderCaptureLaw φ r hφ hr)) b b := by
  rw [lambdaRate_excursionLambda_of_ae_mem η _ (founderCaptureLaw_ae_mem_Icc φ r hφ hr) hb]
  simp only [Nat.sub_self, pow_zero, mul_one]
  have hl : 0 ≤ (if b = 2 then (η : ℝ) else 0) := by split <;> positivity
  apply add_pos_of_nonneg_of_pos hl
  let μ := founderCaptureLaw φ r hφ hr
  have hm (x : ℝ) : 0 ≤ x → x ≤ 1 → ‖x ^ b‖ ≤ 1 := by
    intro hx hy
    rw [Real.norm_of_nonneg (pow_nonneg hx _)]
    exact pow_le_one₀ hx hy
  have hi : Integrable (fun x : ℝ => x ^ b) μ :=
    Integrable.of_bound (by fun_prop) 1
      ((founderCaptureLaw_ae_mem_Icc φ r hφ hr).mono fun _ hx => hm _ hx.1 hx.2)
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    apply (ae_map_iff (measurable_of_countable (wordCaptureFraction φ)).aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mpr
    exact Eventually.of_forall (wordCaptureFraction_pos hφ)
  apply (integral_pos_iff_support_of_nonneg_ae
    (hpos.mono fun _ hx => (pow_pos hx b).le) hi).mpr
  have hu : ∀ᵐ x ∂μ, x ∈ Function.support (fun y : ℝ => y ^ b) :=
    hpos.mono fun _ hx => (pow_pos hx b).ne'
  have he : Function.support (fun x : ℝ => x ^ b) =ᵐ[μ] Set.univ := ae_eq_univ.mpr hu
  exact (measure_congr he).symm ▸ (by simp : 0 < μ Set.univ)

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem excursionLambda_founder_rate_pos_of_ne_top (η : ℝ≥0)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r) {π : Parts} (hπ : π ≠ ⊤) :
    0 < (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))).rate π := by
  classical
  have hb : 2 ≤ π.parts.card := by
    by_contra! h
    have he : π.parts.card = 0 ∨ π.parts.card = 1 := by omega
    apply hπ
    rcases he with he | he
    · have hem := card_eq_zero.mp he
      have ha := π.parts_eq_empty_iff.mp hem
      exact Finpartition.ext (hem.trans ((⊤ : Parts).parts_eq_empty_iff.mpr ha).symm)
    · obtain ⟨B, hB⟩ := card_eq_one.mp he
      have hu : B = univ := by
        simpa [hB] using π.sup_parts
      apply le_antisymm le_top
      intro C hC
      exact ⟨B, hB.symm ▸ mem_singleton_self B,
        (mem_singleton.mp (Finpartition.parts_top_subset (univ : Finset α) hC)).le.trans hu.ge⟩
  let Λ := excursionLambda η (founderCaptureLaw φ r hφ hr)
  change 0 < -(lambdaPartitionQ Λ π π)
  have he : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ π := by
    intro s hs he
    obtain ⟨hsub, hc⟩ := mem_mergeSets.mp hs
    have hcard := card_parts_mergeBlocks_add hsub hc
    rw [he] at hcard
    omega
  rw [lambdaPartitionQ, ite_eq_left rfl, sum_congr rfl (fun s hs => ite_eq_right (he s hs)),
    sum_const_zero, zero_sub, neg_neg]
  unfold lambdaPartitionRate
  have ht : π.parts ∈ mergeSets π := mem_mergeSets.mpr ⟨Subset.rfl, hb⟩
  have hle := single_le_sum (f := fun s => lambdaRate Λ (π.parts.card) s.card)
    (fun s _ => lambdaRate_nonneg _ _) ht
  exact (lambdaRate_excursionLambda_founder_self_pos η hφ hr hb).trans_le hle

theorem ae_excursionLambda_founder_uncappedJumpHoldPath_eq_top [MeasurableSpace Parts]
    [DiscreteMeasurableSpace Parts] [TopologicalSpace Parts] (η : ℝ≥0)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r) (π : Parts) :
    let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
    ∀ᵐ p ∂R.jumpHoldLaw π, ∃ B : ℝ, ∀ {T : ℝ} (hT : 0 < T)
      (t : Set.Icc (0 : ℝ) T), B ≤ (t : ℝ) → R.uncappedJumpHoldPath hT id p t = ⊤ := by
  intro R
  apply R.ae_eventually_uncappedJumpHoldPath_eq_top π (lambdaPartitionQ_eq_zero_of_not_le _)
  intro a ha
  by_contra h
  exact (excursionLambda_founder_rate_pos_of_ne_top η hφ hr h).ne' ha

end Rhone.Coalescent
