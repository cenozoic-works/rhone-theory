/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.WrightFisherMoran.WrightFisherIndependentParents
public import Rhone.Coalescent.MohleSagitov.Shape
public import Mathlib.Order.Minimal

/-! # Finite independent colours identify a distribution on partitions -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Matrix Rhone.MarkovChain
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem wfIndependentParentEntry_zero_of_not_le {N : ℕ} {π σ : Parts} (h : ¬ π ≤ σ) :
    wfIndependentParentEntry N π σ = 0 := by
  unfold wfIndependentParentEntry
  split_ifs with hN
  · have he : {f : {B // B ∈ π.parts} → Fin N |
        kerPartition (fun i => f (blockOf π i)) = σ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro f hf
      exact h ((show kerPartition (fun i => f (blockOf π i)) = σ from hf) ▸
        MohleSagitov.le_kerPartition_blockOf π f)
    rw [he, measureReal_empty]
  · rfl

theorem wfIndependentParentEntry_diag_pos {N : ℕ} (hN : 0 < N) (π : Parts)
    (hcard : π.parts.card ≤ N) : 0 < wfIndependentParentEntry N π π := by
  classical
  let B := {b // b ∈ π.parts}
  have hb : Fintype.card B ≤ Fintype.card (Fin N) := by simpa [B] using hcard
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hb
  let μ : Measure (B → Fin N) := Measure.pi (fun _ => TwoTypeCapture.uniformParent N hN)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hpos : 0 < μ.real {⇑ι} := by
    unfold μ
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [TwoTypeCapture.uniformParent_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    positivity
  unfold wfIndependentParentEntry
  rw [dite_eq_left hN]
  apply hpos.trans_le
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro f hf
  have hι : f = ⇑ι := Set.mem_singleton_iff.mp hf
  subst f
  exact kerPartition_blockOf_of_injective ι ι.injective

theorem injective_vecMul_wfIndependentParentEntry {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card α ≤ N) :
    Function.Injective (fun u : Parts → ℝ =>
      u ᵥ* (wfIndependentParentEntry N : Matrix Parts Parts ℝ)) := by
  classical
  intro u v hEq
  by_contra hne
  have h : ∃ π, u π ≠ v π := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨σ, hσ⟩ := exists_minimal_of_wellFoundedLT (fun π => u π ≠ v π) h
  have hpoint := congrFun hEq σ
  change (∑ π : Parts, u π * wfIndependentParentEntry N π σ) =
    ∑ π : Parts, v π * wfIndependentParentEntry N π σ at hpoint
  have hrest : (∑ π ∈ univ.erase σ, u π * wfIndependentParentEntry N π σ) =
      ∑ π ∈ univ.erase σ, v π * wfIndependentParentEntry N π σ := by
    apply sum_congr rfl
    intro π hπ
    by_cases hle : π ≤ σ
    · have hπeq : u π = v π := by
        by_contra hdiff
        exact (ne_of_mem_erase hπ) (le_antisymm hle (hσ.2 hdiff hle))
      rw [hπeq]
    · rw [wfIndependentParentEntry_zero_of_not_le hle, mul_zero, mul_zero]
  rw [Finset.sum_erase_eq_sub (mem_univ σ), Finset.sum_erase_eq_sub (mem_univ σ), hpoint] at hrest
  have hdiag := wfIndependentParentEntry_diag_pos hN σ
    (Rhone.MarkovChain.CanningsModel.card_parts_le_of_card_le hcard σ)
  have hmul : u σ * wfIndependentParentEntry N σ σ = v σ * wfIndependentParentEntry N σ σ := by
    linarith
  exact hσ.1 (mul_right_cancel₀ hdiag.ne' hmul)

end Rhone.Coalescent
