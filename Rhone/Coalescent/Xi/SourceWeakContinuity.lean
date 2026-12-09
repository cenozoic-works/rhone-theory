/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.RGroupLeaf
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! # Weak source continuity of the finite Xi generators -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent.ExchangeablePartition

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem continuous_xiCentralProfile_simplexToMass (k : ℕ →₀ ℕ) :
    Continuous (fun x : RankedSimplex => xiCentralProfile (simplexToMass x) k) := by
  classical
  by_cases h : (∀ i, k i ≠ 1) ∧ ∃ i, 2 ≤ k i
  · let r := k.support.card
    let e : Fin r ≃ k.support :=
      (finCongr (by simp [r])).trans (Fintype.equivFin k.support).symm
    have hr : 1 ≤ r := by
      obtain ⟨i, hi⟩ := h.2
      exact card_pos.mpr ⟨i, Finsupp.mem_support_iff.mpr (by omega)⟩
    let f (i : Fin r) : ℕ := (e i).val
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    have hs (i : ℕ) : i ∈ k.support ↔ ∃ t, f t = i :=
      ⟨fun hi => ⟨e.symm ⟨i, hi⟩, by simp [f]⟩,
        fun ⟨t, ht⟩ => ht ▸ (e t).property⟩
    have hk (t : Fin r) : 2 ≤ k (f t) := by
      have hp : k (f t) ≠ 0 := Finsupp.mem_support_iff.mp (e t).property
      have ho := h.1 (f t)
      omega
    have heq := funext fun x => xiCentralProfile_simplexToMass_enum x hr f hf k hs hk
    rw [heq]
    exact continuous_rankedSimplexDistinctCentral _ hk hr
  · have hking : kingLeaf k = 0 := by
      have hne : ¬ ∃ j, k = Finsupp.single j 2 := by
        rintro ⟨j, rfl⟩
        apply h
        refine ⟨fun i => ?_, ⟨j, by simp⟩⟩
        by_cases hi : i = j
        · subst i
          simp
        · simp [Ne.symm hi]
      simp [kingLeaf, hne]
    have he : (fun x : RankedSimplex => xiCentralProfile (simplexToMass x) k) =
        fun _ => 0 := by
      funext x
      simp [xiCentralProfile, h, hking]
    rw [he]
    exact continuous_const

private theorem continuous_expansionWith {X : Type*} [TopologicalSpace X]
    (leaf : X → (ℕ →₀ ℕ) → ℝ) (h : ∀ k, Continuous (fun x => leaf x k)) (n : ℕ) :
    ∀ k, Continuous (fun x => expansionWith (leaf x) n k) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k
    classical
    by_cases hs : (profileSingletons k).Nonempty
    · simp only [expansionWith, dite_eq_left hs]
      exact (ih _).sub (continuous_finsetSum _ fun i _ => ih _)
    · simpa only [expansionWith, dite_eq_right hs] using h k

end Rhone.Coalescent.MohleSagitov.XiExpansion

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Filter Topology
open MohleSagitov MohleSagitov.XiExpansion

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem continuous_xiPaintboxQ_simplexToMass_offDiag
    (π σ : Finpartition (univ : Finset α)) (hne : π ≠ σ) :
    Continuous (fun x : RankedSimplex => xiPaintboxQ (simplexToMass x) π σ) := by
  by_cases hle : π ≤ σ
  · let k := ancestralMergerProfile hle
    let n := (profileSingletons k).card
    have he : (fun x : RankedSimplex => xiPaintboxQ (simplexToMass x) π σ) =
        fun x => expansionWith (xiCentralProfile (simplexToMass x)) n k :=
      funext fun x => xiPaintboxQ_eq_expansion (simplexToMass x) hle hne n le_rfl
    rw [he]
    exact continuous_expansionWith _ continuous_xiCentralProfile_simplexToMass _ _
  · have he : (fun x : RankedSimplex => xiPaintboxQ (simplexToMass x) π σ) = fun _ => 0 :=
      funext fun x => xiPaintboxQ_zero_of_not_le (simplexToMass x) π σ hle
    rw [he]
    exact continuous_const

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem continuous_xiPaintboxQ_simplexToMass
    (π σ : Finpartition (univ : Finset α)) :
    Continuous (fun x : RankedSimplex => xiPaintboxQ (simplexToMass x) π σ) := by
  classical
  by_cases h : π = σ
  · subst σ
    have he (x : RankedSimplex) : xiPaintboxQ (simplexToMass x) π π =
        -∑ σ ∈ univ.erase π, xiPaintboxQ (simplexToMass x) π σ := by
      have hs := xiPaintboxQ_row_sum (simplexToMass x) π
      rw [← sum_erase_add _ _ (mem_univ π)] at hs
      linarith
    simp_rw [he]
    exact (continuous_finsetSum _ fun q hq =>
      continuous_xiPaintboxQ_simplexToMass_offDiag π q (ne_of_mem_erase hq).symm).neg
  · exact continuous_xiPaintboxQ_simplexToMass_offDiag π σ h

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
noncomputable def xiPaintboxQTest (π σ : Finpartition (univ : Finset α)) :
    BoundedContinuousFunction RankedSimplex ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => xiPaintboxQ (simplexToMass x) π σ, continuous_xiPaintboxQ_simplexToMass π σ⟩

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem tendsto_xiPartitionChain_Q_map_simplexToMass
    {ι : Type*} {l : Filter ι} {ν : ι → FiniteMeasure RankedSimplex}
    {μ : FiniteMeasure RankedSimplex} (h : Tendsto ν l (𝓝 μ)) :
    Tendsto (fun i => (xiPartitionChain (α := α) ((ν i : Measure _).map simplexToMass)).Q)
      l (𝓝 (xiPartitionChain (α := α) ((μ : Measure _).map simplexToMass)).Q) := by
  apply tendsto_pi_nhds.mpr fun π => tendsto_pi_nhds.mpr fun σ => ?_
  have he (ρ : FiniteMeasure RankedSimplex) :
      (xiPartitionChain ((ρ : Measure _).map simplexToMass)).Q π σ =
        ∫ x, xiPaintboxQTest π σ x ∂(ρ : Measure RankedSimplex) := by
    change (∫ p, xiPaintboxQ p π σ ∂(ρ : Measure _).map simplexToMass) = _
    exact integral_map measurable_simplexToMass.aemeasurable
      (measurable_xiPaintboxQ π σ).aestronglyMeasurable
  simp only [he]
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction
    (xiPaintboxQTest π σ)).continuousAt.tendsto.comp h

end Rhone.Coalescent.ExchangeablePartition
