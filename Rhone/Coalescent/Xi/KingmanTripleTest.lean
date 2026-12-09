/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Generator

/-! # The three-label merger test for pure Kingman sources -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.Coalescent Finset Filter Function
open scoped ENNReal

theorem xiPaintboxLaw_kerPartition_word_lower_bound
    {α : Type} [Fintype α] [DecidableEq α] (p : RankedMass)
    (w : α → ℕ) (hw : ∀ a, 1 ≤ w a) :
    (∏ a, p.1 (w a)) ≤
      xiPaintboxLaw p (⊥ : Finpartition (univ : Finset α)) {kerPartition w} := by
  let π : Finpartition (univ : Finset α) := ⊥
  let τ : α → ℕ := fun a => (xiBlockIndex π a).val
  have hτ : Injective τ := by
    intro a b hab
    have he := (xiBlockIndex_eq_iff π a b).mp (Fin.ext hab)
    simpa only [π, part_bot, Finset.singleton_inj] using he
  let A : Set (ℕ → ℕ) := {z | ∀ a, z (τ a) = w a}
  have hA : iidColourMeasure p.1 A = ∏ a, p.1 (w a) :=
    Rhone.Coalescent.MohleSagitov.XiExpansion.iidColourMeasure_cylinder p.1 τ hτ w
  rw [← hA, xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate _) MeasurableSet.of_discrete]
  apply measure_mono
  intro z hz
  change xiCoagulate π z = kerPartition w
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [xiCoagulate_mem_part_iff, xiColourTag_eq_iff, mem_part_kerPartition]
  change xiBlockIndex π a = xiBlockIndex π b ∨
      (z (τ a) = z (τ b) ∧ 1 ≤ z (τ a)) ↔ _
  rw [hz a, hz b, and_iff_left (hw a)]
  exact ⟨fun h => h.elim (fun he => congrArg w (hτ (congrArg Fin.val he))) id, Or.inr⟩

private theorem triple_kerPartition_eq_top :
    kerPartition (fun _ : Fin 3 => (1 : ℕ)) = (⊤ : Finpartition (univ : Finset (Fin 3))) := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  have htop : (⊤ : Finpartition (univ : Finset (Fin 3))).part a = univ :=
    mem_singleton.mp (Finpartition.parts_top_subset _
      ((⊤ : Finpartition (univ : Finset (Fin 3))).part_mem.mpr (mem_univ a)))
  rw [mem_part_kerPartition, htop]
  simp

theorem xiTripleTop_ne_bot :
    (⊤ : Finpartition (univ : Finset (Fin 3))) ≠ ⊥ := by
  intro he
  have h := card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin 3)))
  rw [he, Finpartition.card_bot, card_singleton, card_univ, Fintype.card_fin] at h
  omega

private theorem kingmanQ_bot_top_three :
    (partitionChain (Fin 3)).Q ⊥ ⊤ = 0 := by
  by_contra h
  have hmerge := mem_merges_of_Q_ne_zero xiTripleTop_ne_bot.symm h
  have hc := card_parts_of_mem_merges hmerge
  rw [Finpartition.card_bot, card_univ, Fintype.card_fin] at hc
  have htop := card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin 3)))
  rw [card_singleton] at htop
  omega

theorem xiPaintboxLaw_triple_lb (p : RankedMass) :
    p.1 1 ^ 3 ≤
      xiPaintboxLaw p (⊥ : Finpartition (univ : Finset (Fin 3))) {⊤} := by
  have h := xiPaintboxLaw_kerPartition_word_lower_bound p (fun _ : Fin 3 => 1) fun _ => le_rfl
  simpa only [prod_const, card_univ, Fintype.card_fin, triple_kerPartition_eq_top] using h

theorem paintboxCollisionMass_eq_zero_iff_first_family (p : RankedMass) :
    paintboxCollisionMass p = 0 ↔ p.1 1 = 0 := by
  rw [paintboxCollisionMass_eq_zero_iff]
  exact ⟨fun h => h 0, fun h n => by
    have hn : p.1 (n + 1) ≤ p.1 1 := p.2 (Nat.zero_le n)
    rw [h] at hn
    exact bot_unique hn⟩

theorem xiPaintboxQ_triple_eq_zero_iff (p : RankedMass) :
    xiPaintboxQ p (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ = 0 ↔
      paintboxCollisionMass p = 0 := by
  by_cases hC : paintboxCollisionMass p = 0
  · simp [xiPaintboxQ, hC, kingmanQ_bot_top_three]
  · have h₁ : p.1 1 ≠ 0 := mt (paintboxCollisionMass_eq_zero_iff_first_family p).2 hC
    have hμ := (pos_iff_ne_zero.mpr (pow_ne_zero 3 h₁)).trans_le (xiPaintboxLaw_triple_lb p)
    have hpos : 0 < xiPaintboxQ p (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ := by
      simp only [xiPaintboxQ, ite_eq_right hC, ite_eq_right xiTripleTop_ne_bot, sub_zero]
      exact div_pos (ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _)) (ENNReal.toReal_pos hC
        (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)))
    exact iff_of_false hpos.ne' hC

noncomputable def xiTripleMergerRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] : ℝ :=
  (xiPartitionChain Ξ).Q (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤

theorem xiTripleMergerRate_eq_zero_iff (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiTripleMergerRate Ξ = 0 ↔ ∀ᵐ p ∂Ξ, paintboxCollisionMass p = 0 := by
  let π : Finpartition (univ : Finset (Fin 3)) := ⊥
  let σ : Finpartition (univ : Finset (Fin 3)) := ⊤
  have hn : 0 ≤ fun p : RankedMass => xiPaintboxQ p π σ :=
    fun p => xiPaintboxQ_off_diag_nonneg p π σ xiTripleTop_ne_bot.symm
  change (∫ p, xiPaintboxQ p π σ ∂Ξ) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg hn (integrable_xiPaintboxQ Ξ π σ)]
  exact eventually_congr (Eventually.of_forall xiPaintboxQ_triple_eq_zero_iff)

theorem xiTripleMergerRate_eq_zero_iff_allDust (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiTripleMergerRate Ξ = 0 ↔ ∀ᵐ p ∂Ξ, p.1 = PMF.pure 0 := by
  rw [xiTripleMergerRate_eq_zero_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro p
  refine ⟨paintboxCollisionMass_zero_pmf p, ?_⟩
  intro hp
  rw [paintboxCollisionMass_eq_zero_iff_first_family, hp]
  simp

theorem xiTripleMergerRate_eq_zero_iff_dirac (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiTripleMergerRate Ξ = 0 ↔
      Ξ = Ξ Set.univ • Measure.dirac (singleFamilyRankedMass (0 : unitInterval)) := by
  let p₀ := singleFamilyRankedMass (0 : unitInterval)
  change xiTripleMergerRate Ξ = 0 ↔ Ξ = Ξ Set.univ • Measure.dirac p₀
  have hp₀ : paintboxCollisionMass p₀ = 0 := by
    rw [paintboxCollisionMass_singleFamilyRankedMass]
    simp
  rw [xiTripleMergerRate_eq_zero_iff]
  constructor
  · intro h
    calc
      Ξ = Ξ.map id := Measure.map_id.symm
      _ = Ξ.map (fun _ => p₀) := by
        apply Measure.map_congr
        filter_upwards [h] with p hp
        exact Subtype.ext ((paintboxCollisionMass_zero_pmf p hp).trans
          (paintboxCollisionMass_zero_pmf p₀ hp₀).symm)
      _ = _ := Measure.map_const Ξ p₀
  · intro h
    rw [h]
    apply Measure.ae_smul_measure
    exact (ae_dirac_iff
      (measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const)).2 hp₀

theorem xiPartitionChain_Q_eq_scaledKingman_of_tripleMergerRate_eq_zero
    {α : Type*} [Fintype α] [DecidableEq α]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : xiTripleMergerRate Ξ = 0) :
    (xiPartitionChain (α := α) Ξ).Q = (Ξ Set.univ).toReal • (partitionChain α).Q := by
  classical
  ext π σ
  change (∫ p, xiPaintboxQ p π σ ∂Ξ) = (Ξ Set.univ).toReal * (partitionChain α).Q π σ
  calc
    _ = ∫ _p : RankedMass, (partitionChain α).Q π σ ∂Ξ := by
      apply integral_congr_ae
      filter_upwards [(xiTripleMergerRate_eq_zero_iff Ξ).1 hΞ] with p hp
      exact ite_eq_left hp
    _ = _ := by rw [integral_const]; rfl

end Rhone.Coalescent.ExchangeablePartition
