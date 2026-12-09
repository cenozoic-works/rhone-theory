/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.LowSampleSeparation
public import Rhone.Coalescent.MohleSagitov.XiGenerator.SingleFamilyConverse

/-! # Quantitative bounds on nonbinary Xi transition rates -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Rhone.MarkovChain MeasureTheory Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" n => Finpartition (univ : Finset (Fin n))

open Classical in
noncomputable def xiNonbinaryRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) : ℝ :=
  ∑ σ with σ ≠ π ∧ σ ∉ merges π, (xiPartitionChain Ξ).Q π σ

private theorem xiRestriction_rate_nonneg (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (univ : Finset α)) {n : ℕ}
    (f : {f : Fin n → α // restrictAlong f π = ⊥}) {ρ : Parts n} (hne : ρ ≠ ⊥) :
    0 ≤ if restrictAlong f.val σ = ρ then (xiPartitionChain Ξ).Q π σ else 0 := by
  split
  · rename_i h
    apply (xiPartitionChain Ξ).off_diag_nonneg
    rintro rfl
    exact hne (h.symm.trans f.property)
  · exact le_rfl

private theorem xiRestriction_sum_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) {n : ℕ} (ρ : Parts n) (hne : ρ ≠ ⊥) :
    (∑ σ, ∑ f : {f : Fin n → α // restrictAlong f π = ⊥},
      if restrictAlong f.val σ = ρ then (xiPartitionChain Ξ).Q π σ else 0) ≤
      (Fintype.card α : ℝ) ^ n * (xiPartitionChain Ξ).Q (⊥ : Parts n) ρ := by
  classical
  rw [sum_comm]
  simp only [← sum_filter]
  have hf (f : {f : Fin n → α // restrictAlong f π = ⊥}) :
      (∑ σ with restrictAlong f.val σ = ρ, (xiPartitionChain Ξ).Q π σ) =
        (xiPartitionChain Ξ).Q (⊥ : Parts n) ρ := by
    have h := xiPartitionChain_lumps_restrictAlong Ξ f.val π ρ
    rw [f.property] at h
    exact h
  simp only [hf, sum_const, card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ((xiPartitionChain Ξ).off_diag_nonneg _ _ hne.symm)
  rw [← Nat.cast_pow]
  exact_mod_cast (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
    (by simp : Fintype.card (Fin n → α) = Fintype.card α ^ n)

private theorem xiRestriction_single_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π σ : Finpartition (univ : Finset α)) {n : ℕ} (ρ : Parts n) (hne : ρ ≠ ⊥)
    (f : Fin n → α) (hf : restrictAlong f π = ⊥) (hσ : restrictAlong f σ = ρ) :
    (xiPartitionChain Ξ).Q π σ ≤
      ∑ g : {g : Fin n → α // restrictAlong g π = ⊥},
        if restrictAlong g.val σ = ρ then (xiPartitionChain Ξ).Q π σ else 0 := by
  classical
  let f' : {g : Fin n → α // restrictAlong g π = ⊥} := ⟨f, hf⟩
  calc
    (xiPartitionChain Ξ).Q π σ =
        (if restrictAlong f'.val σ = ρ then (xiPartitionChain Ξ).Q π σ else 0) :=
      (ite_eq_left hσ).symm
    _ ≤ _ := single_le_sum
      (fun g _ => xiRestriction_rate_nonneg Ξ π σ g hne) (mem_univ f')

open Classical in
theorem xiNonbinaryRate_le_lowSampleRates (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Finpartition (univ : Finset α)) :
    xiNonbinaryRate Ξ π ≤
      (Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
        (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ := by
  let T (n : ℕ) := {f : Fin n → α // restrictAlong f π = ⊥}
  let b (q : Finpartition (univ : Finset α)) :=
    if q ≠ π ∧ q ∉ merges π then (xiPartitionChain Ξ).Q π q else 0
  let s (n : ℕ) (ρ : Parts n) (q : Finpartition (univ : Finset α)) :=
    ∑ f : T n, if restrictAlong f.val q = ρ then (xiPartitionChain Ξ).Q π q else 0
  have hs (n : ℕ) (ρ : Parts n) (q : Finpartition (univ : Finset α)) (hne : ρ ≠ ⊥) :
      0 ≤ s n ρ q := sum_nonneg fun f _ => xiRestriction_rate_nonneg Ξ π q f hne
  have hpoint (q : Finpartition (univ : Finset α)) :
      b q ≤ s 3 ⊤ q + s 4 xiTwoPairPartition q := by
    by_cases hbad : q ≠ π ∧ q ∉ merges π
    · by_cases hle : π ≤ q
      · rw [show b q = (xiPartitionChain Ξ).Q π q from ite_eq_left hbad]
        rcases exists_xiLowSampleWitness hle hbad.1 hbad.2 with ⟨f, hf, hq⟩ | ⟨f, hf, hq⟩
        · have hp : (xiPartitionChain Ξ).Q π q ≤ s 3 ⊤ q :=
            xiRestriction_single_le Ξ π q ⊤ xiTripleTop_ne_bot f hf hq
          exact hp.trans
            (le_add_of_nonneg_right (hs 4 xiTwoPairPartition q xiTwoPairPartition_ne_bot))
        · have hp : (xiPartitionChain Ξ).Q π q ≤ s 4 xiTwoPairPartition q :=
            xiRestriction_single_le Ξ π q xiTwoPairPartition xiTwoPairPartition_ne_bot f hf hq
          exact hp.trans (le_add_of_nonneg_left (hs 3 ⊤ q xiTripleTop_ne_bot))
      · rw [show b q = (xiPartitionChain Ξ).Q π q from ite_eq_left hbad,
          xiPartitionChain_Q_zero_of_not_le Ξ π q hle]
        exact add_nonneg (hs 3 ⊤ q xiTripleTop_ne_bot)
          (hs 4 xiTwoPairPartition q xiTwoPairPartition_ne_bot)
    · rw [show b q = 0 from ite_eq_right hbad]
      exact add_nonneg (hs 3 ⊤ q xiTripleTop_ne_bot)
        (hs 4 xiTwoPairPartition q xiTwoPairPartition_ne_bot)
  have hb : xiNonbinaryRate Ξ π = ∑ q, b q := by
    rw [xiNonbinaryRate, sum_filter]
  rw [hb]
  calc
    _ ≤ ∑ q, (s 3 ⊤ q + s 4 xiTwoPairPartition q) := sum_le_sum fun q _ => hpoint q
    _ = (∑ q, s 3 ⊤ q) + ∑ q, s 4 xiTwoPairPartition q := sum_add_distrib
    _ ≤ _ := add_le_add (xiRestriction_sum_le Ξ π ⊤ xiTripleTop_ne_bot)
      (xiRestriction_sum_le Ξ π xiTwoPairPartition xiTwoPairPartition_ne_bot)

end Rhone.Coalescent.ExchangeablePartition
