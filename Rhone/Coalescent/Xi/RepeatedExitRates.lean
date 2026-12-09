/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.Xi.PaintboxRestriction

/-! # Repeated exit rates of the finite Xi block-count chain -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Rhone.MarkovChain MeasureTheory Finset

local notation "Parts" n => Finpartition (univ : Finset (Fin n))

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

private theorem exists_transversal_restriction {b k : ℕ} (π : Parts b)
    (hk : k ≤ π.parts.card) :
    ∃ f : Fin k → Fin b, Function.Injective f ∧ restrictAlong f π = ⊥ := by
  classical
  let e : ↥π.parts ≃ Fin π.parts.card := Fintype.equivFinOfCardEq (by simp)
  let part (i : Fin k) : ↥π.parts := e.symm (Fin.castLE hk i)
  have hpart : Function.Injective part := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : Fin π.parts.card => z.val) (e.symm.injective hij))
  let f (i : Fin k) : Fin b := (π.nonempty_of_mem_parts (part i).2).choose
  have hfpart (i : Fin k) : π.part (f i) = (part i : Finset (Fin b)) :=
    π.part_eq_of_mem (part i).2 (π.nonempty_of_mem_parts (part i).2).choose_spec
  have hinj : Function.Injective fun i => π.part (f i) := by
    intro i j hij
    exact hpart (Subtype.ext ((hfpart i).symm.trans (hij.trans (hfpart j))))
  refine ⟨f, ?_, eq_of_part_eq fun i => ?_⟩
  · intro i j hij
    exact hinj (congrArg π.part hij)
  · rw [part_restrictAlong, part_bot]
    ext j
    rw [mem_pullBlock, mem_singleton,
      π.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _), hinj.eq_iff]

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 4.7, p. 12 (restriction argument). -/
theorem xiInitialRate_sub_eq_sum_silent {k b : ℕ} (f : Fin k → Fin b)
    (hf : Function.Injective f) :
    (∑ π ∈ (univ.filter fun π : Parts b => restrictAlong f π = ⊥).erase ⊥,
      (xiPartitionChain Ξ).Q ⊥ π) =
      (xiPartitionChain Ξ).rate (⊥ : Parts b) - (xiPartitionChain Ξ).rate (⊥ : Parts k) := by
  classical
  let s := univ.filter fun π : Parts b => restrictAlong f π = ⊥
  have hbot : (⊥ : Parts b) ∈ s := by simp [s, restrictAlong_bot hf]
  have h := xiPartitionChain_lumps_restrictAlong Ξ f (⊥ : Parts b) (⊥ : Parts k)
  change (∑ π ∈ s, (xiPartitionChain Ξ).Q ⊥ π) =
    (xiPartitionChain Ξ).Q (restrictAlong f (⊥ : Parts b)) (⊥ : Parts k) at h
  rw [restrictAlong_bot hf] at h
  have hs := sum_erase_add s (fun π => (xiPartitionChain Ξ).Q ⊥ π) hbot
  change (∑ π ∈ s.erase ⊥, (xiPartitionChain Ξ).Q ⊥ π) =
    -(xiPartitionChain Ξ).Q (⊥ : Parts b) ⊥ - (-(xiPartitionChain Ξ).Q (⊥ : Parts k) ⊥)
  linarith only [h, hs]

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 4.7, p. 12 (restriction argument). -/
theorem xiInitialRate_mono {k b : ℕ} (hkb : k ≤ b) :
    (xiPartitionChain Ξ).rate (⊥ : Parts k) ≤ (xiPartitionChain Ξ).rate (⊥ : Parts b) := by
  classical
  have hf : Function.Injective (Fin.castLE hkb : Fin k → Fin b) := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : Fin b => z.val) hij)
  apply sub_nonneg.mp
  rw [← xiInitialRate_sub_eq_sum_silent Ξ _ hf]
  exact sum_nonneg fun π hπ =>
    (xiPartitionChain Ξ).off_diag_nonneg _ _ (ne_of_mem_erase hπ).symm

theorem xiPartitionChain_Q_bot_le_rate_sub_of_le_card {k b : ℕ}
    {π : Parts b} (hπ : (⊥ : Parts b) ≠ π) (hk : k ≤ π.parts.card) :
    (xiPartitionChain Ξ).Q ⊥ π ≤
      (xiPartitionChain Ξ).rate (⊥ : Parts b) - (xiPartitionChain Ξ).rate (⊥ : Parts k) := by
  classical
  obtain ⟨f, hf, hrestrict⟩ := exists_transversal_restriction π hk
  rw [← xiInitialRate_sub_eq_sum_silent Ξ f hf]
  exact single_le_sum
    (fun σ hσ => (xiPartitionChain Ξ).off_diag_nonneg _ _ (ne_of_mem_erase hσ).symm)
    (mem_erase.2 ⟨hπ.symm, mem_filter.2 ⟨mem_univ _, hrestrict⟩⟩)

private theorem xiBlockCount_bot (n : ℕ) :
    xiBlockCount (⊥ : Parts n) = Fin.last n :=
  Fin.ext (by simp)

private theorem xiBlockQ_congr_value (p : RankedMass) {n m : ℕ}
    {i j : Fin (n + 1)} {i' j' : Fin (m + 1)} (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') :
    xiBlockQ p i j = xiBlockQ p i' j' := by
  classical
  simp [xiBlockQ, blockQ, Fin.ext_iff, hi, hj]

private theorem xiBlockChain_Q_congr_value {n m : ℕ}
    {i j : Fin (n + 1)} {i' j' : Fin (m + 1)} (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') :
    (xiBlockChain Ξ n).Q i j = (xiBlockChain Ξ m).Q i' j' :=
  integral_congr_ae (ae_of_all _ fun p => xiBlockQ_congr_value p hi hj)

theorem xiBlockChain_rate_eq_sample_rate {n : ℕ} (i : Fin (n + 1)) :
    (xiBlockChain Ξ n).rate i = (xiPartitionChain Ξ).rate (⊥ : Parts (i : ℕ)) := by
  rw [← xiBlockChain_rate_eq (Ξ := Ξ) (⊥ : Parts (i : ℕ)), xiBlockCount_bot]
  change -(xiBlockChain Ξ n).Q i i =
    -(xiBlockChain Ξ (i : ℕ)).Q (Fin.last (i : ℕ)) (Fin.last (i : ℕ))
  congr 1
  exact xiBlockChain_Q_congr_value Ξ rfl rfl

theorem xiBlockChain_rate_mono (n : ℕ) :
    Monotone (xiBlockChain Ξ n).rate := by
  intro i j hij
  rw [xiBlockChain_rate_eq_sample_rate Ξ, xiBlockChain_rate_eq_sample_rate Ξ]
  exact xiInitialRate_mono Ξ hij

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.5, p. 5 (repeated-rate case). -/
theorem xiBlockChain_Q_eq_zero_of_rate_eq {n : ℕ} {i j k : Fin (n + 1)}
    (hki : k ≤ i) (hij : i < j) (hrate : (xiBlockChain Ξ n).rate j = (xiBlockChain Ξ n).rate k) :
    (xiBlockChain Ξ n).Q j i = 0 := by
  classical
  rw [xiBlockChain_rate_eq_sample_rate Ξ, xiBlockChain_rate_eq_sample_rate Ξ] at hrate
  let index : Fin ((j : ℕ) + 1) := ⟨i, by omega⟩
  have h := xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) (j : ℕ) (⊥ : Parts (j : ℕ)) index
  rw [xiBlockCount_bot] at h
  calc
    (xiBlockChain Ξ n).Q j i =
        (xiBlockChain Ξ (j : ℕ)).Q (Fin.last (j : ℕ)) index :=
      xiBlockChain_Q_congr_value Ξ rfl rfl
    _ = ∑ π with xiBlockCount π = index, (xiPartitionChain Ξ).Q (⊥ : Parts (j : ℕ)) π :=
      h.symm
    _ = 0 := by
      apply sum_eq_zero
      intro π hπ
      have hcard := congrArg Fin.val (mem_filter.1 hπ).2
      change π.parts.card = (i : ℕ) at hcard
      have hne : (⊥ : Parts (j : ℕ)) ≠ π := by
        intro heq
        rw [← heq] at hcard
        simp at hcard
        omega
      have hle := xiPartitionChain_Q_bot_le_rate_sub_of_le_card Ξ (k := (k : ℕ)) hne
        (by rw [hcard]; exact hki)
      rw [hrate, sub_self] at hle
      exact le_antisymm hle ((xiPartitionChain Ξ).off_diag_nonneg _ _ hne)

theorem xiBlockChain_Q_eq_zero_of_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    (xiBlockChain Ξ n).Q i j = 0 := by
  classical
  have hne : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
  have hset : {z : ℕ → ℕ | xiColourCount i z = (j : ℕ)} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle := xiColourCount_le (i : ℕ) z
    omega
  have hz (p : RankedMass) : xiBlockQ p i j = 0 := by
    by_cases hp : paintboxCollisionMass p = 0
    · simp [xiBlockQ, hp, blockQ, hne, ne_of_gt hij]
    · simp [xiBlockQ, hp, hset, ne_of_gt hij]
  change (∫ p, xiBlockQ p i j ∂Ξ) = 0
  simp_rw [hz]
  simp

end Rhone.Coalescent.ExchangeablePartition
