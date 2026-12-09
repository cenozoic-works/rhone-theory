/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.SingleFamilyConverse
public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Mathlib.Data.Fin.VecNotation

/-! # Bounding every multi-family leaf by the four-label two-pair rate -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Function Rhone.Coalescent ExchangeablePartition
open scoped ENNReal

theorem xiCentralProfile_nonneg (p : RankedMass) (k : ℕ →₀ ℕ) :
    0 ≤ xiCentralProfile p k := by
  classical
  unfold xiCentralProfile
  split
  · unfold kingLeaf
    split <;> norm_num
  · split
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

theorem xiCentralProfile_eq_zero_of_singleton (p : RankedMass) (k : ℕ →₀ ℕ)
    (h : ∃ i, k i = 1) : xiCentralProfile p k = 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  have hn : ¬ ((∀ j, k j ≠ 1) ∧ ∃ j, 2 ≤ k j) := fun ht => ht.1 i hi
  have hking : ¬ ∃ j, k = Finsupp.single j 2 := by
    rintro ⟨j, rfl⟩
    by_cases hij : i = j
    · subst j
      simp at hi
    · simp [Ne.symm hij] at hi
  by_cases hC : paintboxCollisionMass p = 0 <;> simp [xiCentralProfile, hC, hn, kingLeaf, hking]

theorem xiCentralProfile_zero_profile (p : RankedMass) : xiCentralProfile p 0 = 0 := by
  classical
  have hking : ¬ ∃ j, (0 : ℕ →₀ ℕ) = Finsupp.single j 2 := by
    rintro ⟨j, he⟩
    have h := congrArg (fun (k : ℕ →₀ ℕ) => k j) he
    simp at h
  by_cases hC : paintboxCollisionMass p = 0 <;> simp [xiCentralProfile, hC, kingLeaf, hking]

private theorem twoPair_probe_of_parentMap {L : Type} [Fintype L] [DecidableEq L]
    (γ : L → ℕ) (hk : ∀ i, parentMapProfile γ i ≠ 1)
    (hcard : 1 < (parentMapProfile γ).support.card) :
    ∃ f : Fin 4 → L, Injective f ∧ restrictAlong f (kerPartition γ) = xiTwoPairPartition := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hcard
  rw [support_parentMapProfile, mem_image] at hi hj
  obtain ⟨a, _, ha⟩ := hi
  obtain ⟨c, _, hc⟩ := hj
  obtain ⟨b, hba, hb⟩ := exists_other γ hk a
  obtain ⟨d, hdc, hd⟩ := exists_other γ hk c
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := fun h => hij (ha.symm.trans ((congrArg γ h).trans hc))
  have had : a ≠ d := fun h => hij (ha.symm.trans ((congrArg γ h).trans (hd.trans hc)))
  have hbc : b ≠ c := fun h => hij ((hb.trans ha).symm.trans ((congrArg γ h).trans hc))
  have hbd : b ≠ d := fun h => hij ((hb.trans ha).symm.trans ((congrArg γ h).trans (hd.trans hc)))
  have hcd : c ≠ d := hdc.symm
  let f : Fin 4 → L := ![a, b, c, d]
  refine ⟨f, ?_, ?_⟩
  · intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [f, Ne.symm hab, Ne.symm hac, Ne.symm had,
      Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  · apply finpartition_eq_of_mem_part_iff
    intro x y
    rw [restrictAlong, Finpartition.mem_part_ofSetoid_iff_rel,
      xiTwoPairPartition, mem_part_kerPartition]
    change (kerPartition γ).part (f x) = (kerPartition γ).part (f y) ↔
      xiTwoPairGroup x = xiTwoPairGroup y
    rw [ker_part_eq_iff]
    fin_cases x <;> fin_cases y <;> simp [f, ha, hb, hc, hd, xiTwoPairGroup, hij, Ne.symm hij]

theorem xiCentralProfile_multi_le_twoPair (p : RankedMass) (k : ℕ →₀ ℕ)
    (hk : ∀ i, k i ≠ 1) (hcard : 1 < k.support.card) :
    xiCentralProfile p k ≤
      xiPaintboxQ p (⊥ : Finpartition (univ : Finset (Fin 4))) xiTwoPairPartition := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · have hking : ¬ ∃ j, k = Finsupp.single j 2 := by
      rintro ⟨j, rfl⟩
      simp at hcard
    simp only [xiCentralProfile, ite_eq_left hp, kingLeaf, ite_eq_right hking]
    exact xiPaintboxQ_off_diag_nonneg _ _ _ xiTwoPairPartition_ne_bot.symm
  · obtain ⟨L, _, _, γ, rfl⟩ := exists_realization k
    let π : Finpartition (univ : Finset L) := ⊥
    let σ := kerPartition γ
    obtain ⟨f, hf, hσ⟩ := twoPair_probe_of_parentMap γ hk hcard
    have hπ : restrictAlong f π = ⊥ := restrictAlong_bot hf
    have hne : σ ≠ π := by
      intro he
      exact xiTwoPairPartition_ne_bot (hσ.symm.trans ((congrArg (restrictAlong f) he).trans hπ))
    have hheavy : ∃ i, 2 ≤ parentMapProfile γ i := by
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (parentMapProfile γ).support.card)
      exact ⟨i, by have h₀ := Finsupp.mem_support_iff.mp hi; have h₁ := hk i; omega⟩
    have hs : xiCentralProfile p (parentMapProfile γ) = xiPaintboxQ p π σ := by
      simp only [xiCentralProfile, ite_eq_right hp, ite_eq_left (And.intro hk hheavy),
        xiPaintboxQ, ite_eq_right hne, sub_zero]
      rw [xiPaintboxLaw_bot_leaf p γ hk, ENNReal.toReal_div]
    rw [hs]
    have hsum := xiPaintboxChain_lumps_restrictAlong p f π xiTwoPairPartition
    change (∑ ρ with restrictAlong f ρ = xiTwoPairPartition, xiPaintboxQ p π ρ) =
      xiPaintboxQ p (restrictAlong f π) xiTwoPairPartition at hsum
    rw [hπ] at hsum
    rw [← hsum]
    exact single_le_sum (fun ρ hρ => xiPaintboxQ_off_diag_nonneg p π ρ (by
      intro e
      have hr := (mem_filter.mp hρ).2
      rw [← e, hπ] at hr
      exact xiTwoPairPartition_ne_bot hr.symm))
      (mem_filter.mpr ⟨mem_univ _, hσ⟩)

theorem xiCentralLeaf_multi_le_twoPairRate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (k : ℕ →₀ ℕ) (hk : ∀ i, k i ≠ 1) (hcard : 1 < k.support.card) :
    0 ≤ xiCentralLeaf Ξ k ∧ xiCentralLeaf Ξ k ≤ xiTwoPairRate Ξ := by
  constructor
  · exact integral_nonneg fun p => xiCentralProfile_nonneg p k
  · exact integral_mono (integrable_xiCentralProfile Ξ k) (integrable_xiPaintboxQ Ξ _ _)
      (fun p => xiCentralProfile_multi_le_twoPair p k hk hcard)

end Rhone.Coalescent.MohleSagitov.XiExpansion
