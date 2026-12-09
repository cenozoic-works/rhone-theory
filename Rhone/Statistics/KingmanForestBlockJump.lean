/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.External.ADR11.Coalescent.Factorization
public import Rhone.External.ADR11.Trees.Hierarchy
public import Rhone.Coalescent.Kingman
public import Rhone.Coalescent.KingmanChain

/-!
# Forest roots and the Kingman block jump chain

Uses `lean4-adr11` by The-Anh Vu-Le. -/

@[expose] public section

namespace Rhone.Statistics.KingmanForest

open Finset Rhone.ADR11

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Uses `lean4-adr11` by The-Anh Vu-Le. -/
theorem kingmanGenerator_self_eq_neg_coalRate (F : Finset (Finset L)) :
    kingmanGenerator F F = -((Rhone.Coalescent.coalRate #(roots F) : ℚ) : ℝ) := by
  rw [kingmanGenerator_apply_self, Rhone.Coalescent.coalRate_eq_choose]
  push_cast
  rfl

theorem kingmanGenerator_eq_one_of_mem_merges {F G : Finset (Finset L)} (hF : IsForest F)
    (hG : G ∈ merges F) : kingmanGenerator F G = 1 := by
  have hne : G ≠ F := fun h => hF.self_not_mem_merges (h ▸ hG)
  rw [kingmanGenerator_apply_of_isForest]
  simp [hne, hG]

theorem sum_kingmanGenerator_merges {F : Finset (Finset L)} (hF : IsForest F) :
    ∑ G ∈ merges F, kingmanGenerator F G = ((Rhone.Coalescent.coalRate #(roots F) : ℚ) : ℝ) := by
  rw [Finset.sum_congr rfl fun G hG => kingmanGenerator_eq_one_of_mem_merges hF hG,
    Finset.sum_const, hF.card_merges, Rhone.Coalescent.coalRate_eq_choose]
  simp

theorem sum_kingmanGenerator_card_roots {F : Finset (Finset L)} (hF : IsForest F) (j : ℕ) :
    ∑ G ∈ univ.filter (fun G : Finset (Finset L) => #(roots G) = j), kingmanGenerator F G =
      (if j = #(roots F) then -((#(roots F)).choose 2 : ℝ) else 0) +
        (if j + 1 = #(roots F) then ((#(roots F)).choose 2 : ℝ) else 0) := by
  have hpt : ∀ G, kingmanGenerator F G =
      (if G = F then -((#(roots F)).choose 2 : ℝ) else 0) + (if G ∈ merges F then 1 else 0) := by
    intro G
    rw [kingmanGenerator_apply_of_isForest]
    by_cases h : G = F
    · subst h
      simp [hF.self_not_mem_merges]
    · simp [h]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]
  congr 1
  · by_cases h : #(roots F) = j
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases h : j + 1 = #(roots F)
    · have : (univ.filter (fun G : Finset (Finset L) => #(roots G) = j)).filter
          (fun G => G ∈ merges F) = merges F := by
        ext G
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hG
        have := (hF.of_mem_merges hG).2.1
        omega
      rw [this, hF.card_merges]
      simp [h]
    · have : (univ.filter (fun G : Finset (Finset L) => #(roots G) = j)).filter
          (fun G => G ∈ merges F) = ∅ := by
        ext G
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hj hG
        have := (hF.of_mem_merges hG).2.1
        omega
      rw [this]
      simp [h]

theorem sum_kingmanGenerator_card_roots_eq_blockQ {n : ℕ} {F : Finset (Finset L)}
    (hF : IsForest F) (hk : #(roots F) < n + 1) (j : Fin (n + 1)) :
    ∑ G ∈ univ.filter (fun G : Finset (Finset L) => #(roots G) = (j : ℕ)), kingmanGenerator F G =
      Rhone.Coalescent.blockQ n ⟨#(roots F), hk⟩ j := by
  rw [sum_kingmanGenerator_card_roots hF, Rhone.Coalescent.blockQ,
    Rhone.Coalescent.coalRate_eq_choose]
  have hj : (j = ⟨#(roots F), hk⟩) ↔ (j : ℕ) = #(roots F) := by
    rw [Fin.ext_iff]
  by_cases h1 : (j : ℕ) = #(roots F)
  · have h2 : ¬ ((j : ℕ) + 1 = #(roots F)) := by omega
    simp [hj.mpr h1]
  · by_cases h2 : (j : ℕ) + 1 = #(roots F)
    · simp [h1, h2, hj]
    · simp [h1, h2, hj]

/-- Uses `lean4-adr11` by The-Anh Vu-Le. -/
theorem jumpMatrix_eq_identity_add_generator {F : Finset (Finset L)} (hF : IsForest F)
    (hk : 2 ≤ (roots F).card) (G : Finset (Finset L)) :
    jumpMatrix F G = (if G = F then 1 else 0) +
      kingmanGenerator F G / (Coalescent.coalRate (roots F).card : ℝ) := by
  have hr : (Coalescent.coalRate (roots F).card : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Coalescent.coalRate_pos (by omega)))
  rw [jumpMatrix_apply_of_isForest hk, kingmanGenerator_apply_of_isForest]
  rw [Coalescent.coalRate_eq_choose] at hr ⊢
  push_cast at hr ⊢
  by_cases h : G = F
  · subst G
    simp [hF.self_not_mem_merges, hr]
  · by_cases hm : G ∈ Rhone.ADR11.merges F <;> simp [h, hm, one_div]

/-- Uses `lean4-adr11` by The-Anh Vu-Le. -/
theorem sum_jumpMatrix_card_roots_eq_blockJump {n : ℕ} {F : Finset (Finset L)}
    (hF : IsForest F) (hk : (roots F).card < n + 1) (j : Fin (n + 1)) :
    (∑ G ∈ univ.filter (fun G : Finset (Finset L) => (roots G).card = (j : ℕ)),
      jumpMatrix F G) =
    (Coalescent.blockChain n).jumpChain.P ⟨(roots F).card, hk⟩ j := by
  have he : (⟨(roots F).card, hk⟩ : Fin (n + 1)) = j ↔ (roots F).card = (j : ℕ) :=
    Fin.ext_iff
  by_cases ht : (roots F).card ≤ 1
  · have hr : (Coalescent.blockChain n).rate ⟨(roots F).card, hk⟩ = 0 := by
      rw [Coalescent.blockChain_rate, Coalescent.coalRate_eq_zero ht]
      norm_num
    simp [jumpMatrix, ht, Rhone.MarkovChain.RateChain.jumpChain_P,
      Rhone.MarkovChain.RateChain.jumpMatrix, hr, he]
  · have hpos : 2 ≤ (roots F).card := by omega
    have hr : (Coalescent.coalRate (roots F).card : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Coalescent.coalRate_pos (by omega)))
    simp_rw [jumpMatrix_eq_identity_add_generator hF hpos]
    rw [sum_add_distrib, sum_ite_eq', ← sum_div,
      sum_kingmanGenerator_card_roots_eq_blockQ hF hk j]
    simp only [mem_filter, mem_univ, true_and]
    rw [Rhone.MarkovChain.RateChain.jumpChain_P, Rhone.MarkovChain.RateChain.jumpMatrix,
      Coalescent.blockChain_rate, ite_eq_right hr, Coalescent.blockChain_Q]
    by_cases hj : (roots F).card = (j : ℕ)
    · have hfin := he.mpr hj
      rw [ite_eq_left hj, ite_eq_left hfin]
      have hq : Coalescent.blockQ n ⟨(roots F).card, hk⟩ j =
          -(Coalescent.coalRate (roots F).card : ℝ) := by
        subst j
        simp [Coalescent.blockQ]
      rw [hq]
      simp [hr]
    · rw [ite_eq_right hj, ite_eq_right (fun h => hj (he.mp h))]
      simp

end Rhone.Statistics.KingmanForest
