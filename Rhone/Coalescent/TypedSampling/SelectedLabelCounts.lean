/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocusGenealogy.SelectedLabels
public import Rhone.Coalescent.TwoLocusCountLumping

/-! # Initial lineage counts for separate selected-label sets -/

@[expose] public section

namespace Rhone.Coalescent.IntervalCounts

open Finset TwoLocusGenealogy Rhone.LinearAlgebra.Recursion

variable {n : ℕ}

private def restrictedSingleton (A B : Finset (Fin n)) (i : Fin n) : Lin n :=
  restrictLin A B ({i}, {i})

private theorem restrictedSingleton_type (A B : Finset (Fin n)) (i : Fin n) :
    linType (restrictedSingleton A B i) = (decide (i ∈ A), decide (i ∈ B)) := by
  have h (S : Finset (Fin n)) : (({i} : Finset (Fin n)) ∩ S).Nonempty ↔ i ∈ S := by
    simp [Finset.Nonempty]
  simp [linType, restrictedSingleton, restrictLin, h]

private theorem restrictedSingleton_visible (A B : Finset (Fin n)) (i : Fin n) :
    restrictedSingleton A B i ≠ (∅, ∅) ↔ i ∈ A ∪ B := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [restrictedSingleton, restrictLin, Finset.singleton_inter_of_mem,
      Finset.singleton_inter_of_notMem, ha, hb]

private theorem restrictState_full_eq_image (A B : Finset (Fin n)) :
    restrictState A B (fullState n) = (A ∪ B).image (restrictedSingleton A B) := by
  ext u
  rw [mem_restrictState, Finset.mem_image]
  constructor
  · rintro ⟨hu, p, hp, rfl⟩
    obtain ⟨i, rfl⟩ := mem_fullState.mp hp
    exact ⟨i, (restrictedSingleton_visible A B i).mp hu, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(restrictedSingleton_visible A B i).mpr hi, ({i}, {i}), mem_fullState.mpr ⟨i, rfl⟩, rfl⟩

private theorem restrictedSingleton_inj (A B : Finset (Fin n)) :
    Set.InjOn (restrictedSingleton A B) (↑(A ∪ B) : Set (Fin n)) := by
  intro a ha b _ hab
  have he : (({a}, {a}) : Lin n) = ({b}, {b}) :=
    restrictLin_injOn (fullState_wf (n := n)) (mem_fullState.mpr ⟨a, rfl⟩)
      (mem_fullState.mpr ⟨b, rfl⟩) ((restrictedSingleton_visible A B a).mpr ha) hab
  exact singleton_pair_injective he

theorem astCounts_restrictState_full (A B : Finset (Fin n)) :
    astCounts (restrictState A B (fullState n)) =
      ((A \ B).card, (B \ A).card, (A ∩ B).card) := by
  classical
  rw [restrictState_full_eq_image]
  unfold astCounts linCount
  simp only [Finset.sum_image (restrictedSingleton_inj A B)]
  simp only [restrictedSingleton_type, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
  simp only [← Finset.card_filter]
  refine ⟨congrArg Finset.card ?_, congrArg Finset.card ?_, congrArg Finset.card ?_⟩ <;>
    ext i <;> simp <;> tauto

theorem astCounts_restrictState_full_pair (A B : Finset (Fin n))
    (hA : A.card = 2) (hB : B.card = 2) :
    astCounts (restrictState A B (fullState n)) =
      (2 - (A ∩ B).card, 2 - (A ∩ B).card, (A ∩ B).card) := by
  rw [astCounts_restrictState_full, Finset.card_sdiff, Finset.card_sdiff,
    hA, hB, Finset.inter_comm B A]

theorem astCounts_restrictState_full_same_pair (A : Finset (Fin n)) (hA : A.card = 2) :
    astCounts (restrictState A A (fullState n)) = (0, 0, 2) := by
  rw [astCounts_restrictState_full_pair A A hA hA]
  simp [hA]

theorem astCounts_restrictState_full_crossed_three (A B : Finset (Fin 3))
    (hA : A.card = 2) (hB : B.card = 2) (hAB : A ≠ B) :
    astCounts (restrictState A B (fullState 3)) = (1, 1, 1) := by
  have hsum := Finset.card_union_add_card_inter A B
  have hupper : (A ∪ B).card ≤ 3 := Finset.card_le_univ _
  have hsub : (A ∩ B).card ≤ 2 := hA ▸ Finset.card_le_card Finset.inter_subset_left
  have hne : (A ∩ B).card ≠ 2 := by
    intro he
    apply hAB
    have h₁ : A ∩ B = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h₂ : A ∩ B = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h₁.symm.trans h₂
  have hk : (A ∩ B).card = 1 := by omega
  rw [astCounts_restrictState_full_pair A B hA hB, hk]

theorem cfg_restrictState_full_mA {KA KB : ℕ} (σ : Fin n → Fin KA)
    (τ : Fin n → Fin KB) (A B : Finset (Fin n)) (i : Fin KA) :
    (cfg σ τ (restrictState A B (fullState n))).mA i =
      ∑ k ∈ A, if σ k = i then 1 else 0 := by
  classical
  have hloc (k : Fin n) :
      uA σ (restrictedSingleton A B k) i +
        (∑ j, uC σ τ (restrictedSingleton A B k) i j) =
          if k ∈ A then if σ k = i then 1 else 0 else 0 := by
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> by_cases hc : σ k = i <;>
      simp [uA, uC, IsA, IsC, restrictedSingleton, restrictLin, ha, hb, hc,
        Finset.singleton_inter_of_mem, Finset.singleton_inter_of_notMem]
  rw [restrictState_full_eq_image]
  simp only [Config.mA, Config.cRow, cfg_a, cfg_c, cfgA, cfgC, Finset.sum_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_image (restrictedSingleton_inj A B)]
  simp_rw [hloc]
  rw [← Finset.sum_filter]
  have he : ((A ∪ B).filter fun k => k ∈ A) = A := by
    ext k
    simp
  rw [he]

theorem cfg_restrictState_full_mB {KA KB : ℕ} (σ : Fin n → Fin KA)
    (τ : Fin n → Fin KB) (A B : Finset (Fin n)) (i : Fin KB) :
    (cfg σ τ (restrictState A B (fullState n))).mB i =
      ∑ k ∈ B, if τ k = i then 1 else 0 := by
  classical
  have hloc (k : Fin n) :
      uB τ (restrictedSingleton A B k) i +
        (∑ j, uC σ τ (restrictedSingleton A B k) j i) =
          if k ∈ B then if τ k = i then 1 else 0 else 0 := by
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> by_cases hc : τ k = i <;>
      simp [uB, uC, IsB, IsC, restrictedSingleton, restrictLin, ha, hb, hc,
        Finset.singleton_inter_of_mem, Finset.singleton_inter_of_notMem]
  rw [restrictState_full_eq_image]
  simp only [Config.mB, Config.cCol, cfg_b, cfg_c, cfgB, cfgC, Finset.sum_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_image (restrictedSingleton_inj A B)]
  simp_rw [hloc]
  rw [← Finset.sum_filter]
  have he : ((A ∪ B).filter fun k => k ∈ B) = B := by
    ext k
    simp
  rw [he]

theorem restrictState_full_clean {KA KB : ℕ} (σ : Fin n → Fin KA) (τ : Fin n → Fin KB)
    (A B : Finset (Fin n)) : Clean σ τ (restrictState A B (fullState n)) := by
  intro p hp
  obtain ⟨_, q, hq, rfl⟩ := mem_restrictState.mp hp
  obtain ⟨i, rfl⟩ := mem_fullState.mp hq
  constructor
  · intro x hx y hy
    rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1,
      Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1]
  · intro x hx y hy
    rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1,
      Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1]

theorem cfg_restrictState_full_sizes {KA KB : ℕ} (σ : Fin n → Fin KA) (τ : Fin n → Fin KB)
    (A B : Finset (Fin n)) :
    let ξ := cfg σ τ (restrictState A B (fullState n))
    ξ.nA = A.card ∧ ξ.nB = B.card ∧ ξ.t = (A ∩ B).card := by
  have hc := restrictState_full_clean σ τ A B
  have hA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  dsimp only
  rw [nA_cfg hc, nB_cfg hc, t_cfg hc, na_eq_astCounts, nb_eq_astCounts, tt_eq_astCounts,
    astCounts_restrictState_full, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm B A]
  change A.card - (A ∩ B).card + (A ∩ B).card = A.card ∧
    B.card - (A ∩ B).card + (A ∩ B).card = B.card ∧ (A ∩ B).card = (A ∩ B).card
  exact ⟨by omega, by omega, rfl⟩

end Rhone.Coalescent.IntervalCounts
