/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.PairedResidualRates

/-! # Comparing two rows from equal family incidence rates -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset

variable {S F : Type*} [Fintype S] [DecidableEq S] [Finite F] [DecidableEq F]

theorem pairedResidualRate_le_of_family_incidence (A B : RateChain S) (x : S)
    (families : S → Finset F) (hx : families x = ∅)
    (hA : ∀ y, y ≠ x → families y = ∅ → A.Q x y = 0)
    (hB : ∀ y, y ≠ x → (families y).card ≠ 1 → B.Q x y = 0)
    (hinj : ∀ y z, (families y).card = 1 → families y = families z → y = z)
    (hInc : ∀ a : F, (∑ y with a ∈ families y, A.Q x y) =
      ∑ y with a ∈ families y, B.Q x y) :
    pairedResidualRate A B x ≤
      ∑ y, if 2 ≤ (families y).card then ((families y).card : ℝ) * A.Q x y else 0 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let a (y : S) : ℝ := if y = x then 0 else A.Q x y
  let b (y : S) : ℝ := if y = x then 0 else B.Q x y
  let m (y : S) := (families y).card
  have ha_def (y : S) : a y = if y = x then 0 else A.Q x y := rfl
  have hb_def (y : S) : b y = if y = x then 0 else B.Q x y := rfl
  have ha (y : S) : 0 ≤ a y := by
    by_cases hy : y = x
    · simp [a, hy]
    · rw [ha_def, ite_eq_right hy]
      exact A.off_diag_nonneg x y (Ne.symm hy)
  have ha0 (y : S) (hy : m y = 0) : a y = 0 := by
    by_cases he : y = x
    · simp [a, he]
    · rw [ha_def, ite_eq_right he, hA y he (card_eq_zero.mp hy)]
  have hb0 (y : S) (hy : m y ≠ 1) : b y = 0 := by
    by_cases he : y = x
    · simp [b, he]
    · rw [hb_def, ite_eq_right he, hB y he hy]
  have hInc' (c : F) : (∑ y with c ∈ families y, a y) = ∑ y with c ∈ families y, b y := by
    have hn (y : S) (hy : y ∈ univ.filter (fun y => c ∈ families y)) : y ≠ x := by
      intro he
      have h := (mem_filter.1 hy).2
      rw [he, hx] at h
      exact notMem_empty _ h
    calc
      _ = ∑ y with c ∈ families y, A.Q x y :=
        sum_congr rfl (fun y hy => ite_eq_right (hn y hy))
      _ = ∑ y with c ∈ families y, B.Q x y := hInc c
      _ = _ := (sum_congr rfl (fun y hy => ite_eq_right (hn y hy))).symm
  have hOne (y : S) (hy : m y = 1) : a y ≤ b y := by
    obtain ⟨c, hc⟩ := card_eq_one.mp hy
    have hmem : c ∈ families y := by rw [hc]; exact mem_singleton_self _
    have hSum : (∑ z with c ∈ families z, b z) = b y := by
      apply sum_eq_single_of_mem y (mem_filter.2 ⟨mem_univ _, hmem⟩)
      intro z hz hne
      apply hb0
      intro hz₁
      obtain ⟨d, hd⟩ := card_eq_one.mp hz₁
      have hc' := (mem_filter.1 hz).2
      rw [hd, mem_singleton] at hc'
      exact hne (hinj y z hy (hc.trans (hc' ▸ hd).symm)).symm
    rw [← hSum, ← hInc']
    exact single_le_sum (fun z _ => ha z) (mem_filter.2 ⟨mem_univ _, hmem⟩)
  have hMass : (∑ y, (m y : ℝ) * a y) = ∑ y, (m y : ℝ) * b y := by
    have he (q : S → ℝ) :
        (∑ c : F, ∑ y with c ∈ families y, q y) = ∑ y, (m y : ℝ) * q y := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [← he a, ← he b]
    exact sum_congr rfl (fun c _ => hInc' c)
  have hLeft (y : S) : leftResidualRate A B x y = a y - min (a y) (b y) := by
    by_cases hy : y = x <;> simp [leftResidualRate, a, b, hy]
  have hRight (y : S) : leftResidualRate B A x y = b y - min (a y) (b y) := by
    by_cases hy : y = x <;> simp [leftResidualRate, a, b, hy, min_comm (B.Q x y)]
  let W (y : S) : ℝ := if 2 ≤ m y then (m y : ℝ) * a y else 0
  have hWdef (y : S) : W y = if 2 ≤ m y then (m y : ℝ) * a y else 0 := rfl
  have hW : (∑ y, W y) =
      ∑ y, if 2 ≤ (families y).card then ((families y).card : ℝ) * A.Q x y else 0 := by
    apply sum_congr rfl
    intro y _
    by_cases hy : y = x
    · subst y
      simp [W, m, hx]
    · simp [W, a, hy, m]
  rw [← hW, pairedResidualRate]
  apply max_le
  · apply sum_le_sum
    intro y _
    rw [hLeft]
    by_cases h₂ : 2 ≤ m y
    · rw [hWdef, ite_eq_left h₂, hb0 y (by omega), min_eq_right (ha y), sub_zero]
      exact le_mul_of_one_le_left (ha y) (by exact_mod_cast (by omega : 1 ≤ m y))
    · rw [hWdef, ite_eq_right h₂]
      by_cases h₁ : m y = 1
      · rw [min_eq_left (hOne y h₁), sub_self]
      · have h₀ : m y = 0 := by omega
        rw [ha0 y h₀, hb0 y h₁, min_self, sub_self]
  · have he (y : S) :
        leftResidualRate B A x y = (m y : ℝ) * b y - (m y : ℝ) * a y + W y := by
      rw [hRight]
      by_cases h₁ : m y = 1
      · rw [min_eq_left (hOne y h₁), h₁]
        have h : ¬ 2 ≤ m y := by omega
        rw [hWdef, ite_eq_right h]
        norm_num
      · rw [hb0 y h₁, min_eq_right (ha y)]
        by_cases h₂ : 2 ≤ m y
        · rw [hWdef, ite_eq_left h₂]
          ring
        · have h₀ : m y = 0 := by omega
          rw [hWdef, ite_eq_right h₂, h₀]
          norm_num
    simp only [he, sum_add_distrib, sum_sub_distrib, hMass, sub_self, zero_add, le_refl]

end Rhone.MarkovChain.RateChain
