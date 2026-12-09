/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalLaplace
public import Rhone.MarkovChain.HouseOfCards.CriticalSurvival

/-! # Uniform finite-time survival at a critical effect menu -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem exists_census_critical_survival_le_weighted_div (hu : 0 < u) (hu' : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (htop : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ (N : ℕ) (hN : 0 < N) (t : ℕ) (x : CensusRoster N A),
      (censusChain ν a S u hN hν₀ hν hu₀ hu₁).survival (optimumFree N A) t x ≤
        k * ((N : ℝ) * weightedOptimumFrequency h x) / (1 + (t : ℝ)) := by
  let δ := b / (h none)^2
  let η := b*u*δ^2/8
  let a₀ := min (1/δ) (1/(2*η))
  let d := 1 / h none
  let m := min (1/a₀) η
  let k := 1 / (laplaceCountTest a₀ d * m)
  have hB : 0 < h none := hb.trans_le (hl _)
  have hδ : 0 < δ := div_pos hb (sq_pos_of_pos hB)
  have hη : 0 < η := div_pos (mul_pos (mul_pos hb hu) (pow_pos hδ _)) (by norm_num)
  have ha₀ : 0 < a₀ := lt_min (div_pos one_pos hδ)
    (div_pos one_pos (mul_pos (by norm_num) hη))
  have hd : 0 < d := div_pos one_pos hB
  have hm : 0 < m := lt_min (div_pos one_pos ha₀) hη
  have hG : 0 < laplaceCountTest a₀ d := laplaceCountTest_pos ha₀ hd
  refine ⟨k, div_pos one_pos (mul_pos hG hm), ?_⟩
  intro N hN t x
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let C' := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  have hbnds (y : CensusRoster N A) :
      0 ≤ F y ∧ (censusCount y none : ℝ) / h none ≤ F y := by
    dsimp only [F]
    rw [← weightedDrawCount_none_eq hN, ← drawCount_none_eq_censusCount]
    exact ⟨(weightedDrawCount_bounds h none b hb hl htop y).1,
      (weightedDrawCount_bounds h none b hb hl htop y).2.1⟩
  have hlive (y : CensusRoster N A) (hy : y ∈ (optimumFree N A)ᶜ) : d ≤ F y := by
    have hy' := mem_compl.1 hy
    rw [mem_optimumFree_iff, not_forall] at hy'
    obtain ⟨i, hi⟩ := hy'
    have hcount : 0 < censusCount y none := by
      unfold censusCount
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, not_not.mp hi⟩⟩
    have hcount' : (1 : ℝ) ≤ censusCount y none := by exact_mod_cast hcount
    exact (div_le_div_of_nonneg_right hcount' hB.le).trans (hbnds y).2
  have hηa : η * a₀ ≤ 1/2 := by
    have hh : a₀ ≤ 1 / (2 * η) := min_le_right _ _
    have he := (le_div_iff₀ (mul_pos (by norm_num) hη)).mp hh
    nlinarith only [he]
  have hstep (r : ℝ) (hr : 0 < r) (hra : r ≤ a₀) (y : CensusRoster N A) :
      C'.expect (fun z => laplaceCountTest r (F z)) y ≤
        laplaceCountTest (laplaceCountRateStep η r) (F y) := by
    have hrδ : r*δ ≤ 1 := (le_div_iff₀ hδ).mp (hra.trans (min_le_left _ _))
    have hrη : η*r ≤ 1 := (mul_le_mul_of_nonneg_left hra hη.le).trans
      (hηa.trans (by norm_num))
    exact census_critical_laplaceCountTest_expect_le ν a S u hν₀ hν hu₀ hu₁ hN hu'
      h b hb hl htop heig r hr.le hrδ hrη y
  have hprob := FinChain.survival_le_count_div_of_laplace_contraction C' (optimumFree N A)
    F (fun y => (hbnds y).1) d a₀ η hd ha₀ hη (hηa.trans_lt (by norm_num))
    hlive hstep t x
  have hlinear : m * (1 + (t : ℝ)) ≤ 1/a₀ + η*(t : ℝ) := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (Nat.cast_nonneg _))
  apply hprob.trans
  calc
    _ ≤ F x / (laplaceCountTest a₀ d * (m * (1 + (t : ℝ)))) :=
      div_le_div_of_nonneg_left (hbnds x).1 (mul_pos hG
        (mul_pos hm (by positivity))) (mul_le_mul_of_nonneg_left hlinear hG.le)
    _ = _ := by
      rw [← mul_assoc, ← div_div]
      unfold k
      ring

end Rhone.MarkovChain.HouseOfCards
