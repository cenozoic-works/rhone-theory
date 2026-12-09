/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalCensusMoments
public import Rhone.MarkovChain.HouseOfCards.CriticalWeightedCountTest
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryTracking

/-! # A reciprocal-test bound on the critical quasi-stationary survival deficit -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁
local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_quasiStationary_expect_eq_of_zero_extinct (g : CensusRoster N A → ℝ)
    (hzero : ∀ x ∈ optimumFree N A, g x = 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π) :
    (∑ x : LiveCensus N A, π x * (C).expect g x.val) =
      ρ * ∑ x : LiveCensus N A, π x * g x.val := by
  classical
  have hrestrict (x : LiveCensus N A) : (C).expect g x.val =
      ∑ y : LiveCensus N A, (K) x y * g y.val := by
    rw [FinChain.expect_apply, ← sum_add_sum_compl (optimumFree N A)]
    have hz : ∑ y ∈ optimumFree N A, (C).P x.val y * g y = 0 :=
      sum_eq_zero fun y hy => by rw [hzero y hy, mul_zero]
    rw [hz, zero_add, Finset.sum_subtype (optimumFree N A)ᶜ (fun _ => Iff.rfl)
      (fun y : CensusRoster N A => (C).P x.val y * g y)]
    rfl
  simp_rw [hrestrict, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, hπ.2.2.2]

theorem census_critical_quasiStationary_rate_ge_reciprocal (hu : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π)
    (L : ℝ) (hL : 0 < L) :
    let D := (h none - b) / b
    let R := (1 + D) * (1 + 2 * D) / b
    (1 - R / L) / (1 + D / (N : ℝ) + (1 + D / (N : ℝ)) * (1 / (N : ℝ)) * L) ≤ ρ := by
  classical
  let D := (h none - b) / b
  let R := (1 + D) * (1 + 2 * D) / b
  let r := (1 - R / L) / (1 + D / (N : ℝ) +
    (1 + D / (N : ℝ)) * (1 / (N : ℝ)) * L)
  let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let g (y : CensusRoster N A) := reciprocalCutoff L (f y)
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl none)) hb.le
  have hH (y : CensusRoster N A) : b ≤ ∑ j, censusFrequency y j * h j := calc
    _ = ∑ j, censusFrequency y j * b := by rw [← sum_mul, censusFrequency_sum hN y, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (censusFrequency_nonneg y j)
  have hf (y : CensusRoster N A) : 0 ≤ f y :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (censusFrequency_nonneg y none)
      (hb.le.trans (hH y)))
  have htop (y : CensusRoster N A) : f y ≤ (N : ℝ) / b := by
    have hfreq : censusFrequency y none ≤ 1 := by
      rw [← censusFrequency_sum hN y]
      exact single_le_sum (fun j _ => censusFrequency_nonneg y j) (mem_univ none)
    change (N : ℝ) * (censusFrequency y none / ∑ j, censusFrequency y j * h j) ≤ _
    calc
      _ ≤ (N : ℝ) * (1 / b) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hfreq (hb.le.trans (hH y))).trans
          (div_le_div_of_nonneg_left one_pos.le hb (hH y))) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hrow (y : CensusRoster N A) : r * g y ≤ (C).expect g y := by
    have hm := census_critical_weightedCount_moments ν a S u hν₀ hν hu₀ hu₁ hN hu
      h b hb hl hmax heig y
    dsimp at hm
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h := FinChain.critical_weightedCount_reciprocalCutoff_ge (C)
      f hf y (N : ℝ) b D 1 L hn hb hD one_pos.le hL (htop y)
    simp only [one_mul] at h
    exact h hm.1 hm.2.1 hm.2.2
  have hzero (y : CensusRoster N A) (hy : y ∈ optimumFree N A) : g y = 0 := by
    unfold g f weightedOptimumFrequency
    rw [censusFrequency_none_of_mem_optimumFree hy, zero_div, mul_zero, reciprocalCutoff_zero]
  let E := ∑ y : LiveCensus N A, π y * g y.val
  have hgp (y : LiveCensus N A) : 0 < g y.val := reciprocalCutoff_pos hL
    (mul_pos (by exact_mod_cast hN) (div_pos (censusFrequency_optimum_pos_of_live hN y)
      (hb.trans_le (hH y.val))))
  let y₀ : LiveCensus N A := ⟨fun _ => none, allOptimum_mem_liveCensus hN⟩
  have hE : 0 < E := sum_pos' (fun y _ => mul_nonneg (hπ.2.1 y).le (hgp y).le)
    ⟨y₀, mem_univ _, mul_pos (hπ.2.1 y₀) (hgp y₀)⟩
  change r ≤ ρ
  apply (mul_le_mul_iff_right₀ hE).1
  calc
    _ = ∑ y : LiveCensus N A, π y * (r * g y.val) := by
      unfold E; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ y : LiveCensus N A, π y * (C).expect g y.val :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow y.val) (hπ.2.1 y).le
    _ = _ := by
      rw [census_quasiStationary_expect_eq_of_zero_extinct ν a S u hν₀ hν hu₀ hu₁ hN g hzero hπ]
      exact mul_comm _ _

theorem census_critical_quasiStationary_survival_deficit_le (hu : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π) :
    let D := (h none - b) / b
    let R := (1 + D) * (1 + 2 * D) / b
    1 - ρ ≤ (R + D + (1 + D)) / Real.sqrt (N : ℝ) := by
  let L := Real.sqrt (N : ℝ)
  let D := (h none - b) / b
  let R := (1 + D) * (1 + 2 * D) / b
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ := one_pos.trans_le hN₁
  have hL : 0 < L := Real.sqrt_pos.2 hN₀
  have hL₁ : 1 ≤ L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN₁
  have hL₂ : L ^ 2 = N := Real.sq_sqrt hN₀.le
  have hLN : L ≤ N := by nlinarith [mul_nonneg (sub_nonneg.mpr hL₁) hL.le]
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl none)) hb.le
  have hR : 0 ≤ R := by unfold R; positivity
  let d := D / (N : ℝ) + (1 + D / (N : ℝ)) * (1 / (N : ℝ)) * L
  have hd : 0 ≤ d := by unfold d; positivity
  have hdmax : d ≤ (D + (1 + D)) / L := by
    have hlN : (1 / (N : ℝ)) * L = 1 / L := by
      field_simp [hN₀.ne', hL.ne']
      nlinarith
    have hsub : D / (N : ℝ) ≤ D := (div_le_iff₀ hN₀).2
      (by nlinarith [mul_nonneg hD (sub_nonneg.mpr hN₁)])
    calc
      _ = D / (N : ℝ) + (1 + D / (N : ℝ)) * (1 / L) := by
        unfold d; rw [mul_assoc, hlN]
      _ ≤ D / L + (1 + D) * (1 / L) :=
        add_le_add (div_le_div_of_nonneg_left hD hL hLN)
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsub) (by positivity))
      _ = _ := by ring
  have h := census_critical_quasiStationary_rate_ge_reciprocal ν a S u hν₀ hν hu₀ hu₁ hN hu
    h b hb hl hmax heig hπ L hL
  have h' : (1 - R / L) / (1 + d) ≤ ρ := by
    simpa only [D, R, d, add_assoc] using h
  have hden : 0 < 1 + d := add_pos_of_pos_of_nonneg one_pos hd
  have hh := (div_le_iff₀ hden).1 h'
  have hp : ρ ≤ 1 := (census_quasiStationary_rate_le ν a S u hN hν₀ hν hu₀ hu₁ hπ).trans
    (sub_le_self 1 (pow_nonneg hu₀ _))
  have hdm := mul_le_mul_of_nonneg_right hp hd
  change 1 - ρ ≤ (R + D + (1 + D)) / L
  linarith [show (R + D + (1 + D)) / L = R / L + (D + (1 + D)) / L by ring]

end Rhone.MarkovChain.HouseOfCards
