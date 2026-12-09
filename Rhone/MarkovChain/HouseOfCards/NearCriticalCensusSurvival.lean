/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.NearCriticalCensusMoments
public import Rhone.MarkovChain.HouseOfCards.GrowthReciprocalCountTest
public import Rhone.MarkovChain.HouseOfCards.CriticalSurvival
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryTracking

/-! # A reciprocal-test bound on the perturbed quasi-stationary survival deficit -/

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

theorem census_defect_quasiStationary_rate_ge_reciprocal
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      r * h i + if i = none then d else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π)
    (L : ℝ) (hL : 0 < L) :
    let D := (h none - b) / b
    let m := (1 - u) / r
    let a := m / (1 + D / (N : ℝ))
    let R := (1 + D) * (1 / b + 2 * D * (m / b))
    (1 - R / L) * (a / max 1 (a + ((d / r) / (N : ℝ)) * L)) ≤ ρ := by
  classical
  let D := (h none - b) / b
  let m := (1 - u) / r
  let k := m / (1 + D / (N : ℝ))
  let R := (1 + D) * (1 / b + 2 * D * (m / b))
  let q := (1 - R / L) * (k / max 1 (k + ((d / r) / (N : ℝ)) * L))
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
  have hrow (y : CensusRoster N A) : q * g y ≤ (C).expect g y := by
    have hm := census_defect_weightedCount_moments ν a S u hν₀ hν hu₀ hu₁ hN
      h b hb hl hmax r d hr hd heig y
    dsimp only at hm
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact FinChain.growth_weightedCount_reciprocalCutoff_ge (C)
      f hf y (N : ℝ) b D m (d / r) L hn hb hD (div_nonneg (sub_nonneg.mpr hu₁) hr.le)
      (div_nonneg hd hr.le) hL (htop y) hm.1 hm.2.1 hm.2.2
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
  change q ≤ ρ
  apply (mul_le_mul_iff_right₀ hE).1
  calc
    _ = ∑ y : LiveCensus N A, π y * (q * g y.val) := by
      unfold E; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ y : LiveCensus N A, π y * (C).expect g y.val :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow y.val) (hπ.2.1 y).le
    _ = _ := by
      rw [census_quasiStationary_expect_eq_of_zero_extinct ν a S u hν₀ hν hu₀ hu₁ hN g hzero hπ]
      exact mul_comm _ _


theorem census_defect_quasiStationary_survival_deficit_le
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      r * h i + if i = none then d else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π)
    (E Q : ℝ) (hE : 0 ≤ E) (hQ : d / r ≤ Q)
    (hwindow : |(1 - u) / r - 1| ≤ E / Real.sqrt (N : ℝ)) :
    let D := (h none - b) / b
    let R := (1 + D) * (1 / b + 2 * D * (((1 - u) / r) / b))
    1 - ρ ≤ (R + E + D * (1 + E) + Q) / Real.sqrt (N : ℝ) := by
  let L := Real.sqrt (N : ℝ)
  let D := (h none - b) / b
  let m := (1 - u) / r
  let κ := d / r
  let R := (1 + D) * (1 / b + 2 * D * (m / b))
  let k := m / (1 + D / (N : ℝ))
  let H := max 1 (k + κ / L)
  let g := k / H
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hL : 1 ≤ L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN₁
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hL₂ : L ^ 2 = (N : ℝ) := Real.sq_sqrt hN₀.le
  have hLN : L ≤ (N : ℝ) := by
    nlinarith only [hL₂, mul_nonneg (sub_nonneg.mpr hL) hLp.le]
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hu₁) hr.le
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl _)) hb.le
  have hκ : 0 ≤ κ := div_nonneg hd hr.le
  have hQ₀ : 0 ≤ Q := hκ.trans hQ
  have hR : 0 ≤ R := by unfold R; positivity
  have hB : 1 ≤ 1 + D / (N : ℝ) := le_add_of_nonneg_right (div_nonneg hD hN₀.le)
  have hBp : 0 < 1 + D / (N : ℝ) := zero_lt_one.trans_le hB
  have ha : 0 ≤ k := div_nonneg hm hBp.le
  have ham : k ≤ m := div_le_self hm hB
  have hU : m ≤ 1 + E := by
    have hw : |m - 1| ≤ E / L := hwindow
    have h := (le_abs_self (m - 1)).trans (hw.trans (div_le_self hE hL))
    linarith only [h]
  have hV : 1 - m ≤ E / L := by
    have hh := (abs_le.mp hwindow).1
    change -(E / L) ≤ m - 1 at hh
    linarith only [hh]
  have hgap : m - k ≤ D * (1 + E) / L := calc
    _ = (D / (N : ℝ)) * k := by
      have ht := div_mul_cancel₀ m hBp.ne'
      change k * (1 + D / (N : ℝ)) = m at ht
      nlinarith only [ht]
    _ ≤ (D / (N : ℝ)) * (1 + E) :=
      mul_le_mul_of_nonneg_left (ham.trans hU) (div_nonneg hD hN₀.le)
    _ = (D * (1 + E)) / (N : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hD (by positivity)) hLp hLN
  have hH : 1 ≤ H := le_max_left _ _
  have hHp := zero_lt_one.trans_le hH
  have hHa : k ≤ H := (le_add_of_nonneg_right (div_nonneg hκ hLp.le)).trans (le_max_right _ _)
  have hg : g ≤ 1 := (div_le_one hHp).mpr hHa
  have hsmall : 1 - g ≤ (E + D * (1 + E) + Q) / L := by
    have hC : (1 : ℝ) - k ≤ (E + D * (1 + E) + Q) / L := by
      have h := div_nonneg hQ₀ hLp.le
      simp only [add_div]
      linarith only [hV, hgap, h]
    have hQ' : κ / L ≤ (E + D * (1 + E) + Q) / L := by
      apply div_le_div_of_nonneg_right _ hLp.le
      linarith [mul_nonneg hD (by positivity : 0 ≤ 1 + E)]
    have hu : H - k ≤ (E + D * (1 + E) + Q) / L := by
      unfold H
      rw [← max_sub_sub_right]
      simp only [add_sub_cancel_left]
      exact max_le hC hQ'
    calc
      _ = (H - k) / H := by unfold g; rw [sub_div, div_self hHp.ne']
      _ ≤ H - k := div_le_self (sub_nonneg.mpr hHa) hH
      _ ≤ _ := hu
  have hs := census_defect_quasiStationary_rate_ge_reciprocal ν a S u hν₀ hν hu₀ hu₁ hN
    h b hb hl hmax r d hr hd heig hπ L hLp
  have hκL : (κ / (N : ℝ)) * L = κ / L := by
    rw [← hL₂, pow_two, ← div_div, div_mul_cancel₀ _ hLp.ne']
  have hs' : (1 - R / L) * g ≤ ρ := by
    change (1 - R / L) * (k / max 1 (k + (κ / (N : ℝ)) * L)) ≤ ρ at hs
    rwa [hκL] at hs
  have hh := mul_le_of_le_one_right (div_nonneg hR hLp.le) hg
  change 1 - ρ ≤ (R + E + D * (1 + E) + Q) / L
  have hs'' : g - R / L * g ≤ ρ := by simpa only [sub_mul, one_mul] using hs'
  simp only [add_div] at hsmall ⊢
  linarith only [hs'', hsmall, hh]

end Rhone.MarkovChain.HouseOfCards
