/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ThreeLineageJumps
public import Rhone.MarkovChain.TwoTypeAncestry.CountStationary

/-! # Positive scaled probability of two mergers in one two-type excursion -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Filter Finset MeasureTheory Matrix
open scoped Topology

noncomputable def threeLineageRareMass (N : ℕ) (w ρ ε : ℝ) : ℝ :=
  (binomRow N ε 1 * binomRow N (highChildProb N w ρ ε 1) 2 *
    binomRow N (highChildProb N w ρ ε 2) 0) * threeLineageMarkFactor N w ρ ε

theorem threeLineageRareMass_le_cylinder {N : ℕ} (h3 : 3 ≤ N)
    (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin (N + 1) → ℝ) (hu₀ : ∀ j, 0 ≤ u j)
    (hu : u ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = u) (huq : u 0 ≠ 0) :
    threeLineageRareMass N w ρ ε ≤
      ((chain (by omega) w ρ ε hw hρ hε
        ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse u hu₀ hu)).pathLaw
        initialThree).real {ω | ∀ i ≤ 3, ω i = threeLineageMark h3 i} := by
  let F := twoTypeCountChain N w ρ ε hw hρ hε
  let B := F.stationaryReverse u hu₀ hu
  let a := founderCount h3
  let b := twoHighCount h3
  have hbal (i j : Fin (N + 1)) : u i * B.P i j = u j * F.P j i :=
    F.mul_stationaryReverse hu₀ hu _ _
  have he : B.P 0 b * B.P b a * B.P a 0 = F.P 0 a * F.P a b * F.P b 0 := by
    apply mul_left_cancel₀ huq
    calc
      _ = (u 0 * B.P 0 b) * B.P b a * B.P a 0 := by ring
      _ = (u b * B.P b a) * F.P b 0 * B.P a 0 := by rw [hbal 0 b]; ring
      _ = (u a * B.P a 0) * F.P a b * F.P b 0 := by rw [hbal b a]; ring
      _ = _ := by rw [hbal a 0]; ring
  have h := threeLineageMark_cylinder_lower h3 w ρ ε hw hρ hε B
  change (B.P 0 b * B.P b a * B.P a 0) * threeLineageMarkFactor N w ρ ε ≤ _ at h
  rw [he] at h
  have hfirst : F.P 0 a = binomRow N ε 1 := by
    change binomRow N (highChildProb N w ρ ε 0) 1 = _
    rw [highChildProb_zero N w ρ ε]
  rw [hfirst] at h
  exact h

theorem tendsto_threeLineageRareMass_div_positive (w ρ ε : ℕ → ℝ)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ p > 0, Tendsto (fun N => threeLineageRareMass N (w N) (ρ N) (ε N) / ((N : ℝ) * ε N))
      atTop (𝓝 p) := by
  obtain ⟨q, hq, hqlim⟩ :=
    tendsto_threeLineageMarkFactor_positive w ρ ε hφ hr hwlim hρlim hc
  let a := r * ((1 : ℝ) * φ / (1 + 1 * φ))
  let b := r * ((2 : ℝ) * φ / (1 + 2 * φ))
  let p := (Real.exp (-a) * a ^ 2 / (2 : ℕ).factorial) *
    (Real.exp (-b) * b ^ 0 / (0 : ℕ).factorial) * q
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hp : 0 < p := by dsimp only [p]; positivity
  refine ⟨p, hp, ?_⟩
  have hfirst : Tendsto (fun N => binomRow N (ε N) 1 / ((N : ℝ) * ε N)) atTop (𝓝 1) := by
    have h := (tendsto_twoType_single_founder_given_exit hεpos hc).mul
      (tendsto_twoType_exit_div hεpos hc)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hεpos, eventually_ge_atTop 1] with N he hN
    have hne : 1 - (1 - ε N) ^ N ≠ 0 := ne_of_gt <|
      sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 he.2) (by linarith [he.1]) (by omega))
    field_simp
  have h12 := tendsto_twoTypeCountRow_poisson hφ hwlim hρlim hc 1 2
  have h20 := tendsto_twoTypeCountRow_poisson hφ hwlim hρlim hc 2 0
  have hd := ((hfirst.mul h12).mul h20).mul hqlim
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at hd
  have he : ∀ n, (((binomRow n (ε n) 1 / ((n : ℝ) * ε n)) *
          binomRow n (highChildProb n (w n) (ρ n) (ε n) 1) 2) *
        binomRow n (highChildProb n (w n) (ρ n) (ε n) 2) 0) *
          threeLineageMarkFactor n (w n) (ρ n) (ε n) =
      threeLineageRareMass n (w n) (ρ n) (ε n) / ((n : ℝ) * ε n) := by
    intro n
    unfold threeLineageRareMass
    ring
  simpa only [p, a, b, one_mul] using hd.congr he

end Rhone.MarkovChain.TwoTypeAugmented
