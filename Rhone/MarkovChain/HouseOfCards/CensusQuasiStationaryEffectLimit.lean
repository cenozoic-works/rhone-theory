/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusGlobalTracking
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryExcess
public import Rhone.MarkovChain.HouseOfCards.EffectFaceThreshold
public import Rhone.MarkovChain.HouseOfCards.OptimumEffectUniformAttraction

/-! # The live quasi-stationary limit at and below the optimum threshold -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]

variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

theorem tendsto_census_quasiStationary_effect_frequency
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u ≤ 0)
    (r : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (r n) (π n)) :
    ∃ (ρ : ℝ) (p : A → ℝ),
      IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) ρ p ∧
      Tendsto (fun n : ℕ => ∑ x : LiveCensus (n+1) A, π n x *
        finiteArrayL1 (censusFrequency x.val) (Option.elim' 0 p)) atTop (𝓝 0) := by
  classical
  have hne : (univ : Finset A).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hν
    norm_num at hν
  obtain ⟨i₀, _⟩ := hne
  let : Nonempty A := ⟨i₀⟩
  let G := effectFaceMatrix ν a S u
  have hG := effectFaceMatrix_pos ν a S u hu hu₁ hνpos
  have hrow (i : A) : ∑ j, G i j ≤ 1 := by
    unfold G
    rw [effectFaceMatrix_sum_row ν a S u hν₀ hν hu₀ hu₁]
    exact fitness_le_one a S hS _
  obtain ⟨ρ, p, hp⟩ := exists_isPositiveMatrixEigenlaw G hG 1 hrow
  have hr : ρ ≤ 1 := calc
    ρ = ∑ j, ρ * p j := by rw [← mul_sum, hp.2.2.1, mul_one]
    _ = ∑ j, ∑ i, p i * G i j := sum_congr rfl fun j _ => (hp.2.2.2 j).symm
    _ = ∑ i, p i * ∑ j, G i j := by simp_rw [mul_sum]; exact sum_comm
    _ ≤ ∑ i, p i := sum_le_sum fun i _ => mul_le_of_le_one_right (hp.2.1 i).le (hrow i)
    _ = 1 := hp.2.2.1
  have hcr := (effectFace_rate_ge_optimum_iff ν a S u hS hu hu' hν hνpos ha hp).2 hα
  let g (ij : A × A) := G ij.1 ij.2
  obtain ⟨ij, _, hij⟩ := exists_min_image univ g ⟨(i₀,i₀), mem_univ _⟩
  let d := min (1/2 : ℝ) (g ij)
  have hd : 0 < d := lt_min (by norm_num) (hG ij.1 ij.2)
  have hd₁ : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hfloor (i j : A) : d ≤ G i j := (min_le_right _ _).trans (hij (i,j) (mem_univ _))
  obtain ⟨H, B, _, _, hclose⟩ := exists_optimumEffect_normalized_power_l1_le
    G hp hr hd hd₁ hfloor hrow (1-u) u (sub_pos.mpr hu') hcr hu ν hν₀ hν
  let w := fitness a S
  obtain ⟨j, _, hj⟩ := exists_min_image univ w ⟨none, mem_univ _⟩
  let b := w j
  have hb : 0 < b := fitness_pos a S j
  have hfitness (i : Option A) : b ≤ fitness a S i := hj i (mem_univ _)
  have hninv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => 1 / (4 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hInv := hninv.const_mul (1 / 4 : ℝ)
    simp only [mul_zero] at hInv
    apply hInv.congr
    intro n
    simp [one_div, _root_.mul_inv_rev, mul_comm]
  have hst : Tendsto (fun n : ℕ => Real.sqrt (1 / (4 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hn
    rw [Real.sqrt_zero] at hcomp
    exact hcomp.congr fun _ => rfl
  refine ⟨ρ, p, hp, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans_le (sum_nonneg fun x _ =>
      mul_nonneg ((hπ n).2.1 x).le (sum_nonneg fun j _ => abs_nonneg _))
  · intro ε hε
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hd₁.le) (by linarith : 1-d < 1)).const_mul H
    have hinv : Tendsto (fun t : ℕ => B / (t : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_nhds_zero_nat).const_mul B
    have hBias := hpow.add hinv
    simp only [mul_zero, add_zero] at hBias
    obtain ⟨t, ht', htε⟩ :=
      ((eventually_ge_atTop (1 : ℕ)).and (hBias.eventually_lt_const (half_pos hε))).exists
    have ht : 0 < t := Nat.succ_le_iff.1 ht'
    let r₀ := 1 - Real.exp (-(1-u))
    have htrackLim := (((hst.const_mul (Fintype.card (Option A) : ℝ)).mul_const
      (∑ j ∈ range t, (2/b)^j)).div_const (r₀^t))
    simp only [mul_zero, zero_mul, zero_div] at htrackLim
    filter_upwards [htrackLim.eventually_lt_const (half_pos hε)] with n hnε
    have hbound := census_quasiStationary_l1_le_bias_add_tracking ν a S u
      (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁ hS hu' (hπ n) (Option.elim' 0 p) t
      (H * (1-d)^t + B / (t : ℝ))
      ((Fintype.card (Option A) : ℝ) * Real.sqrt (1/(4*((n+1 : ℕ) : ℝ))) *
        ∑ j ∈ range t, (2/b)^j)
      (fun x => by
        have hx₀ := censusFrequency_nonneg x.val
        have hx := censusFrequency_sum (Nat.zero_lt_succ n) x.val
        rw [mutationSelection_iterate_eq_optimumEffectPower ν a S u hν₀ hν hu₀ hu₁ _ hx₀ hx]
        exact hclose _ hx₀ hx t ht)
      (fun x => census_expectN_full_tracking_le ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁
        hS b hb hfitness t x.val)
    change _ < ε
    exact hbound.trans_lt (by
      change H * (1-d)^t + B / (t : ℝ) < ε/2 at htε
      change _ / r₀^t < ε/2 at hnε
      dsimp [r₀] at hnε
      linarith)

end Rhone.MarkovChain.HouseOfCards
