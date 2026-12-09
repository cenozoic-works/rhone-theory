/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryConcentration

/-! # Large-census limit of the quasi-stationary empirical distribution -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

omit [DecidableEq A] in
include hν in
private theorem exists_persistence_factor (hS : 0 < S) (hu : 0 < u)
    (hνpos : ∀ i, 0 < ν i) (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u) :
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ ∀ i, Real.exp (-2 * (1 * u * ν i *
      censusTrapFrequencyFloor ν a S u 1 / (1 + effectRatioUpper ν a S u 1 i)) ^ 2) ≤ z := by
  let R := effectRatioUpper ν a S u 1
  have hR (i : A) : 0 ≤ R i := mul_nonneg (div_nonneg (by norm_num) hα.le)
    (equilibrium_some_pos ν a S u hS hu hνpos ha i).le
  let m := censusTrapFrequencyFloor ν a S u 1
  have hm : 0 < m := by
    unfold m censusTrapFrequencyFloor
    change 0 < 1 / (1 + ∑ i, R i)
    exact div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hR i))
  let f (i : A) := Real.exp (-2 * (1 * u * ν i * m / (1 + R i)) ^ 2)
  have hf (i : A) : f i < 1 := by
    have hi := div_pos (mul_pos (mul_pos (mul_pos one_pos hu) (hνpos i)) hm)
      (add_pos_of_pos_of_nonneg one_pos (hR i))
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hi 2))
  have hne : (univ : Finset A).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, _, hi⟩ := exists_max_image univ f hne
  exact ⟨f i, Real.exp_nonneg _, hf i, fun j => hi j (mem_univ _)⟩

theorem tendsto_census_quasiStationary_frequency
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u)
    (r : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (r n) (π n)) :
    Tendsto (fun n : ℕ => ∑ x : LiveCensus (n + 1) A, π n x *
      finiteArrayL1 (censusFrequency x.val) (equilibrium ν a S u)) atTop (𝓝 0) := by
  classical
  let w := fitness a S
  obtain ⟨i, _, hi⟩ := exists_min_image univ w ⟨none, mem_univ _⟩
  let b := w i
  have hb : 0 < b := fitness_pos a S i
  have hfitness (j : Option A) : b ≤ fitness a S j := hi j (mem_univ _)
  obtain ⟨z, hz, hz₁, hfac⟩ := exists_persistence_factor ν a S u hν hS hu hνpos ha hα
  let c := (1 - u) / b
  have hc : 0 < c := div_pos (sub_pos.mpr hu') hb
  let ε := (1 - z) / (2 * c)
  have hε : 0 < ε := div_pos (sub_pos.mpr hz₁) (mul_pos (by norm_num) hc)
  let d := 1 - c * ε
  have hd : d = (1 + z) / 2 := by
    dsimp [d, ε]
    field_simp [hc.ne']
    ring
  have hzd : z < d := by rw [hd]; linarith
  have hd₀ := hz.trans_lt hzd
  obtain ⟨B, θ, hB, hθ, hθ₁, hclose⟩ :=
    exists_full_iterate_l1_bound_of_optimum_pos ν a S u hν hS hu hu' hνpos ha hα ε hε
  let M := (Fintype.card A : ℝ)
  have hrlow (n : ℕ) : 1 - r n ≤ M * z ^ (n + 1) :=
    census_quasiStationary_loss_le_mul_pow ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁
      1 z (by norm_num) hS ha hα hfac (hπ n)
  have hrhi (n : ℕ) : r n ≤ 1 := (census_quasiStationary_rate_le ν a S u
    (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁ (hπ n)).trans (sub_le_self 1 (pow_nonneg hu₀ _))
  have hzlim : Tendsto (fun n : ℕ => M * z ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hz hz₁).comp
        (tendsto_add_atTop_nat 1)).const_mul M
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hlo := hconst.sub hzlim
    simp only [sub_zero] at hlo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => by linarith [hrlow n]) hrhi
  have hfrac (n : ℕ) : (1 - r n) / d ^ (n + 1) ≤ M * (z / d) ^ (n + 1) := by
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hrlow n) (pow_nonneg hd₀.le _)
  have hfraclim : Tendsto (fun n : ℕ => 2 * (M * (z / d) ^ (n + 1))) atTop (𝓝 0) := by
    have hdiv := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hz hd₀.le)
      ((div_lt_one hd₀).2 hzd)
    have hsmall := (((hdiv.comp (tendsto_add_atTop_nat 1)).const_mul M).const_mul (2 : ℝ))
    simpa only [mul_zero, Function.comp_apply] using hsmall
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
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans_le (sum_nonneg fun x _ =>
      mul_nonneg ((hπ n).2.1 x).le (sum_nonneg fun j _ => abs_nonneg _))
  · intro η hη
    have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ₁).const_mul B
    rw [mul_zero] at hdec
    obtain ⟨t, ht⟩ := (hdec.eventually_lt_const hη).exists
    let E (n : ℕ) := (Fintype.card (Option A) : ℝ) * Real.sqrt
      (1 / (4 * ((n + 1 : ℕ) : ℝ))) * (∑ j ∈ range t, (2 / b) ^ j)
    have hE : Tendsto E atTop (𝓝 0) := by
      simpa only [E, mul_zero, zero_mul] using
        (hst.const_mul (Fintype.card (Option A) : ℝ)).mul_const (∑ j ∈ range t, (2 / b) ^ j)
    have hden := hrlim.pow t
    simp only [one_pow] at hden
    have hsum := (hE.add_const (B * θ ^ t)).add hfraclim
    simp only [zero_add, add_zero] at hsum
    have hlimit := hsum.div hden one_ne_zero
    simp only [div_one] at hlimit
    filter_upwards [hlimit.eventually_lt_const ht] with n hsmall
    have htrack := census_quasiStationary_l1_tracking_le ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) hS b hb hfitness (hπ n) (equilibrium ν a S u)
      (equilibrium_nonneg ν a S u hν₀ hS ha hu₀ hα.le) (equilibrium_total ν a S u)
      ε hd₀ t (B * θ ^ t) (mul_nonneg hB (pow_nonneg hθ _))
      (fun f hf₀ hf hεf => hclose f hf₀ hf hεf t)
    have hupper := htrack.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hfrac n) (by norm_num)))
    exact ((le_div_iff₀ (pow_pos (hπ n).1 _)).2 (by
      rw [mul_comm]
      exact hupper)).trans_lt hsmall

end Rhone.MarkovChain.HouseOfCards
