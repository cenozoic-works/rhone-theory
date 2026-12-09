/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.FinitePositiveTimeEntropy
public import Rhone.Coalescent.LinkedSelection.SelectedTwoLocusMoranConvergence

/-! # Exponential entropy decay from every positive starting time -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Diffusion
open scoped NNReal ENNReal

private theorem half_pow_floor_le_exp (q : ℝ) :
    (1 / 2 : ℝ≥0∞) ^ ⌊q⌋₊ ≤ ENNReal.ofReal (2 * Real.exp (-Real.log 2 * q)) := by
  let n := ⌊q⌋₊
  have hn : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hhalf, ← ENNReal.ofReal_pow (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hn.le hlog
  rw [mul_add, mul_one] at hh
  have he : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  calc
    _ = Real.exp ((n : ℝ) * -Real.log 2) := by rw [Real.exp_nat_mul, he]
    _ ≤ Real.exp (Real.log 2 + -Real.log 2 * q) := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -(Real.log 2 * (n : ℝ)) := by ring
        _ ≤ Real.log 2 - Real.log 2 * q := by linarith only [hh]
        _ = _ := by ring
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]

noncomputable def twoLocusPositiveTimeKLEnvelope (θA θB σ δ ε : ℝ) (s t : ℝ≥0) : ℝ≥0∞ :=
  let τ := twoLocusSelectedMinorizationLag θA θB σ
  ENNReal.ofReal (2 * Real.exp (-Real.log 2 * (((t : ℝ) - (s : ℝ)) / (τ : ℝ)))) *
    ENNReal.ofReal (-Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / (s : ℝ)))

theorem IsProcessStationary.exists_klDiv_positive_time_exp_le
    {KA KB : ℕ} {θA θB ρ : ℝ} (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 < πA i) (hπB0 : ∀ j, 0 < πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {π : Measure (gameteSimplex KA KB)} {Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)},
      IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P →
      ∀ s t : ℝ≥0, 0 < s → s ≤ t →
        klDiv (twoLocusMarginal P t) π ≤ twoLocusPositiveTimeKLEnvelope θA θB σ δ ε s t := by
  let hπA1 (i : Fin KA) := (hπA0 i).le
  let hπB1 (j : Fin KB) := (hπB0 j).le
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, hpos⟩ :=
    hQ.exists_klDiv_positive_time_le hA hB hρ hπA0 hπB0 hπA hπB
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists hA.le hB.le hρ
    hπA1 hπB1 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  refine ⟨δ, ε, hδ, hδ1, hε, hε1, ?_⟩
  intro ν P hP s t hs hst
  let τ := twoLocusSelectedMinorizationLag θA θB σ
  have hτ : (0 : ℝ) < τ := twoLocusSelectedMinorizationLag_pos θA θB σ
  let q := ((t : ℝ) - (s : ℝ)) / (τ : ℝ)
  let n := ⌊q⌋₊
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)) hτ.le
  have hn : (n : ℝ) ≤ q := Nat.floor_le hq
  have hnt : n • τ ≤ t - s := by
    have h := (le_div_iff₀ hτ).1 hn
    change (n : ℝ) * (τ : ℝ) ≤ (t : ℝ) - (s : ℝ) at h
    rw [← NNReal.coe_sub hst] at h
    rw [nsmul_eq_mul]
    exact_mod_cast h
  have htime : s + n • τ ≤ t := by
    calc
      _ ≤ s + (t - s) := add_le_add le_rfl hnt
      _ = _ := by rw [add_comm, tsub_add_cancel_of_le hst]
  have hmono := hQ.marginal_kl_antitone hA.le hB.le hρ hπA1 hπB1 hπA hπB hP
  have hgeo := hQ.geometric_marginal_convergence_at_lag hA hB hρ hπA1 hπB1 hπA hπB hP κ hκ
  calc
    _ ≤ klDiv (twoLocusMarginal P (s + n • τ)) π := hmono htime
    _ ≤ (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π := hgeo.2.1 s n
    _ ≤ _ := mul_le_mul (half_pow_floor_le_exp q) (hpos hP s hs) bot_le bot_le

theorem exists_twoLocus_stationary_positive_time_klDiv_exp_le
    {KA KB : ℕ} {θA θB ρ : ℝ} (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 < πA i) (hπB0 : ∀ j, 0 < πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ (π : Measure (gameteSimplex KA KB)) (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
      (δ ε : ℝ), IsProcessStationary θA θB ρ πA πB i₀ σ π Q ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)},
      IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P →
      ∀ s t : ℝ≥0, 0 < s → s ≤ t →
        klDiv (twoLocusMarginal P t) π ≤ twoLocusPositiveTimeKLEnvelope θA θB σ δ ε s t := by
  obtain ⟨π, Q, hQ⟩ := exists_isProcessStationary hA.le hB.le hρ
    (fun i => (hπA0 i).le) (fun j => (hπB0 j).le) hπA hπB i₀ σ
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, h⟩ :=
    hQ.exists_klDiv_positive_time_exp_le hA hB hρ hπA0 hπB0 hπA hπB
  exact ⟨π, Q, δ, ε, hQ, hδ, hδ1, hε, hε1, h⟩

end Rhone.Coalescent
