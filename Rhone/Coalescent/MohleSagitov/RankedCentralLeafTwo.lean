/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedCentralSubsequence
public import Rhone.Coalescent.MohleSagitov.CanningsDistinctError

/-! # The two-group leaf moments of a Cannings sequence are moments of the limit measure -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.MarkovChain

theorem tendsto_error_factor (C : ℝ) :
    Tendsto (fun N : ℕ => 2 * (1 / Real.sqrt (Real.sqrt N)) +
      C / ((N : ℝ) * (1 / Real.sqrt (Real.sqrt N)) ^ 2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun N : ℕ => 2 * (Real.sqrt (Real.sqrt N))⁻¹ +
      C * ((Real.sqrt (Real.sqrt N))⁻¹) ^ 2) atTop (𝓝 0) := by
    have h := ht.inv_tendsto_atTop
    have := (h.const_mul 2).add ((h.pow 2).const_mul C)
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (Real.sqrt N) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN0)
  have h4 : (Real.sqrt (Real.sqrt N)) ^ 4 = (N : ℝ) := by
    have e1 : (Real.sqrt (Real.sqrt N)) ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e2 : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN0.le
    calc (Real.sqrt (Real.sqrt N)) ^ 4 = ((Real.sqrt (Real.sqrt N)) ^ 2) ^ 2 := by ring
      _ = (N : ℝ) := by rw [e1, e2]
  set t := Real.sqrt (Real.sqrt N)
  rw [← h4]
  field_simp

theorem tau_conditions {N : ℕ} (hN : 16 ≤ N) :
    0 < 1 / Real.sqrt (Real.sqrt N) ∧ 1 / Real.sqrt (Real.sqrt N) ≤ 1 ∧
      2 ≤ 1 / Real.sqrt (Real.sqrt N) * N := by
  have hN0 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (4 : ℝ) ≤ Real.sqrt N := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN0
  have h2 : (2 : ℝ) ≤ Real.sqrt (Real.sqrt N) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h1
  have e1 : (Real.sqrt (Real.sqrt N)) ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have e2 : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (by linarith)
  have h4 : (Real.sqrt (Real.sqrt N)) ^ 4 = (N : ℝ) := by
    calc (Real.sqrt (Real.sqrt N)) ^ 4 = ((Real.sqrt (Real.sqrt N)) ^ 2) ^ 2 := by ring
      _ = (N : ℝ) := by rw [e1, e2]
  set t := Real.sqrt (Real.sqrt N)
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · rw [← h4]
    have : 1 / t * t ^ 4 = t ^ 3 := by field_simp
    rw [this]
    nlinarith [sq_nonneg t]

section Sequence

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

theorem tendsto_distinct_sub_canonical (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) {L2 : ℝ}
    (hL2 : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 L2)) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Tendsto (fun N => ∫ x, rankedSimplexDistinctCentral ![a, b] x
        ∂rankedOffspringMeasureSeq M c N -
      (M N).canonicalFactorialMoment ![a, b] / (c N * (N : ℝ) ^ (a + b - 2))) atTop (𝓝 0) := by
  have hB := pairCoalProb_div_tendsto M c hc hL2
  have hr : Tendsto (fun N : ℕ => ((N : ℝ) - 1) / N) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (-1 : ℝ))
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
      simpa only [← sub_eq_add_neg] using this
    have := h2.inv₀ one_ne_zero
    simpa [inv_div] using this
  have hBr := hB.mul hr
  have hK := tendsto_error_factor ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6)
  have hup := hK.mul hBr
  rw [zero_mul] at hup
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [hc, eventually_ge_atTop 16] with N hcN hN
  obtain ⟨h0, h1, h2⟩ := tau_conditions hN
  have hN0 : 0 < N := by omega
  have key := distinct_integral_sub_canonical_le (M N) (by omega) hcN ha hb h0 h1 h2
  have e : rankedOffspringMeasureSeq M c N = rankedOffspringMeasure (M N) (by omega) (c N) := by
    simp only [rankedOffspringMeasureSeq, hN0, ↓reduceDIte]
  rw [Real.norm_eq_abs, e]
  exact key

/--
Source: mohle_sagitov1999_preprint, eq. (16), p. 4, Thm. 2.1, p. 5.
-/
theorem exists_finiteMeasure_leaf_moments_two (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ ν : Measure RankedSimplex, IsFiniteMeasure ν ∧
      (∀ k, 2 ≤ k → ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment
          (fun _ : Fin 1 => k) / (c N * (N : ℝ) ^ (k - 1))) atTop (𝓝 L) ∧
        ∫ x, rankedSimplexCentralPower k x ∂ν = L) ∧
      ∀ a b : ℕ, 2 ≤ b → b ≤ a → ∃ L : ℝ,
        Tendsto (fun N => (M N).canonicalFactorialMoment ![a, b] /
          (c N * (N : ℝ) ^ (a + b - 2))) atTop (𝓝 L) ∧
        ∫ x, rankedSimplexDistinctCentral ![a, b] x ∂ν = L := by
  obtain ⟨ν, φ, hfin, hφ, L, hL1, hLν, hweak⟩ :=
    exists_subseq_weak_limit_central_moments M c hc hordered
  refine ⟨ν, hfin, fun k hk => ⟨L k, hL1 k hk, hLν k hk⟩, ?_⟩
  intro a b hb hba
  have ha : 2 ≤ a := le_trans hb hba
  obtain ⟨Lab, hLab⟩ := hordered 2 ![a, b] two_pos
    (fun i => by fin_cases i <;> simp [ha, hb])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  have hLab' : Tendsto (fun N => (M N).canonicalFactorialMoment ![a, b] /
      (c N * (N : ℝ) ^ (a + b - 2))) atTop (𝓝 Lab) := by
    have e : (∑ i, (![a, b] : Fin 2 → ℕ) i) - 2 = a + b - 2 := by simp [Fin.sum_univ_two]
    rwa [e] at hLab
  refine ⟨Lab, hLab', ?_⟩
  have hL2 : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 (L 2)) := by simpa using hL1 2 le_rfl
  have hE := tendsto_distinct_sub_canonical M c hc hL2 ha hb
  have hD := hweak (rankedSimplexDistinctCentral ![a, b])
    (continuous_rankedSimplexDistinctCentral ![a, b]
      (fun j => by fin_cases j <;> simp [ha, hb]) (by norm_num))
  have hC := hLab'.comp hφ.tendsto_atTop
  have h1 := hD.sub hC
  have h2 := hE.comp hφ.tendsto_atTop
  have := tendsto_nhds_unique h1 h2
  linarith

end Sequence

end Rhone.Coalescent.MohleSagitov.XiExpansion
