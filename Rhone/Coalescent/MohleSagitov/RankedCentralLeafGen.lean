/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedCentralLeafTwo
public import Rhone.Coalescent.MohleSagitov.CanningsDistinctErrorGen

/-! # The r-group leaf moments of a Cannings sequence are moments of the limit measure -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.MarkovChain

theorem tendsto_error_factor_gen (A C : ℝ) :
    Tendsto (fun N : ℕ => A * (1 / Real.sqrt (Real.sqrt N)) +
      C / ((N : ℝ) * (1 / Real.sqrt (Real.sqrt N)) ^ 2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun N : ℕ => A * (Real.sqrt (Real.sqrt N))⁻¹ +
      C * ((Real.sqrt (Real.sqrt N))⁻¹) ^ 2) atTop (𝓝 0) := by
    have h := ht.inv_tendsto_atTop
    have := (h.const_mul A).add ((h.pow 2).const_mul C)
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (Real.sqrt N) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN0)
  have h4 : (Real.sqrt (Real.sqrt N)) ^ 4 = (N : ℝ) := by
    have e1 : (Real.sqrt (Real.sqrt N)) ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e2 : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0.le
    calc (Real.sqrt (Real.sqrt N)) ^ 4 = ((Real.sqrt (Real.sqrt N)) ^ 2) ^ 2 := by ring
      _ = (N : ℝ) := by rw [e1, e2]
  set t := Real.sqrt (Real.sqrt N)
  rw [← h4]
  field_simp

section Sequence

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

theorem tendsto_distinct_sub_canonical_gen (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) {L2 : ℝ}
    (hL2 : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 L2)) {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ j, 2 ≤ k j) :
    Tendsto (fun N => ∫ x, rankedSimplexDistinctCentral k x ∂rankedOffspringMeasureSeq M c N -
      (M N).canonicalFactorialMoment k / (c N * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 0) := by
  have hB := pairCoalProb_div_tendsto M c hc hL2
  have hrr : Tendsto (fun N : ℕ => ((N : ℝ) - 1) / N) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (-1 : ℝ))
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
      simpa only [← sub_eq_add_neg] using this
    have := h2.inv₀ one_ne_zero
    simpa [inv_div] using this
  have hBr := hB.mul hrr
  have hK := tendsto_error_factor_gen ((2 : ℝ) ^ r) (2 * errConst k)
  have hup := hK.mul hBr
  rw [zero_mul] at hup
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [hc, eventually_ge_atTop 16, eventually_ge_atTop (2 * r)] with N hcN hN hNr
  obtain ⟨h0, h1, h2⟩ := tau_conditions hN
  have hN0 : 0 < N := by omega
  have key := distinct_integral_sub_canonical_le_gen (M N) hr hNr hcN k hk h0 h1 h2
  have e : rankedOffspringMeasureSeq M c N = rankedOffspringMeasure (M N) (by omega) (c N) := by
    simp only [rankedOffspringMeasureSeq, hN0, ↓reduceDIte]
  rw [Real.norm_eq_abs, e]
  exact key

/--
Source: mohle_sagitov1999_preprint, eq. (16), p. 4, Thm. 2.1, p. 5.
-/
theorem exists_finiteMeasure_leaf_moments_gen (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ ν : Measure RankedSimplex, IsFiniteMeasure ν ∧
      (∀ k, 2 ≤ k → ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment
          (fun _ : Fin 1 => k) / (c N * (N : ℝ) ^ (k - 1))) atTop (𝓝 L) ∧
        ∫ x, rankedSimplexCentralPower k x ∂ν = L) ∧
      ∀ (r : ℕ) (k : Fin r → ℕ), 2 ≤ r → (∀ j, 2 ≤ k j) → Antitone k → ∃ L : ℝ,
        Tendsto (fun N => (M N).canonicalFactorialMoment k /
          (c N * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L) ∧
        ∫ x, rankedSimplexDistinctCentral k x ∂ν = L := by
  obtain ⟨ν, φ, hfin, hφ, L, hL1, hLν, hweak⟩ :=
    exists_subseq_weak_limit_central_moments M c hc hordered
  refine ⟨ν, hfin, fun k hk => ⟨L k, hL1 k hk, hLν k hk⟩, ?_⟩
  intro r k hr hk hanti
  obtain ⟨Lk, hLk⟩ := hordered r k (by omega) hk hanti
  refine ⟨Lk, hLk, ?_⟩
  have hL2 : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 (L 2)) := by simpa using hL1 2 le_rfl
  have hE := tendsto_distinct_sub_canonical_gen M c hc hL2 hr k hk
  have hD := hweak (rankedSimplexDistinctCentral k)
    (continuous_rankedSimplexDistinctCentral k hk (by omega))
  have hC := hLk.comp hφ.tendsto_atTop
  have h1 := hD.sub hC
  have h2 := hE.comp hφ.tendsto_atTop
  have := tendsto_nhds_unique h1 h2
  linarith

end Sequence

end Rhone.Coalescent.MohleSagitov.XiExpansion
