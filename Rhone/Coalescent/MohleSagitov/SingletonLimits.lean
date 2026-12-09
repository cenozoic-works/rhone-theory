/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.Profiles
public import Rhone.Coalescent.MohleSagitov.SingletonInduction

/-! # Source central moments determine all offdiagonal Cannings profiles -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem exists_profileSamplingWeight_limit_of_centralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ)
    (hcentral : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L))
    (k : ℕ →₀ ℕ) (hk : ∃ i, 2 ≤ k i) :
    ∃ L : ℝ, Tendsto (fun N => (M N).profileSamplingWeight k / c N) atTop (𝓝 L) := by
  apply Rhone.Coalescent.normalized_profile_limit_of_central
    (fun N k => (M N).profileSamplingWeight k) c
  · intro k a ha
    exact eventually_profileSamplingWeight_recursion M k a ha
  · intro k hk hsingle
    have hr : 0 < k.support.card := by
      obtain ⟨i, hi⟩ := hk
      exact card_pos.mpr ⟨i, Finsupp.mem_support_iff.mpr (by omega)⟩
    obtain ⟨L, hL⟩ := hcentral k.support.card (profileSizes k) hr
      (profileSizes_ge_two_of_central k hsingle)
    refine ⟨L, tendsto_profileSamplingWeight_div_of_normalizedMoment M k c L ?_⟩
    apply hL.congr'
    filter_upwards [eventually_profile_fits k] with N hfit
    rw [sum_profileSizes k, (M N).profileFactorialMoment_eq_canonical k hfit]
  · exact hk

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_normalizedMoment_of_profileSamplingWeight_div
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (k : ℕ →₀ ℕ) (c : ℕ → ℝ) (L : ℝ)
    (hW : Tendsto (fun N => (M N).profileSamplingWeight k / c N) atTop (𝓝 L)) :
    Tendsto (fun N => (M N).labelledFactorialMoment (finiteProfileVector k N) /
      (c N * (N : ℝ) ^ (k.sum (fun _ v => v) - k.support.card))) atTop (𝓝 L) := by
  have ht := hW.div (tendsto_factorialMoment_prefactor (profileSupport_card_le_sum k))
    one_ne_zero
  simp only [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_profile_fits k, eventually_ge_atTop (k.sum (fun _ v => v)),
    eventually_gt_atTop 0] with N hfit hsize hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hb : (N.descFactorial (k.sum (fun _ v => v)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hsize).ne'
  have hr : (N.descFactorial k.support.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr
      ((profileSupport_card_le_sum k).trans hsize)).ne'
  dsimp only [Pi.div_apply]
  simp only [profileSamplingWeight, shapeSamplingWeight, labelledSamplingWeight,
    sum_finiteProfileVector k hfit, card_finiteProfileSupport k hfit]
  by_cases hc : c N = 0
  · simp [hc]
  · field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem exists_normalizedProfileMoment_limit_of_centralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ)
    (hcentral : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L))
    (k : ℕ →₀ ℕ) (hk : ∃ i, 2 ≤ k i) :
    ∃ L : ℝ, Tendsto (fun N => (M N).labelledFactorialMoment (finiteProfileVector k N) /
      (c N * (N : ℝ) ^ (k.sum (fun _ v => v) - k.support.card))) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_profileSamplingWeight_limit_of_centralMoments M c hcentral k hk
  exact ⟨L, tendsto_normalizedMoment_of_profileSamplingWeight_div M k c L hL⟩

end Rhone.MarkovChain.CanningsModel
