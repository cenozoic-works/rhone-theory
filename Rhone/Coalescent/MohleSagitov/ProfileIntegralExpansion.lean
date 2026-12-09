/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.NormalizedFamily
public import Rhone.Coalescent.MohleSagitov.CentralCriterion

/-! # Actual Cannings rates as finite central integral expansions -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.IntegralRates

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
noncomputable def centralProfileIntegral
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r)) (k : ℕ →₀ ℕ) : ℝ :=
  ∫ x, simplexMonomial (fun i => profileSizes k i - 2) x
    ∂(F k.support.card : Measure (FiniteCoalescentSimplex k.support.card))

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
noncomputable def profileIntegralExpansion
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r)) :
    ℕ → (ℕ →₀ ℕ) → ℝ
  | 0, k => centralProfileIntegral F k
  | n + 1, k =>
    if h : (profileSingletons k).Nonempty then
      let a := (profileSingletons k).min' h
      let q := k.erase a
      profileIntegralExpansion F n q -
        ∑ i ∈ q.support, profileIntegralExpansion F n (q + Finsupp.single i 1)
    else centralProfileIntegral F k

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem tendsto_centralProfileIntegral
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    (k : ℕ →₀ ℕ) (hk : ∃ i, 2 ≤ k i) (hs : ∀ i, k i ≠ 1) :
    Tendsto (fun N => (M N).profileSamplingWeight k / c N) atTop
      (𝓝 (centralProfileIntegral F k)) := by
  have hr : 0 < k.support.card := by
    obtain ⟨i, hi⟩ := hk
    exact card_pos.mpr ⟨i, Finsupp.mem_support_iff.mpr (by omega)⟩
  have hlim := (hF k.support.card hr).2 (profileSizes k)
    (profileSizes_ge_two_of_central k hs)
  apply Rhone.MarkovChain.CanningsModel.tendsto_profileSamplingWeight_div_of_normalizedMoment
    M k c (centralProfileIntegral F k)
  apply hlim.congr'
  filter_upwards [eventually_profile_fits k] with N hfit
  rw [sum_profileSizes k, (M N).profileFactorialMoment_eq_canonical k hfit]

/--
Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp.
3--4. -/
theorem tendsto_profileIntegralExpansion
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    (n : ℕ) (k : ℕ →₀ ℕ) (hcount : (profileSingletons k).card ≤ n)
    (hk : ∃ i, 2 ≤ k i) :
    Tendsto (fun N => (M N).profileSamplingWeight k / c N) atTop
      (𝓝 (profileIntegralExpansion F n k)) := by
  classical
  induction n generalizing k with
  | zero =>
    apply tendsto_centralProfileIntegral M c F hF k hk
    intro i hi
    have hm : i ∈ profileSingletons k := (mem_profileSingletons k i).mpr hi
    have hp := card_pos.mpr ⟨i, hm⟩
    omega
  | succ n ih =>
    rw [profileIntegralExpansion]
    split_ifs with hsingle
    · let a := (profileSingletons k).min' hsingle
      have ha : a ∈ profileSingletons k := min'_mem _ _
      have hka : k a = 1 := (mem_profileSingletons k a).mp ha
      let q := k.erase a
      have hqa : q a = 0 := by simp [q]
      have hrestore : q + Finsupp.single a 1 = k := by
        ext i
        by_cases hi : i = a
        · subst i; simp [q, hka]
        · simp [q, hi, Finsupp.single_eq_of_ne hi]
      have hqcount : (profileSingletons q).card ≤ n := by
        have h := Finset.card_erase_add_one ha
        rw [← profileSingletons_erase] at h
        dsimp only [q]
        omega
      have hqheavy : ∃ i, 2 ≤ q i := by
        obtain ⟨i, hi⟩ := hk
        have hia : i ≠ a := by intro he; subst i; omega
        exact ⟨i, by simpa only [q, Finsupp.erase_ne hia] using hi⟩
      have hq := ih q hqcount hqheavy
      have hinc (i : q.support) : Tendsto
          (fun N => (M N).profileSamplingWeight (q + Finsupp.single i.val 1) / c N)
          atTop (𝓝 (profileIntegralExpansion F n (q + Finsupp.single i.val 1))) := by
        have hi0 : q i.val ≠ 0 := Finsupp.mem_support_iff.mp i.property
        apply ih
        · exact (card_le_card (profileSingletons_add_single_subset q i.val hi0)).trans hqcount
        · obtain ⟨j, hj⟩ := hqheavy
          refine ⟨j, ?_⟩
          change 2 ≤ q j + (Finsupp.single i.val 1 : ℕ →₀ ℕ) j
          omega
      have hsum := tendsto_finsetSum Finset.univ (fun i _ => hinc i)
      have ht := hq.sub hsum
      have he : (∑ i : q.support, profileIntegralExpansion F n (q + Finsupp.single i.val 1)) =
          ∑ i ∈ q.support, profileIntegralExpansion F n (q + Finsupp.single i 1) :=
        Finset.sum_coe_sort q.support
          (fun i => profileIntegralExpansion F n (q + Finsupp.single i 1))
      rw [he] at ht
      apply ht.congr'
      filter_upwards [Rhone.MarkovChain.CanningsModel.eventually_profileSamplingWeight_recursion
        M q a hqa] with N hN
      rw [hrestore] at hN
      change (M N).profileSamplingWeight q / c N -
        ∑ i : q.support, (M N).profileSamplingWeight (q + Finsupp.single i.val 1) / c N =
          (M N).profileSamplingWeight k / c N
      rw [← Finset.sum_div]
      rw [Finset.sum_coe_sort q.support
        (fun i => (M N).profileSamplingWeight (q + Finsupp.single i 1))]
      rw [← sub_div]
      congr 1
      linarith
    · exact tendsto_centralProfileIntegral M c F hF k hk (by
        intro i hi
        exact hsingle ⟨i, (mem_profileSingletons k i).mpr hi⟩)

end Rhone.Coalescent.MohleSagitov.IntegralRates
