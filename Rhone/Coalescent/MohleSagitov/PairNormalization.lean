/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.SimplexRepresentation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Source F1 normalization from actual Cannings pair coalescence -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology

/--
Source: mohle_sagitov1999_preprint, eq. (16), p. 4.
-/
theorem canonicalPairMoment_eq_pairCoalProb {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 0 < N) :
    M.canonicalFactorialMoment (fun _ : Fin 1 => 2) = ((N : ℝ) - 1) * M.pairCoalProb := by
  have hr : 1 ≤ N := hN
  let k : Fin N := Fin.castLE hr 0
  have hmoment : M.canonicalFactorialMoment (fun _ : Fin 1 => 2) =
      ∑ ω, M.w ω * ((M.ν ω k : ℝ) * ((M.ν ω k : ℝ) - 1)) := by
    simp only [canonicalFactorialMoment, dite_eq_left hr, Fin.prod_univ_one,
      Nat.cast_descFactorial_two]
    rfl
  rw [hmoment, M.pairCoalProb_eq k]
  by_cases h : (N : ℝ) - 1 = 0
  · have hnone (ω : Ω) : M.ν ω k ≤ 1 := by
      have hp := single_le_sum (f := M.ν ω) (fun _ _ => Nat.zero_le _) (mem_univ k)
      rw [M.sum_ν ω] at hp
      have hN1 : N = 1 := by exact_mod_cast (sub_eq_zero.mp h)
      omega
    have hz (ω : Ω) : (M.ν ω k : ℝ) * ((M.ν ω k : ℝ) - 1) = 0 := by
      have hp := hnone ω
      interval_cases M.ν ω k <;> norm_num
    simp [hz, h]
  · field_simp

/--
Source: mohle_sagitov1999_preprint, eq. (16), p. 4.
-/
theorem canonicalPairMoment_normalized {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 0 < N) (hc : 0 < M.pairCoalProb) :
    M.canonicalFactorialMoment (fun _ : Fin 1 => 2) / (M.pairCoalProb * (N : ℝ)) =
      ((N : ℝ) - 1) / N := by
  rw [M.canonicalPairMoment_eq_pairCoalProb hN]
  field_simp

/--
Source: mohle_sagitov1999_preprint, eq. (10), p. 3.
-/
theorem canonicalPairMoment_normalized_tendsto
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      ((M N).pairCoalProb * (N : ℝ))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ => (1 : ℝ) - 1 / N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply hlim.congr'
  filter_upwards [hc, eventually_gt_atTop 0] with N hpos hN
  rw [(M N).canonicalPairMoment_normalized hN hpos, sub_div]
  rw [div_self (Nat.cast_ne_zero.mpr hN.ne')]

end Rhone.MarkovChain.CanningsModel

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter Topology

/--
Source: mohle_sagitov1999_preprint, eq. (10), p. 3;
mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem simplex_one_mass_eq_one_of_pairMomentLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (ν : FiniteMeasure (FiniteCoalescentSimplex 1))
    (hν : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      ((M N).pairCoalProb * (N : ℝ))) atTop
      (𝓝 (∫ x, simplexMonomial (fun _ => 0) x ∂(ν : Measure (FiniteCoalescentSimplex 1))))) :
    (ν : Measure (FiniteCoalescentSimplex 1)).real Set.univ = 1 := by
  have heq := tendsto_nhds_unique hν
    (Rhone.MarkovChain.CanningsModel.canonicalPairMoment_normalized_tendsto M hc)
  simpa [simplexMonomial, simplexCoordinate] using heq

/--
Source: mohle_sagitov1999_preprint, eq. (10), p. 3;
mohle_sagitov1999_preprint, Thm 2.1, eq. (19), p. 5. -/
theorem existsUnique_probability_simplex_one_of_orderedCentralMomentLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ k : Fin 1 → ℕ, (∀ i, 2 ≤ k i) → Antitone k → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - 1))) atTop (𝓝 L)) :
    ∃! ν : FiniteMeasure (FiniteCoalescentSimplex 1),
      IsProbabilityMeasure (ν : Measure (FiniteCoalescentSimplex 1)) ∧
      SymmetricSimplexMeasure (ν : Measure (FiniteCoalescentSimplex 1)) ∧
      ∀ k : Fin 1 → ℕ, (∀ i, 2 ≤ k i) →
        Tendsto (fun N => (M N).canonicalFactorialMoment k /
          ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - 1))) atTop
          (𝓝 (∫ x, simplexMonomial (fun i => k i - 2) x
            ∂(ν : Measure (FiniteCoalescentSimplex 1)))) := by
  obtain ⟨ν, hν, huniq⟩ := existsUnique_simplex_measure_of_orderedCentralMomentLimits
    M 1 (fun N => (M N).pairCoalProb) hc hordered
  have hpair : Tendsto
      (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
        ((M N).pairCoalProb * (N : ℝ))) atTop
      (𝓝 (∫ x, simplexMonomial (fun _ => 0) x
        ∂(ν : Measure (FiniteCoalescentSimplex 1)))) := by
    simpa using hν.2 (fun _ => 2) (fun _ => le_rfl)
  have hmass := simplex_one_mass_eq_one_of_pairMomentLimits M hc ν hpair
  refine ⟨ν, ⟨isProbabilityMeasure_iff_real.mpr hmass, hν⟩, ?_⟩
  intro ξ hξ
  exact huniq ξ hξ.2

end Rhone.Coalescent.MohleSagitov
