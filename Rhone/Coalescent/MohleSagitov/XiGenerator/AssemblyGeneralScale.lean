/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.AssemblyAll

/-! # Cannings generator limits with arbitrary positive scaling -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain
open scoped ENNReal

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, Thm. 2. -/
theorem tendsto_xiGenerator_of_source_leaf_family (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L))
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hleaf : ∀ F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
      (∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) →
      ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) →
        IntegralRates.centralProfileIntegral F k = xiCentralLeaf Ξ k)
    {α : Type} [Fintype α] [DecidableEq α] :
    Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q) := by
  have hex (r : ℕ) : ∃ ρ : FiniteMeasure (FiniteCoalescentSimplex r),
      0 < r → CentralMomentRepresentation M r c ρ := by
    by_cases hr : 0 < r
    · obtain ⟨ρ, hρ, _⟩ := existsUnique_simplex_measure_of_orderedCentralMomentLimits
        M r c hc (fun k hk hanti => hordered r k hr hk hanti)
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose F hF using hex
  obtain ⟨R, hR, _⟩ :=
    CanningsModel.existsUnique_ancestralRateChain_generatorLimit_of_centralMoments
      (α := α) M c hc (CanningsModel.centralMoment_limits_of_ordered M c hordered)
  rw [← rateChain_Q_eq_xiPartitionChain_of_leaves M c F hF Ξ (hleaf F hF) R hR]
  exact hR

/--
Source: mohle_sagitov1999_preprint, Thm. 2.1, eq. (19), p. 5; schweinsberg2000, Thm. 2, eq. (11). -/
theorem exists_xi_generator_limit_of_eventually_pos (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      (∀ (α : Type) [Fintype α] [DecidableEq α],
        Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q)) ∧
      (∀ F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
        (∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) →
        ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) →
          IntegralRates.centralProfileIntegral F k = xiCentralLeaf Ξ k) ∧
      Tendsto (fun N => (M N).pairCoalProb / c N) atTop (𝓝 (Ξ Set.univ).toReal) := by
  obtain ⟨ν, hν, hone, hmany⟩ := exists_finiteMeasure_leaf_moments_gen M c hc hordered
  let Ξ := ν.map simplexToMass
  let hΞ : IsFiniteMeasure Ξ := Measure.isFiniteMeasure_map ν simplexToMass
  have hleaf (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
      (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) :=
    leaf_identity_all M c F hF ν hone hmany
  refine ⟨Ξ, hΞ, ?_, fun F hF => hleaf F hF, ?_⟩
  · intro α _ _
    exact tendsto_xiGenerator_of_source_leaf_family M c hc hordered Ξ hleaf
  · obtain ⟨L, hL, hνL⟩ := hone 2 le_rfl
    have hmass : (Ξ Set.univ).toReal = L := by
      rw [show Ξ Set.univ = ν Set.univ by
        simp only [Ξ, Measure.map_apply measurable_simplexToMass MeasurableSet.univ,
          Set.preimage_univ]]
      simpa [rankedSimplexCentralPower_two, Measure.real] using hνL
    rw [hmass]
    apply pairCoalProb_div_tendsto M c hc
    simpa using hL

end Rhone.Coalescent.MohleSagitov.XiExpansion
