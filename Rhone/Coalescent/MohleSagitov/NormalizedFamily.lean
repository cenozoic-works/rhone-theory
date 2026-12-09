/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CrossMass
public import Rhone.Coalescent.MohleSagitov.PairNormalization

/-! # Unique normalized positive-r source representing families -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter Topology

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
def NormalizedPositiveFamily
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N))
    (ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1))) : Prop :=
  (∀ n, CentralMomentRepresentation M (n + 1) (fun N => (M N).pairCoalProb) (ν n)) ∧
    IsProbabilityMeasure (ν 0 : Measure (FiniteCoalescentSimplex 1)) ∧
    (ν 0).mass = 1 ∧
    (∀ n, (ν (n + 1)).mass ≤ (ν n).mass) ∧
    ∀ n, (ν n).mass ≤ 1

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3; mohle_sagitov1999_preprint, eq. (16), p. 4;
mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem existsUnique_normalizedPositiveFamily
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃! ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1)),
      NormalizedPositiveFamily M ν := by
  obtain ⟨F, hF, hmass⟩ := exists_source_representing_family_mass_antitone M hc hordered
  let ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1)) := fun n => F (n + 1)
  have hrep (n : ℕ) :
      CentralMomentRepresentation M (n + 1) (fun N => (M N).pairCoalProb) (ν n) :=
    (hF (n + 1) (by omega)).1
  obtain ⟨ξ, hξ, _⟩ := existsUnique_probability_simplex_one_of_orderedCentralMomentLimits
    M hc (fun k hk ha => hordered 1 k (by omega) hk ha)
  have heq : ξ = ν 0 := (hF 1 (by omega)).2 ξ hξ.2
  have hprob : IsProbabilityMeasure (ν 0 : Measure (FiniteCoalescentSimplex 1)) :=
    heq ▸ hξ.1
  have hone : (ν 0).mass = 1 := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_one, finiteSimplex_real_mass] using
      (isProbabilityMeasure_iff_real.mp hprob)
  have hdec (n : ℕ) : (ν (n + 1)).mass ≤ (ν n).mass := hmass (n + 1) (by omega)
  have hbound (n : ℕ) : (ν n).mass ≤ 1 := by
    induction n with
    | zero => exact hone.le
    | succ n ih => exact (hdec n).trans ih
  have hν : NormalizedPositiveFamily M ν :=
    ⟨hrep, hprob, hone, hdec, hbound⟩
  refine ⟨ν, hν, ?_⟩
  intro ξ hξ
  funext n
  exact (hF (n + 1) (by omega)).2 (ξ n) (hξ.1 n)

end Rhone.Coalescent.MohleSagitov
