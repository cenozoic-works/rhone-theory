/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.DiagonalIntegral
public import Rhone.Coalescent.MohleSagitov.CentralConverse
public import Rhone.Coalescent.MohleSagitov.CenteredMoments

/-! # The Möhle--Sagitov classification of finite Cannings generators -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.IntegralRates

open Finset Filter Topology MeasureTheory Rhone.Combinatorics Rhone.MarkovChain

noncomputable section

def extendPositiveFamily (ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1))) :
    (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r)
  | 0 => 0
  | n + 1 => ν n

open scoped Classical in
/-- Source: mohle_sagitov2001, eq. (11), (15), p. 1550. -/
def PublishedGeneratorFormula (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ) : Prop :=
  (∀ π, Q π π = -∑ j ∈ Icc 1 (π.parts.card - 1), (j : ℝ) *
    ∑ r ∈ Icc 1 ((j + 1) / 2), ∫ x, sourceT r 1 (j - 1) x
      ∂(F r : Measure (FiniteCoalescentSimplex r))) ∧
  ∀ π σ, π ≠ σ → Q π σ =
    if h : π ≤ σ then profileRate F (ancestralMergerProfile h) else 0

/-- Source: mohle_sagitov2001, eq. (8), (11), (15), pp. 1549–1550. -/
theorem publishedGeneratorFormula_of_generatorLimit
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (R : RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q)) :
    PublishedGeneratorFormula F R.Q := by
  classical
  refine ⟨rateChain_diagonal_eq_firstCollision_integrals M c F hF R hR, ?_⟩
  intro π σ hne
  by_cases h : π ≤ σ
  · simp only [h, ↓reduceDIte]
    exact rateChain_entry_eq_sourceRate M c F hF R hR h hne (heavyEnum _)
      (heavyEnum_injective _) (heavyEnum_spec _)
  · simp only [h, ↓reduceDIte]
    have h₁ := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR π) σ
    simp only [hne, ↓reduceIte, sub_zero, (M _).ancestralMatrix_eq_zero_of_not_refines h,
      zero_div] at h₁
    exact tendsto_nhds_unique h₁ tendsto_const_nhds

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1550–1551. -/
theorem orderedFactorialMomentLimits_iff_publishedGeneratorClassification
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    (∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) ↔
    ∃! ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1)),
      NormalizedPositiveFamily M ν ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        ∃! R : RateChain (Finpartition (univ : Finset α)),
          Tendsto (fun N => fun π σ =>
            ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
            atTop (𝓝 R.Q) ∧ PublishedGeneratorFormula (extendPositiveFamily ν) R.Q := by
  constructor
  · intro hordered
    obtain ⟨ν, hν, huniq⟩ := existsUnique_normalizedPositiveFamily M hc hordered
    have hF (r : ℕ) (hr : 0 < r) : CentralMomentRepresentation M r
        (fun N => (M N).pairCoalProb) (extendPositiveFamily ν r) := by
      cases r with
      | zero => omega
      | succ n => exact hν.1 n
    refine ⟨ν, ⟨hν, ?_⟩, fun ξ hξ => huniq ξ hξ.1⟩
    intro α _ _
    obtain ⟨R, hR, hRuniq⟩ :=
      CanningsModel.existsUnique_ancestralRateChain_generatorLimit_of_orderedCentralMoments M
        (α := α) (fun N => (M N).pairCoalProb) hc hordered
    exact ⟨R, ⟨hR, publishedGeneratorFormula_of_generatorLimit M _ _ hF R hR⟩,
      fun S hS => hRuniq S hS.1⟩
  · rintro ⟨ν, ⟨_, hν⟩, _⟩
    apply (CanningsModel.orderedCentralMoment_limits_iff_finiteGeneratorLimits M
      (fun N => (M N).pairCoalProb) hc).mpr
    intro α _ _
    obtain ⟨R, hR, _⟩ := hν α
    exact ⟨R.Q, hR.1⟩

/-- Source: mohle_sagitov2001, Thm. 2.1, eq. (20), pp. 1550–1552. -/
theorem orderedCenteredPowerMomentLimits_iff_publishedGeneratorClassification
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    (∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalCenteredPowerMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) ↔
    ∃! ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1)),
      NormalizedPositiveFamily M ν ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        ∃! R : RateChain (Finpartition (univ : Finset α)),
          Tendsto (fun N => fun π σ =>
            ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
            atTop (𝓝 R.Q) ∧ PublishedGeneratorFormula (extendPositiveFamily ν) R.Q :=
  (CanningsModel.orderedCenteredPowerMomentLimits_iff_orderedFactorialMomentLimits M hc).trans
    (orderedFactorialMomentLimits_iff_publishedGeneratorClassification M hc)

end

end Rhone.Coalescent.MohleSagitov.IntegralRates
