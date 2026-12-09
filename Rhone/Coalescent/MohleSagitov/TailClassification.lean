/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.Classification
public import Rhone.Coalescent.MohleSagitov.TailCriterion
public import Rhone.Coalescent.MohleSagitov.RankedOffspringWeakLimit
public import Rhone.Coalescent.MohleSagitov.XiGenerator.CoordinateMeasure

/-! # The Möhle--Sagitov classification from the offspring mass and tail data -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.MohleSagitov.IntegralRates

open MeasureTheory ProbabilityTheory Finset Filter Topology Rhone.Combinatorics Rhone.MarkovChain
open Rhone.Coalescent.ExchangeablePartition XiExpansion
open scoped Matrix

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov2001, eq. (21), (22), p. 1552. -/
def OffspringMassAndTailLimits (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ}
    (F : FiniteMeasure (FiniteCoalescentSimplex r)) : Prop :=
  Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
    ((M N).pairCoalProb * (N : ℝ) ^ r)) atTop (𝓝 (F.mass : ℝ)) ∧
  ∀ x : Fin r → ℝ, (∀ i, 0 < x i) →
    (F : Measure (FiniteCoalescentSimplex r)) (frontier (offspringUpperOrthant x)) = 0 →
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ r / (M N).pairCoalProb * offspringTailProbabilitySequence M x N)
      atTop (𝓝 (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹
        ∂(F : Measure (FiniteCoalescentSimplex r))))

/-- Source: mohle_sagitov2001, eq. (16), (19), (21), (22), pp. 1550–1552. -/
theorem offspringMassAndTailLimits_iff_orderedFactorialMomentLimits
    (M : ∀ N, CanningsModel N (Ω N)) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    (∀ r : ℕ, 0 < r → ∃ F : FiniteMeasure (FiniteCoalescentSimplex r),
      OffspringMassAndTailLimits M F) ↔
    (∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) := by
  constructor
  · intro h r k hr hk _
    obtain ⟨F, hF⟩ := h r hr
    have hrep :=
      (centralMomentRepresentation_iff_pairVector_and_offspringTailLimits M hr hc F).mpr hF
    exact ⟨_, hrep.2 k hk⟩
  · intro h r hr
    obtain ⟨F, hF, _⟩ := existsUnique_simplex_measure_of_orderedCentralMomentLimits
      M r (fun N => (M N).pairCoalProb) hc (fun k hk ha => h r k hr hk ha)
    exact ⟨F, (centralMomentRepresentation_iff_pairVector_and_offspringTailLimits M hr hc F).mp hF⟩

private theorem rankedOffspringLimit_mass_one_of_pairNormalization
    (M : ∀ N, CanningsModel N (Ω N)) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L))
    {ξ : FiniteMeasure RankedSimplex}
    (hξ : Tendsto (rankedOffspringFiniteMeasureSeq M (fun N => (M N).pairCoalProb)) atTop (𝓝 ξ)) :
    ξ.mass = 1 := by
  let c := fun N => (M N).pairCoalProb
  let W := rankedOffspringFiniteMeasureSeq M c
  obtain ⟨L, hL, hI⟩ := tendsto_rankedCentral_moment M c hc hordered 2 le_rfl
  have hratio := pairCoalProb_div_tendsto M c hc (by simpa using hL)
  have hone : Tendsto (fun N => (M N).pairCoalProb / c N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hc] with N hN
    exact (div_self hN.ne').symm
  have hmass : Tendsto (fun N => ((W N).mass : ℝ)) atTop (𝓝 L) := by
    apply hI.congr
    intro N
    simp only [rankedSimplexCentralPower_two, integral_const, smul_eq_mul, mul_one, Measure.real]
    change (((W N : Measure RankedSimplex) Set.univ).toReal) = ((W N).mass : ℝ)
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hξmass : Tendsto (fun N => ((W N).mass : ℝ)) atTop (𝓝 (ξ.mass : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hξ.mass
  apply NNReal.coe_injective
  rw [NNReal.coe_one]
  exact (tendsto_nhds_unique hξmass hmass).trans (tendsto_nhds_unique hratio hone)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1550–1552; schweinsberg2000, Thm. 2. -/
theorem offspringMassAndTailLimits_iff_publishedXiClassification
    (M : ∀ N, CanningsModel N (Ω N)) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    (∀ r : ℕ, 0 < r → ∃ F : FiniteMeasure (FiniteCoalescentSimplex r),
      OffspringMassAndTailLimits M F) ↔
    ∃! ν : (n : ℕ) → FiniteMeasure (FiniteCoalescentSimplex (n + 1)),
      NormalizedPositiveFamily M ν ∧
      (∀ n (F : FiniteMeasure (FiniteCoalescentSimplex (n + 1))),
        OffspringMassAndTailLimits M F ↔ F = ν n) ∧
      ∃! ξ : FiniteMeasure RankedSimplex,
        Tendsto (rankedOffspringFiniteMeasureSeq M (fun N => (M N).pairCoalProb)) atTop (𝓝 ξ) ∧
        ξ.mass = 1 ∧
        (∀ n, xiCoordinateKernel (n + 1) ∘ₘ (ξ : Measure RankedSimplex).map simplexToMass =
          (ν n : Measure (FiniteCoalescentSimplex (n + 1)))) ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α],
          ∃! R : RateChain (Finpartition (univ : Finset α)),
            Tendsto (fun N => fun π σ =>
              ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
              atTop (𝓝 R.Q) ∧ PublishedGeneratorFormula (extendPositiveFamily ν) R.Q ∧
            R.Q = (xiPartitionChain (α := α)
              ((ξ : Measure RankedSimplex).map simplexToMass)).Q := by
  constructor
  · intro h
    let c := fun N => (M N).pairCoalProb
    have hordered := (offspringMassAndTailLimits_iff_orderedFactorialMomentLimits M hc).mp h
    obtain ⟨ν, ⟨hν, hνR⟩, _⟩ :=
      (orderedFactorialMomentLimits_iff_publishedGeneratorClassification M hc).mp hordered
    obtain ⟨ξ, hξ, hξR⟩ := tendsto_rankedOffspringMeasureSeq M c hc hordered
    obtain ⟨Ξ, ⟨hΞfin, hΞR, hΞcoord⟩, _⟩ :=
      existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
    let ξmass := (ξ : Measure RankedSimplex).map simplexToMass
    have hξfin : IsFiniteMeasure ξmass := Measure.isFiniteMeasure_map _ simplexToMass
    have hΞeq : ξmass = Ξ := xiPartitionChain_measure_injective_of_fin _ _ fun n => by
      funext π σ
      exact tendsto_nhds_unique
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hξR (Fin n)) π) σ)
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hΞR (Fin n)) π) σ)
    have hF (r : ℕ) (hr : 0 < r) :
        CentralMomentRepresentation M r c (extendPositiveFamily ν r) := by
      cases r with
      | zero => omega
      | succ n => exact hν.1 n
    have hcoord (n : ℕ) :
        xiCoordinateKernel (n + 1) ∘ₘ ξmass = (ν n : Measure _) := by
      let _ : IsFiniteKernel (xiCoordinateKernel (n + 1)) :=
        isFiniteKernel_xiCoordinateKernel (Nat.succ_pos n)
      apply simplex_measure_eq_of_monomials
      intro m
      have hm := hΞcoord (extendPositiveFamily ν) hF (n + 1) (Nat.succ_pos n)
        (simplexMonomial m) (continuous_simplexMonomial m)
      rw [integral_xiCoordinateMixture (Nat.succ_pos n) ξmass _
        (continuous_simplexMonomial m), hΞeq]
      exact hm.symm
    have htail (n : ℕ) (F : FiniteMeasure (FiniteCoalescentSimplex (n + 1))) :
        OffspringMassAndTailLimits M F ↔ F = ν n := by
      have hrep := centralMomentRepresentation_iff_pairVector_and_offspringTailLimits
        M (Nat.succ_pos n) hc F
      constructor
      · intro hF'
        have h₁ := tendsto_offspringSimplexMeasureSequence_of_representation
          M (n + 1) c hc F (hrep.mpr hF')
        have h₂ := tendsto_offspringSimplexMeasureSequence_of_representation M (n + 1) c hc
          (ν n) (hν.1 n)
        exact tendsto_nhds_unique h₁ h₂
      · rintro rfl
        exact hrep.mp (hν.1 n)
    refine ⟨ν, ⟨hν, htail, ?_⟩, ?_⟩
    · have hξmass := rankedOffspringLimit_mass_one_of_pairNormalization M hc hordered hξ
      refine ⟨ξ, ⟨hξ, hξmass, hcoord, ?_⟩, fun η hη => tendsto_nhds_unique hη.1 hξ⟩
      intro α _ _
      obtain ⟨R, hR, hRu⟩ := hνR α
      refine ⟨R, ⟨hR.1, hR.2, ?_⟩, fun S hS => hRu S ⟨hS.1, hS.2.1⟩⟩
      funext π σ
      exact tendsto_nhds_unique
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR.1 π) σ)
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hξR α) π) σ)
    · intro η hη
      funext n
      exact (htail n (η n)).mp ((hη.2.1 n (η n)).mpr rfl)
  · rintro ⟨ν, ⟨_, hν, _⟩, _⟩ r hr
    cases r with
    | zero => omega
    | succ n => exact ⟨ν n, (hν n (ν n)).mpr rfl⟩

end Rhone.Coalescent.MohleSagitov.IntegralRates
