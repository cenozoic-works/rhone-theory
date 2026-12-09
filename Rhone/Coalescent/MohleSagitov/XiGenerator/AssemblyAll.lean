/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.Assembly
public import Rhone.Coalescent.MohleSagitov.XiGenerator.RGroupLeaf
public import Rhone.Coalescent.MohleSagitov.RankedCentralLeafGen

/-! # Every sample size: the generator limit is the Xi generator -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain
open scoped ENNReal

theorem exists_antitone_enum (k : ℕ →₀ ℕ) :
    ∃ e : Fin k.support.card → ℕ, Function.Injective e ∧
      (∀ s, s ∈ k.support ↔ ∃ t, e t = s) ∧ Antitone (fun t => k (e t)) := by
  classical
  let g : Fin k.support.card → ℕ := fun l => ((k.support.equivFin).symm l : ℕ)
  have hg : Function.Injective g := fun a b h =>
    (k.support.equivFin).symm.injective (Subtype.ext h)
  let σ : Equiv.Perm (Fin k.support.card) :=
    Tuple.sort (α := OrderDual ℕ) (fun l => k (g l))
  have hσ : Antitone fun t => k (g (σ t)) :=
    Tuple.monotone_sort (α := OrderDual ℕ) (fun l => k (g l))
  refine ⟨fun t => g (σ t), hg.comp σ.injective, ?_, hσ⟩
  intro s
  constructor
  · intro hs
    refine ⟨σ.symm (k.support.equivFin ⟨s, hs⟩), ?_⟩
    simp [g]
  · rintro ⟨t, rfl⟩
    exact ((k.support.equivFin).symm (σ t)).2

section Leaf

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5; schweinsberg2000, Thm 2, eq. (11). -/
theorem leaf_identity_enum (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) (ν : Measure RankedSimplex)
    (h1 : ∀ m, 2 ≤ m → ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment
        (fun _ : Fin 1 => m) / (c N * (N : ℝ) ^ (m - 1))) atTop (𝓝 L) ∧
      ∫ x, rankedSimplexCentralPower m x ∂ν = L)
    (h2 : ∀ (r : ℕ) (k : Fin r → ℕ), 2 ≤ r → (∀ j, 2 ≤ k j) → Antitone k → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L) ∧
      ∫ x, rankedSimplexDistinctCentral k x ∂ν = L)
    {r : ℕ} (hr : 1 ≤ r) (e : Fin r → ℕ) (he : Function.Injective e) (k : ℕ →₀ ℕ)
    (hs : ∀ s, s ∈ k.support ↔ ∃ t, e t = s) (hk2 : ∀ t, 2 ≤ k (e t))
    (hanti : Antitone fun t => k (e t)) :
    IntegralRates.centralProfileIntegral F k = xiCentralLeaf (ν.map simplexToMass) k := by
  have hsym : ∀ r, 0 < r →
      SymmetricSimplexMeasure (F r : Measure (FiniteCoalescentSimplex r)) :=
    fun r hr => (hF r hr).1
  rw [xiCentralLeaf_map_enum ν hr e he k hs hk2,
    IntegralRates.centralProfileIntegral_eq_of_enum F hsym k hr e he hs]
  have hlim := (hF r hr).2 (fun t => k (e t)) hk2
  by_cases hr2 : 2 ≤ r
  · obtain ⟨L, hL, hLν⟩ := h2 r (fun t => k (e t)) hr2 hk2 hanti
    exact (tendsto_nhds_unique hlim hL).trans hLν.symm
  · obtain rfl : r = 1 := by omega
    obtain ⟨L, hL, hLν⟩ := h1 (k (e 0)) (hk2 0)
    have hexp : (∑ t : Fin 1, k (e t)) - 1 = k (e 0) - 1 := by simp
    have hkk : (fun t : Fin 1 => k (e t)) = fun _ => k (e 0) :=
      funext fun t => by rw [Subsingleton.elim t 0]
    rw [hkk] at hlim
    simp only [Fin.sum_univ_one] at hlim
    have hI := tendsto_nhds_unique hlim hL
    have hG : ∀ x, rankedSimplexDistinctCentral (fun t : Fin 1 => k (e t)) x =
        rankedSimplexCentralPower (k (e 0)) x := fun x =>
      rankedSimplexDistinctCentral_one _ x
    simp only [hG, hLν]
    exact hI

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5; schweinsberg2000, Thm 2, eq. (11). -/
theorem leaf_identity_all (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) (ν : Measure RankedSimplex)
    (h1 : ∀ m, 2 ≤ m → ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment
        (fun _ : Fin 1 => m) / (c N * (N : ℝ) ^ (m - 1))) atTop (𝓝 L) ∧
      ∫ x, rankedSimplexCentralPower m x ∂ν = L)
    (h2 : ∀ (r : ℕ) (k : Fin r → ℕ), 2 ≤ r → (∀ j, 2 ≤ k j) → Antitone k → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L) ∧
      ∫ x, rankedSimplexDistinctCentral k x ∂ν = L) :
    ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) →
      IntegralRates.centralProfileIntegral F k = xiCentralLeaf (ν.map simplexToMass) k := by
  intro k hk1 hk2
  obtain ⟨e, he, hs, hanti⟩ := exists_antitone_enum k
  have hr : 1 ≤ k.support.card := by
    obtain ⟨i, hi⟩ := hk2
    exact card_pos.mpr ⟨i, Finsupp.mem_support_iff.mpr (by omega)⟩
  have hk2' : ∀ t, 2 ≤ k (e t) := fun t => by
    have hmem : e t ∈ k.support := (hs _).mpr ⟨t, rfl⟩
    have h0 := Finsupp.mem_support_iff.mp hmem
    have := hk1 (e t)
    omega
  exact leaf_identity_enum M c F hF ν h1 h2 hr e he k hs hk2' hanti

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5; schweinsberg2000, Thm 2, eq. (11). -/
theorem exists_xi_generator_limit (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
          atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q) := by
  obtain ⟨ν, hfin, h1, h2⟩ := exists_finiteMeasure_leaf_moments_gen M
    (fun N => (M N).pairCoalProb) hc hordered
  have hΞ : IsFiniteMeasure (ν.map simplexToMass) := Measure.isFiniteMeasure_map ν simplexToMass
  refine ⟨ν.map simplexToMass, hΞ, ?_⟩
  intro α _ _
  obtain ⟨F, hF, R, hR⟩ := IntegralRates.exists_sourceFamily_and_rateChain M hc hordered α
  have hQ := rateChain_Q_eq_xiPartitionChain_of_leaves M (fun N => (M N).pairCoalProb) F hF
    (ν.map simplexToMass)
    (fun k hk1 hk2 => leaf_identity_all M (fun N => (M N).pairCoalProb) F hF ν
      (fun m hm => h1 m hm) (fun r k hr hk ha => h2 r k hr hk ha) k hk1 hk2) R hR
  rw [← hQ]
  exact hR

end Leaf

end Rhone.Coalescent.MohleSagitov.XiExpansion
