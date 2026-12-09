/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.AssemblyGeneralScale
public import Rhone.Coalescent.Xi.Uniqueness

/-! # Weak convergence of the full ranked offspring sequence -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Filter Finset Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain
open scoped NNReal ENNReal Matrix

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, eq. (16). -/
def rankedOffspringFiniteMeasureSeq (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (N : ℕ) : FiniteMeasure RankedSimplex :=
  ⟨rankedOffspringMeasureSeq M c N, inferInstance⟩

private theorem ranked_integral_eq_of_cluster {W : ℕ → FiniteMeasure RankedSimplex}
    {ν : FiniteMeasure RankedSimplex} (hν : MapClusterPt ν atTop W)
    {f : RankedSimplex → ℝ} (hf : Continuous f) {L : ℝ}
    (hL : Tendsto (fun n => ∫ x, f x ∂(W n : Measure _)) atTop (𝓝 L)) :
    (∫ x, f x ∂(ν : Measure _)) = L := by
  have hc := FiniteMeasure.continuous_integral_continuousMap
    (⟨f, hf⟩ : C(RankedSimplex, ℝ))
  have ht : Tendsto (fun μ : FiniteMeasure RankedSimplex => ∫ x, f x ∂(μ : Measure _))
      (Filter.map W atTop) (𝓝 L) := by
    rwa [tendsto_map'_iff]
  exact eq_of_nhds_neBot (hν.map hc.continuousAt ht)

/-- Source: mohle_sagitov1999_preprint, eq. (16), Prop. 4, 6. -/
theorem tendsto_rankedOffspringMeasureSeq (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ ν : FiniteMeasure RankedSimplex,
      Tendsto (rankedOffspringFiniteMeasureSeq M c) atTop (𝓝 ν) ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 (xiPartitionChain (α := α) ((ν : Measure _).map simplexToMass)).Q) := by
  let W := rankedOffspringFiniteMeasureSeq M c
  obtain ⟨L, hL, hpair⟩ := tendsto_rankedCentral_moment M c hc hordered 2 le_rfl
  have hmass : Tendsto (fun N => ((W N).mass : ℝ)) atTop (𝓝 L) := by
    apply hpair.congr
    intro N
    simp only [rankedSimplexCentralPower_two, integral_const, smul_eq_mul, mul_one, Measure.real]
    change (((W N : Measure RankedSimplex) Set.univ).toReal) = ((W N).mass : ℝ)
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  let C : ℝ≥0 := (|L| + 1).toNNReal
  have hC : ∀ᶠ N in atTop, W N ∈ {μ : FiniteMeasure RankedSimplex | μ.mass ≤ C} := by
    filter_upwards [hmass.eventually (eventually_lt_nhds
      (show L < |L| + 1 from by linarith [le_abs_self L]))] with N hN
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ |L| + 1)]
    exact hN.le
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace RankedSimplex C
  obtain ⟨ν, _, hν⟩ := hK.exists_mapClusterPt_of_frequently hC.frequently
  have hgenerator (μ : FiniteMeasure RankedSimplex) (hμ : MapClusterPt μ atTop W)
      (α : Type) [Fintype α] [DecidableEq α] :
      Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 (xiPartitionChain (α := α) ((μ : Measure _).map simplexToMass)).Q) := by
    let hfin : IsFiniteMeasure ((μ : Measure _).map simplexToMass) :=
      Measure.isFiniteMeasure_map _ simplexToMass
    apply tendsto_xiGenerator_of_source_leaf_family M c hc hordered
    intro F hF
    apply leaf_identity_all M c F hF (μ : Measure RankedSimplex)
    · intro m hm
      obtain ⟨A, hA, hI⟩ := tendsto_rankedCentral_moment M c hc hordered m hm
      exact ⟨A, hA, ranked_integral_eq_of_cluster hμ
        (continuous_rankedSimplexCentralPower hm) hI⟩
    · intro r k hr hk ha
      obtain ⟨A, hA⟩ := hordered r k (by omega) hk ha
      have hpair' : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
          (c N * (N : ℝ))) atTop (𝓝 L) := by simpa using hL
      have herr := tendsto_distinct_sub_canonical_gen M c hc hpair' hr k hk
      have hI : Tendsto (fun N => ∫ x, rankedSimplexDistinctCentral k x ∂(W N : Measure _))
          atTop (𝓝 A) := by
        change Tendsto (fun N => ∫ x, rankedSimplexDistinctCentral k x
          ∂rankedOffspringMeasureSeq M c N) atTop (𝓝 A)
        simpa only [zero_add, sub_add_cancel] using herr.add hA
      exact ⟨A, hA, ranked_integral_eq_of_cluster hμ
        (continuous_rankedSimplexDistinctCentral k hk (by omega)) hI⟩
  refine ⟨ν, ?_, hgenerator ν hν⟩
  apply hK.tendsto_nhds_of_unique_mapClusterPt hC
  intro μ _ hμ
  let hfinμ : IsFiniteMeasure ((μ : Measure _).map simplexToMass) :=
    Measure.isFiniteMeasure_map _ simplexToMass
  let hfinν : IsFiniteMeasure ((ν : Measure _).map simplexToMass) :=
    Measure.isFiniteMeasure_map _ simplexToMass
  have heq : ((μ : Measure _).map simplexToMass) = (ν : Measure _).map simplexToMass :=
    xiPartitionChain_measure_injective_of_fin _ _ fun n => by
      funext π σ
      exact tendsto_nhds_unique
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hgenerator μ hμ (Fin n)) π) σ)
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hgenerator ν hν (Fin n)) π) σ)
  apply FiniteMeasure.toMeasure_injective
  have hh := congrArg (Measure.map massToSimplex) heq
  have hcomp : massToSimplex ∘ simplexToMass = id := funext massToSimplex_simplexToMass
  simpa [Measure.map_map measurable_massToSimplex measurable_simplexToMass, hcomp] using hh

end Rhone.Coalescent.MohleSagitov.XiExpansion
