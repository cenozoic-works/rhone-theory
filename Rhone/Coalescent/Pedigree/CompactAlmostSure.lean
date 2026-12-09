/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.CompactDeviation
public import Rhone.Coalescent.Pedigree.PedigreeAlmostSureWeak

/-! # Almost-sure compact quenched Kingman convergence on summable subsequences -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped BoundedContinuousFunction ENNReal

variable {A : Type*} [Fintype A]

private theorem tendsto_populationSubsequence_of_summable
    (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ))) :
    Tendsto p atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hδ : 0 < 1 / (Fintype.card (MendelKingmanPop A b) : ℝ) := by
    rw [Fintype.card_fin]
    positivity
  filter_upwards [hp.tendsto_atTop_zero.eventually_lt_const hδ] with n hn
  by_contra! hbn
  have hh : (Fintype.card (MendelKingmanPop A (p n)) : ℝ) ≤
      (Fintype.card (MendelKingmanPop A b) : ℝ) := by
    exact_mod_cast (show Fintype.card (MendelKingmanPop A (p n)) ≤
      Fintype.card (MendelKingmanPop A b) by simp only [Fintype.card_fin]; omega)
  have hpos : 0 < (Fintype.card (MendelKingmanPop A (p n)) : ℝ) := by
    rw [Fintype.card_fin]
    positivity
  exact (not_lt_of_ge (one_div_le_one_div_of_le hpos hh)) hn

variable [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)] {T : ℝ}
  [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem ae_tendsto_mendelQuenchedCompact_test_of_summable
    (hT : 0 < T) (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n)))
    (φ : D T (MendelPartition A) →ᵇ ℝ) (hφ : ∀ y, φ y ∈ Set.Icc 0 1) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => ∫ y, φ y ∂(mendelQuenchedGridPathLaw hT (p n) (x n) (G n ω) : Measure _))
      atTop (𝓝 (∫ y, φ y ∂(mendelKingmanCompactLaw (A := A) hT : Measure _))) := by
  have hMean := (tendsto_mendelKingmanAnnealedGridMean hT φ).comp
    (tendsto_populationSubsequence_of_summable p hp)
  apply ae_tendsto_of_summable_deviations μ _ _ hMean
  intro ε hε
  let C := mendelCompactVarianceConstant T (Fintype.card A) / ε ^ 2
  let B (n : ℕ) := {g | ε ≤
    |(∫ y, φ y ∂(mendelQuenchedGridPathLaw hT (p n) (x n) g : Measure _)) -
      mendelKingmanAnnealedGridMean hT (p n) φ|}
  have hBound (n : ℕ) : μ ((G n) ⁻¹' B n) ≤
      ENNReal.ofReal (C * (1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ))) := by
    have hB : MeasurableSet (B n) :=
      measurableSet_mendelQuenchedGridPathLaw_mem hT (p n) (x n)
        {q | ε ≤ |(∫ y, φ y ∂(q : Measure _)) - mendelKingmanAnnealedGridMean hT (p n) φ|}
    rw [← Measure.map_apply (hG n) hB, hLaw n]
    exact mendelQuenchedCompact_deviation_le hT (p n) (x n) (hx n) φ hφ ε hε
  exact ne_top_of_le_ne_top (hp.mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hBound)

theorem ae_tendsto_mendelQuenchedCompact_of_summable
    (hT : 0 < T) (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mendelQuenchedGridPathLaw hT (p n) (x n) (G n ω)) atTop
      (𝓝 (mendelKingmanCompactLaw (A := A) hT)) := by
  let K := closure (finiteMeshPaths T (MendelPartition A))
  have hClosed : IsClosed K := isClosed_closure
  have hSep : TopologicalSpace.IsSeparable K := (isSeparable_finiteMeshPaths T).closure
  apply ae_weak_tendsto_of_ae_unit_tests_on_closed_separable μ _ _ K hClosed hSep
  · intro n ω
    let f (w : ℕ → A → GeneSlot (MendelKingmanPop A (p n))) :=
      integerGridPath (mendelKingmanStep A (p n)) hT (fun j => kerPartition (w j))
    change ((mendelSamplePathLaw (G n ω) 0 (x n)).map f) Kᶜ = 0
    have hf : Measurable f :=
      (measurable_integerGridPath (mendelKingmanStep A (p n)) hT).comp
        (measurable_kerPartitionTrace (p n))
    rw [Measure.map_apply hf hClosed.measurableSet.compl]
    have hEmpty : f ⁻¹' Kᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hw (subset_closure (finiteArrivalPath_mem_finiteMeshPaths hT _ _))
    rw [hEmpty, measure_empty]
  · change (((partitionChain A).jumpHoldLaw ⊥).map
      ((partitionChain A).uncappedJumpHoldPath hT id)) Kᶜ = 0
    rw [Measure.map_apply ((partitionChain A).measurable_uncappedJumpHoldPath hT id)
      hClosed.measurableSet.compl]
    have hEmpty : ((partitionChain A).uncappedJumpHoldPath hT id) ⁻¹' Kᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      apply hw
      apply subset_closure
      rw [RateChain.uncappedJumpHoldPath]
      exact finiteArrivalPath_mem_finiteMeshPaths hT _ _
    rw [hEmpty, measure_empty]
  · exact ae_tendsto_mendelQuenchedCompact_test_of_summable μ hT p hp x hx G hG hLaw

end Rhone.Coalescent.PedigreeConditioning
