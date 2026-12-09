/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.SharpAlmostSure
public import Rhone.Coalescent.Pedigree.CoherentHorizon

/-! # Sharp joint convergence and the independent pedigree product law -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]

theorem ae_tendsto_mendelQuenchedJoint_iff_summable
    {H : Type*} [Countable H] [Nonempty H] (T : H → ℝ) (hT : ∀ h, 0 < T h)
    [MeasurableSpace (∀ h, D (T h) (MendelPartition A))]
    [BorelSpace (∀ h, D (T h) (MendelPartition A))]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ → ℕ) (hGrow : Tendsto p atTop atTop)
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n)) {a b : A} (hab : a ≠ b)
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n)))
    (hIndep : iIndepFun (fun n ω => G n ω 0) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => mendelQuenchedJointGridPathLaw T hT (p n) (x n) (G n ω))
        atTop (𝓝 (mendelKingmanJointCompactLaw (A := A) T hT)) ↔
      Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)) := by
  by_cases hs : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ))
  · exact (ae_tendsto_mendelQuenchedJoint_of_summable T hT μ p hs x hx G hG hLaw).mono
      (fun _ h => ⟨fun _ => hs, fun _ => h⟩)
  · let h₀ : H := Classical.choice inferInstance
    let : ∀ h, MeasurableSpace (D (T h) (MendelPartition A)) := fun _ => borel _
    let : ∀ h, BorelSpace (D (T h) (MendelPartition A)) := fun _ => ⟨rfl⟩
    filter_upwards [ae_not_tendsto_mendelQuenchedCompact_of_not_summable
      μ (hT h₀) p hGrow hs x hx hab G hG hLaw hIndep] with ω hω
    refine ⟨fun h => ?_, fun h => (hs h).elim⟩
    have hMarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      (continuous_apply h₀)
    rw [map_mendelKingmanJointCompactLaw_apply] at hMarg
    simp_rw [map_mendelQuenchedJointGridPathLaw_apply] at hMarg
    exact (hω hMarg).elim

abbrev MendelPedigreeSequence (A : Type*) [Fintype A] (p : ℕ → ℕ) :=
  (n : ℕ) → ℕ → PedigreeLayer (MendelKingmanPop A (p n))

noncomputable def independentMendelPedigreeSequenceLaw (p : ℕ → ℕ) :
    Measure (MendelPedigreeSequence A p) :=
  Measure.infinitePi (fun n => mendelPedigreeLaw (MendelKingmanPop A (p n)))

noncomputable instance (p : ℕ → ℕ) :
    IsProbabilityMeasure (independentMendelPedigreeSequenceLaw (A := A) p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem ae_independentMendelPedigreeSequenceLaw_tendsto_compact_iff
    {T : ℝ} [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))]
    (hT : 0 < T) (p : ℕ → ℕ) (hGrow : Tendsto p atTop atTop)
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n)) {a b : A} (hab : a ≠ b) :
    ∀ᵐ ω ∂independentMendelPedigreeSequenceLaw (A := A) p,
      Tendsto (fun n => mendelQuenchedGridPathLaw hT (p n) (x n) (ω n))
        atTop (𝓝 (mendelKingmanCompactLaw (A := A) hT)) ↔
      Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)) := by
  apply ae_tendsto_mendelQuenchedCompact_iff_summable _ hT p hGrow x hx hab
    (fun n (ω : MendelPedigreeSequence A p) => ω n)
  · exact measurable_pi_apply
  · intro n
    exact Measure.infinitePi_map_eval _ n
  · exact iIndepFun_infinitePi
      (P := fun n => mendelPedigreeLaw (MendelKingmanPop A (p n)))
      (X := fun _ ω => ω 0) fun _ => measurable_pi_apply 0

private theorem map_liftProbabilityMeasureToSupport
    {E : Type*} [MeasurableSpace E] {K : Set E} (hK : MeasurableSet K)
    (ν : ProbabilityMeasure E) (hν : ∀ᵐ w ∂(ν : Measure E), w ∈ K) :
    (liftProbabilityMeasureToSupport hK ν hν).map Subtype.val = ν := by
  apply Subtype.ext
  change ((ν : Measure E).comap Subtype.val).map Subtype.val = _
  rw [(MeasurableEmbedding.subtype_coe hK).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem hν

theorem ae_tendsto_mendelQuenchedCoherentPath_iff_summable
    [MeasurableSpace (∀ n, D (mendelIntegerHorizon n) (MendelPartition A))]
    [BorelSpace (∀ n, D (mendelIntegerHorizon n) (MendelPartition A))]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ → ℕ) (hGrow : Tendsto p atTop atTop)
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n)) {a b : A} (hab : a ≠ b)
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n)))
    (hIndep : iIndepFun (fun n ω => G n ω 0) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => mendelQuenchedCoherentPathLaw (p n) (x n) (G n ω)) atTop
        (𝓝 (mendelKingmanCoherentPathLaw (A := A))) ↔
      Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)) := by
  by_cases hs : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ))
  · exact (ae_tendsto_mendelQuenchedCoherentPath_of_summable μ p hs x hx G hG hLaw).mono
      (fun _ h => ⟨fun _ => hs, fun _ => h⟩)
  · filter_upwards [ae_tendsto_mendelQuenchedJoint_iff_summable mendelIntegerHorizon
      mendelIntegerHorizon_pos μ p hGrow x hx hab G hG hLaw hIndep] with ω hω
    refine ⟨fun h => ?_, fun h => (hs h).elim⟩
    have hMarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      (continuous_subtype_val (p := fun v => SameHorizonOverlap (S := MendelPartition A) v))
    have hEq (n : ℕ) : (mendelQuenchedCoherentPathLaw (p n) (x n) (G n ω)).map
        (Subtype.val : MendelCoherentHorizonPath A → ∀ j, D (mendelIntegerHorizon j)
          (MendelPartition A)) =
          mendelQuenchedJointGridPathLaw mendelIntegerHorizon mendelIntegerHorizon_pos
            (p n) (x n) (G n ω) :=
      map_liftProbabilityMeasureToSupport _ _ _
    have hEq₀ : (mendelKingmanCoherentPathLaw (A := A)).map
        (Subtype.val : MendelCoherentHorizonPath A → ∀ j, D (mendelIntegerHorizon j)
          (MendelPartition A)) =
          mendelKingmanJointCompactLaw mendelIntegerHorizon mendelIntegerHorizon_pos :=
      map_liftProbabilityMeasureToSupport _ _ _
    rw [hEq₀] at hMarg
    exact hω.mp (hMarg.congr hEq)

end Rhone.Coalescent.PedigreeConditioning
