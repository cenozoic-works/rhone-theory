/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.SharpAlmostSure

/-! # The sharp compact limit along arbitrary adult population sizes -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  {T : ℝ} [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))]

noncomputable def mendelPopulationGridPathLaw (hT : 0 < T) (M : ℕ)
    (x : A → GeneSlot (Fin M)) (G : ℕ → PedigreeLayer (Fin M)) :
    ProbabilityMeasure (D T (MendelPartition A)) := by
  let c : ℝ := 1 / ((2 * M : ℕ) : ℝ)
  let e (w : ℕ → A → GeneSlot (Fin M)) (n : ℕ) := kerPartition (w n)
  let f := integerGridPath c hT ∘ e
  letI := isProbabilityMeasure_mendelSamplePathLaw G 0 x
  have he : Measurable e := Measurable.of_eval fun n =>
    (Measurable.of_discrete (f := kerPartition)).comp (measurable_pi_apply n)
  have hf : Measurable f := (measurable_integerGridPath c hT).comp he
  exact ⟨(mendelSamplePathLaw G 0 x).map f,
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance⟩

theorem mendelPopulationGridPathLaw_offset (hT : 0 < T) (p : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A p))
    (G : ℕ → PedigreeLayer (MendelKingmanPop A p)) :
    mendelPopulationGridPathLaw hT (p + Fintype.card A + 1) x G =
      mendelQuenchedGridPathLaw hT p x G := rfl

private theorem ae_tendsto_mendelPopulationGridPathLaw_iff_of_large
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : 0 < T) (M : ℕ → ℕ) [∀ n, Nonempty (Fin (M n))]
    (hGrow : Tendsto M atTop atTop) (hLarge : ∀ n, Fintype.card A + 1 ≤ M n)
    (x : (n : ℕ) → A → GeneSlot (Fin (M n))) (hx : ∀ n, Function.Injective (x n))
    {a b : A} (hab : a ≠ b)
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (Fin (M n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (Fin (M n)))
    (hIndep : iIndepFun (fun n ω => G n ω 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mendelPopulationGridPathLaw hT (M n) (x n) (G n ω)) atTop
      (𝓝 (mendelKingmanCompactLaw (A := A) hT)) ↔ Summable (fun n => 1 / (M n : ℝ)) := by
  have hIndex : ∃ p : ℕ → ℕ, M = fun n => p n + Fintype.card A + 1 := by
    refine ⟨fun n => M n - (Fintype.card A + 1), funext fun n => ?_⟩
    have hn := hLarge n
    change M n = M n - (Fintype.card A + 1) + Fintype.card A + 1
    omega
  obtain ⟨p, hp⟩ := hIndex
  have hpGrow : Tendsto p atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [hGrow.eventually_ge_atTop (k + Fintype.card A + 1)] with n hn
    rw [hp] at hn
    change k + Fintype.card A + 1 ≤ p n + Fintype.card A + 1 at hn
    omega
  subst M
  simpa only [mendelPopulationGridPathLaw_offset, Fintype.card_fin] using
    ae_tendsto_mendelQuenchedCompact_iff_summable μ hT p hpGrow x hx hab G hG hLaw hIndep

theorem ae_tendsto_mendelPopulationGridPathLaw_iff_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : 0 < T) (M : ℕ → ℕ) [∀ n, Nonempty (Fin (M n))]
    (hGrow : Tendsto M atTop atTop)
    (x : (n : ℕ) → A → GeneSlot (Fin (M n))) (hx : ∀ n, Function.Injective (x n))
    {a b : A} (hab : a ≠ b)
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (Fin (M n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (Fin (M n))) (hIndep : iIndepFun G μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mendelPopulationGridPathLaw hT (M n) (x n) (G n ω)) atTop
      (𝓝 (mendelKingmanCompactLaw (A := A) hT)) ↔ Summable (fun n => 1 / (M n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop (Fintype.card A + 1))
  let k (n : ℕ) := n + N
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  have hInj : Function.Injective k := fun _ _ h => Nat.add_right_cancel h
  let M' := M ∘ k
  let : ∀ n, Nonempty (Fin (M' n)) := fun n =>
    inferInstanceAs (Nonempty (Fin (M (k n))))
  have hLarge (n : ℕ) : Fintype.card A + 1 ≤ M' n := hN (k n) (Nat.le_add_left N n)
  have hFirst : iIndepFun (fun n ω => G (k n) ω 0) μ :=
    (hIndep.precomp hInj).comp (fun _ p => p 0) (fun _ => measurable_pi_apply 0)
  have hTail := ae_tendsto_mendelPopulationGridPathLaw_iff_of_large μ hT M' (hGrow.comp hk)
    hLarge (fun n => x (k n)) (fun n => hx (k n)) hab (fun n => G (k n)) (fun n => hG (k n))
    (fun n => hLaw (k n)) hFirst
  filter_upwards [hTail] with ω hω
  exact ((tendsto_add_atTop_iff_nat N).symm.trans hω).trans (summable_nat_add_iff N)

end Rhone.Coalescent.PedigreeConditioning
