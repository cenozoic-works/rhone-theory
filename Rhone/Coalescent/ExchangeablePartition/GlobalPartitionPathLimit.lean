/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.GlobalPartitionPath
public import Rhone.Coalescent.Xi.InfiniteAffineClockLimit

/-! # Weak convergence of global partition paths in the integer-horizon J1 topology -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Rhone.MarkovChain
open scoped NNReal

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_globalPartitionPathProbabilityMeasure_of_restrictions
    {μ : ℕ → ProbabilityMeasure GlobalPartitionPath} {ν : ProbabilityMeasure GlobalPartitionPath}
    (h :
      let : MeasurableSpace XiInfinitePathSpace := borel _
      let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
      Tendsto (fun N => (μ N).map globalPartitionRestrictions) atTop
        (𝓝 (ν.map globalPartitionRestrictions))) :
    Tendsto μ atTop (𝓝 ν) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  have hm : Measurable globalPartitionRestrictions :=
    isEmbedding_globalPartitionRestrictions.continuous.measurable
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have hU' : IsOpen[(inferInstance : TopologicalSpace XiInfinitePathSpace).induced
      globalPartitionRestrictions] U := hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU'
  have hObs := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV
  simpa only [ProbabilityMeasure.map_apply' _ hm.aemeasurable hV.measurableSet] using hObs

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_globalPartitionPath_of_restrictions
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {Ω' : Type*} [MeasurableSpace Ω']
    {μ : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (μ N)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ N, Ω N → GlobalPartitionPath} {Z : Ω' → GlobalPartitionPath}
    (hX : ∀ N, AEMeasurable (X N) (μ N)) (hZ : AEMeasurable Z ν)
    (h :
      let : MeasurableSpace XiInfinitePathSpace := borel _
      let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
      TendstoInDistribution (fun N => globalPartitionRestrictions ∘ X N) atTop
        (globalPartitionRestrictions ∘ Z) μ ν) :
    TendstoInDistribution X atTop Z μ ν := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  have hm : Measurable globalPartitionRestrictions :=
    isEmbedding_globalPartitionRestrictions.continuous.measurable
  refine ⟨hX, hZ, tendsto_globalPartitionPathProbabilityMeasure_of_restrictions ?_⟩
  let μX (N : ℕ) : ProbabilityMeasure GlobalPartitionPath := ⟨(μ N).map (X N), inferInstance⟩
  let νZ : ProbabilityMeasure GlobalPartitionPath := ⟨ν.map Z, inferInstance⟩
  change Tendsto (fun N => (μX N).map globalPartitionRestrictions) atTop
    (𝓝 (νZ.map globalPartitionRestrictions))
  have hEnd : νZ.map globalPartitionRestrictions =
        (⟨ν.map (globalPartitionRestrictions ∘ Z), inferInstance⟩ :
          ProbabilityMeasure XiInfinitePathSpace) :=
    Subtype.ext (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ)
  rw [hEnd]
  apply h.tendsto.congr
  intro N
  exact Subtype.ext (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hX N)).symm

private theorem integerGridPath_apply_of_nonpos {T c : ℝ} {A : Type*} [TopologicalSpace A]
    (hc : c ≤ 0) (hT : 0 < T) (w : ℕ → A) (t : Set.Icc (0 : ℝ) T) :
    Rhone.MarkovChain.integerGridPath c hT w t = w 0 := by
  have hk : ⌊T / c⌋₊ = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos hT.le hc)
  unfold Rhone.MarkovChain.integerGridPath
  generalize ⌊T / c⌋₊ = k at *
  subst k
  exact finiteArrivalPath_apply_of_latest hT _ (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) t 0 (fun i => Fin.elim0 i)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem coherent_infiniteDiscreteGridPath (a : ℝ) (w : ℕ → EInf) :
    CoherentPartitionPathFamily (infiniteDiscreteGridPath a w) := by
  intro h j t hh hj
  unfold infiniteDiscreteGridPath
  rcases le_or_gt a 0 with ha | ha
  · rw [integerGridPath_apply_of_nonpos ha, integerGridPath_apply_of_nonpos ha]
  · rw [integerGridPath_apply ha, integerGridPath_apply ha]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def globalInfiniteDiscreteGridPath (a : ℝ) (w : ℕ → EInf) : GlobalPartitionPath :=
  reconstructGlobalPartitionPath (infiniteDiscreteGridPath a w)
    (coherent_infiniteDiscreteGridPath a w)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem globalPartitionRestrictions_globalInfiniteDiscreteGridPath (a : ℝ) (w : ℕ → EInf) :
    globalPartitionRestrictions (globalInfiniteDiscreteGridPath a w) =
      infiniteDiscreteGridPath a w :=
  globalPartitionRestrictions_reconstruct _ _

private theorem exists_time_in_horizon (t : ℝ≥0) : ∃ n, (t : ℝ) ≤ xiIntegerHorizon n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  refine ⟨n, hn.le.trans ?_⟩
  unfold xiIntegerHorizon
  push_cast
  linarith

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem globalInfiniteDiscreteGridPath_apply {a : ℝ} (ha : 0 < a) (w : ℕ → EInf) (t : ℝ≥0) :
    (globalInfiniteDiscreteGridPath a w).val t = w ⌊(t : ℝ) / a⌋₊ := by
  obtain ⟨n, hn⟩ := exists_time_in_horizon t
  exact (reconstructGlobalPartitionPath_apply _ _ n t hn).trans
    (infiniteDiscreteGridPath_apply ha w n ⟨t, t.property, hn⟩)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_globalInfiniteDiscreteGridPath (a : ℝ) :
    Measurable (globalInfiniteDiscreteGridPath a) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  exact measurable_reconstructGlobalPartitionPath.comp
    ((measurable_infiniteDiscreteGridPath a).subtype_mk (h := coherent_infiniteDiscreteGridPath a))

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem coherent_xiInfinitePartitionPathFamily (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (p : ℝ≥0 → EInf) : CoherentPartitionPathFamily (xiInfinitePartitionPathFamily Ξ p) :=
  fun _ _ _ _ _ => rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiGlobalPartitionPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (p : ℝ≥0 → EInf) : GlobalPartitionPath :=
  reconstructGlobalPartitionPath (xiInfinitePartitionPathFamily Ξ p)
    (coherent_xiInfinitePartitionPathFamily Ξ p)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem globalPartitionRestrictions_xiGlobalPartitionPath
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (p : ℝ≥0 → EInf) :
    globalPartitionRestrictions (xiGlobalPartitionPath Ξ p) = xiInfinitePartitionPathFamily Ξ p :=
  globalPartitionRestrictions_reconstruct _ _

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiGlobalPartitionPath_apply (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (p : ℝ≥0 → EInf) (t : ℝ≥0) : (xiGlobalPartitionPath Ξ p).val t = xiProcess Ξ t p := by
  obtain ⟨n, hn⟩ := exists_time_in_horizon t
  exact reconstructGlobalPartitionPath_apply _ _ n t hn

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiGlobalPartitionPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Measurable (xiGlobalPartitionPath Ξ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  exact measurable_reconstructGlobalPartitionPath.comp
    ((measurable_xiInfinitePartitionPathFamily Ξ).subtype_mk
      (h := coherent_xiInfinitePartitionPathFamily Ξ))

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiGlobalPartitionPathLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Measure GlobalPartitionPath :=
  (xiProcessLaw Ξ).map (xiGlobalPartitionPath Ξ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
instance isProbabilityMeasure_xiGlobalPartitionPathLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    IsProbabilityMeasure (xiGlobalPartitionPathLaw Ξ) := by
  unfold xiGlobalPartitionPathLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_xiGlobalPartitionPath Ξ).aemeasurable).mpr
    inferInstance

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiGlobalPartitionPathLaw_restrictions (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    (xiGlobalPartitionPathLaw Ξ).map globalPartitionRestrictions =
      xiInfinitePartitionPathLaw Ξ := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  have hm : Measurable globalPartitionRestrictions :=
    isEmbedding_globalPartitionRestrictions.continuous.measurable
  change ((xiProcessLaw Ξ).map (xiGlobalPartitionPath Ξ)).map globalPartitionRestrictions =
    xiInfinitePartitionPathLaw Ξ
  rw [Measure.map_map hm (measurable_xiGlobalPartitionPath Ξ)]
  change _ = (xiProcessLaw Ξ).map (xiInfinitePartitionPathFamily Ξ)
  rw [show globalPartitionRestrictions ∘ xiGlobalPartitionPath Ξ =
    xiInfinitePartitionPathFamily Ξ from
      funext (globalPartitionRestrictions_xiGlobalPartitionPath Ξ)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_xiAffineGlobalDiscretePathLaw_grid
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {a : ℕ → ℝ} (C : ℕ → ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ N n, (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q)
    (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0)) :
    TendstoInDistribution (fun N => globalInfiniteDiscreteGridPath (a N)) atTop
      (xiGlobalPartitionPath Ξ)
      (fun N => xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hC N)) (xiProcessLaw Ξ) := by
  apply tendstoInDistribution_globalPartitionPath_of_restrictions
    (fun N => (measurable_globalInfiniteDiscreteGridPath (a N)).aemeasurable)
    (measurable_xiGlobalPartitionPath Ξ).aemeasurable
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  exact (tendstoInDistribution_xiAffineInfiniteDiscretePathLaw_grid Ξ C hC hc hc0).congr
    (fun N => Eventually.of_forall fun p =>
      (globalPartitionRestrictions_globalInfiniteDiscreteGridPath (a N) p).symm)
    (Eventually.of_forall fun p => (globalPartitionRestrictions_xiGlobalPartitionPath Ξ p).symm)

end Rhone.Coalescent.ExchangeablePartition

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def populationGlobalGridPath {N : ℕ} (c : ℝ)
    (w : ℕ → XiPrefixState N) : GlobalPartitionPath :=
  globalInfiniteDiscreteGridPath c (populationInfiniteDiscretePath w)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_populationGlobalGridPath {N : ℕ} (c : ℝ) :
    Measurable (populationGlobalGridPath (N := N) c) :=
  (measurable_globalInfiniteDiscreteGridPath c).comp (measurable_populationInfiniteDiscretePath N)

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem globalPartitionRestrictions_populationGlobalGridPath {N : ℕ} (c : ℝ)
    (w : ℕ → XiPrefixState N) :
    globalPartitionRestrictions (populationGlobalGridPath c w) = populationInfiniteGridPath c w :=
  (globalPartitionRestrictions_globalInfiniteDiscreteGridPath c _).trans
    (infiniteDiscreteGridPath_populationInfiniteDiscretePath c w)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_populationGlobalGridPath_of_generator
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : ∀ n : ℕ, Tendsto (fun N => fun π σ : XiPrefixState n =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q)) :
    TendstoInDistribution (fun N => populationGlobalGridPath (c N)) atTop
      (xiGlobalPartitionPath Ξ) (fun N => (M N).populationAncestralLaw) (xiProcessLaw Ξ) := by
  apply tendstoInDistribution_globalPartitionPath_of_restrictions
    (fun N => (measurable_populationGlobalGridPath (c N)).aemeasurable)
    (measurable_xiGlobalPartitionPath Ξ).aemeasurable
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  exact (tendstoInDistribution_populationInfiniteGridPath_of_generator M c Ξ hc hc0 hG).congr
    (fun N => Eventually.of_forall fun p =>
      (globalPartitionRestrictions_populationGlobalGridPath (c N) p).symm)
    (Eventually.of_forall fun p => (globalPartitionRestrictions_xiGlobalPartitionPath Ξ p).symm)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendstoInDistribution_populationGlobalGridPath
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      TendstoInDistribution (fun N => populationGlobalGridPath (c N)) atTop
        (xiGlobalPartitionPath Ξ) (fun N => (M N).populationAncestralLaw) (xiProcessLaw Ξ) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  exact ⟨Ξ, hfin, tendstoInDistribution_populationGlobalGridPath_of_generator
    M c Ξ hc hc0 (fun n => hG (Fin n))⟩

end Rhone.MarkovChain.CanningsModel
