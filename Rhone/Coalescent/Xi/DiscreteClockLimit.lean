/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsPopulationDiscreteLimit
public import Rhone.Probability.WeakConvergence.ProductWeakLimit
public import Rhone.MarkovChain.JumpProcesses.UncappedJointHorizonRelabel
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldFDD

/-! # Vanishing discrete clocks for the coherent infinite Xi process -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def discreteSampleGridPath (c : ℝ) (w : DiscreteSamplePathSpace) :
    XiPathSpace :=
  fun i => integerGridPath c (xiIntegerHorizon_pos i.2) (fun t => w (i.1, t))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem discreteSampleGridPath_apply {c : ℝ} (hc : 0 < c) (w : DiscreteSamplePathSpace)
    (i : ℕ × ℕ) (t : Set.Icc (0 : ℝ) (xiIntegerHorizon i.2)) :
    discreteSampleGridPath c w i t = w (i.1, ⌊(t : ℝ) / c⌋₊) :=
  integerGridPath_apply hc (xiIntegerHorizon_pos i.2) _ t

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_discreteSampleGridPath (c : ℝ) :
    @Measurable DiscreteSamplePathSpace XiPathSpace _ (borel _)
      (discreteSampleGridPath c) := by
  apply measurable_pi_of_mem_dependent_finiteMeshPaths (fun i : ℕ × ℕ => XiPrefixState i.1)
    (fun i => xiIntegerHorizon i.2)
  · intro i
    let : MeasurableSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := borel _
    let : BorelSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := ⟨rfl⟩
    exact (measurable_integerGridPath c (xiIntegerHorizon_pos i.2)).comp
      (Measurable.of_eval fun t => measurable_pi_apply (i.1, t))
  · intro w i
    unfold discreteSampleGridPath integerGridPath
    exact finiteArrivalPath_mem_finiteMeshPaths (xiIntegerHorizon_pos i.2) _ _

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiAffineDiscretePathLaw (a : ℝ) (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) :
    Measure DiscreteSamplePathSpace :=
  discreteSamplePathLaw C (CanningsModel.xi_affine_transition_lumps Ξ a C hC)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
instance isProbabilityMeasure_xiAffineDiscretePathLaw
    (a : ℝ) (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) :
    IsProbabilityMeasure (xiAffineDiscretePathLaw Ξ a C hC) := by
  unfold xiAffineDiscretePathLaw
  infer_instance

variable {a : ℕ → ℝ} (C : ℕ → ∀ n, FinChain (XiPrefixState n))
variable (hC : ∀ N n, (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q)

include hC in
omit [∀ n, MetricSpace (XiPrefixState n)] in
private theorem affineGenerator_tendsto (hc : ∀ᶠ N in atTop, 0 < a N) (n : ℕ) :
    Tendsto (fun N => fun π σ : XiPrefixState n =>
      ((C N n).P π σ - if π = σ then 1 else 0) / a N)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [hc] with N hN
  funext π σ
  simp only [hC, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    add_sub_cancel_left]
  field_simp

private theorem uncappedJumpHoldPath_ae_eq_finite (K : ℕ) :
    (fun p h => (xiPartitionChain (α := Fin K) Ξ).uncappedJumpHoldPath
      (xiIntegerHorizon_pos h) id p) =ᵐ[(xiPartitionChain (α := Fin K) Ξ).jumpHoldLaw ⊥]
    (fun p (h : ℕ) => (xiPartitionChain (α := Fin K) Ξ).finiteJumpHoldPath
      (k := Fintype.card (XiPrefixState K) - 1) (xiIntegerHorizon_pos h) id p) := by
  have hCard : 0 < Fintype.card (XiPrefixState K) := Fintype.card_pos_iff.mpr ⟨⊥⟩
  have hRank (x y : XiPrefixState K) (hxy : x ≠ y)
      (hQ : (xiPartitionChain (α := Fin K) Ξ).Q x y ≠ 0) : x < y := by
    apply lt_of_le_of_ne _ hxy
    by_contra h
    exact hQ (xiPartitionChain_Q_zero_of_not_le Ξ x y h)
  have h (j : ℕ) := (xiPartitionChain (α := Fin K) Ξ).ae_uncappedJumpHoldPath_eq_finite_of_rank
    id hRank ⊥ (xiIntegerHorizon_pos j)
    (k := Fintype.card (XiPrefixState K) - 1) (Nat.sub_add_cancel hCard).symm.le id
  exact (ae_all_iff.mpr h).mono fun _ hp => funext hp

include hC in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_discreteSampleGridPath_restrict
    (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0))
    (I : Finset (ℕ × ℕ)) :
    let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
    let : MeasurableSpace Y := borel _
    let : BorelSpace Y := ⟨rfl⟩
    TendstoInDistribution (fun N w => I.restrict (discreteSampleGridPath (a N) w))
      atTop (fun p => I.restrict (xiPathFamily Ξ p))
      (fun N => xiAffineDiscretePathLaw Ξ (a N) (C N) (hC N)) (xiProcessLaw Ξ) := by
  classical
  let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let K := I.sup Prod.fst
  have hI (i : I) : i.1.1 ≤ K := Finset.le_sup i.2
  let W := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState K)
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let F (w : W) : Y := fun i => skorokhodStateMap
    (continuous_of_discreteTopology : Continuous (restrictAlong (Fin.castLE (hI i)))) (w i.1.2)
  have hF : Continuous F := continuous_pi fun i =>
    (continuous_skorokhodStateMap_finite (xiIntegerHorizon_pos i.1.2).le
      (restrictAlong (Fin.castLE (hI i)))).comp (continuous_apply i.1.2)
  let X (N : ℕ) (w : ℕ → XiPrefixState K) : W := fun h =>
    integerGridPath (a N) (xiIntegerHorizon_pos h) w
  let R := xiPartitionChain (α := Fin K) Ξ
  let Z (p : (ℕ → XiPrefixState K) × (ℕ → ℝ)) : W := fun h =>
    R.uncappedJumpHoldPath (xiIntegerHorizon_pos h) id p
  let Zf (p : (ℕ → XiPrefixState K) × (ℕ → ℝ)) : W := fun h =>
    R.finiteJumpHoldPath (k := Fintype.card (XiPrefixState K) - 1) (xiIntegerHorizon_pos h) id p
  let row (p : XiPathSpace) : W := fun h => p (K, h)
  have hrow : Measurable row := (continuous_pi fun h => continuous_apply (K, h)).measurable
  have hun : TendstoInDistribution (fun N => X N) atTop Z
      (fun N => (C N K).pathLaw ⊥) (R.jumpHoldLaw ⊥) :=
    tendstoInDistribution_integerGridPath_family_uncapped_of_finite xiIntegerHorizon
      xiIntegerHorizon_pos hc hc0 (affineGenerator_tendsto Ξ C hC hc K) ⊥ id
  have hlim := hun.continuous_comp hF
  have hπ : Measurable (I.restrict : XiPathSpace → Y) := I.continuous_restrict.measurable
  refine ⟨fun N => (hπ.comp (measurable_discreteSampleGridPath (a N))).aemeasurable,
    (hπ.comp (measurable_xiPathFamily Ξ)).aemeasurable, ?_⟩
  have hEnd : (R.jumpHoldLaw ⊥).map (F ∘ Z) =
      (xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)) := by
    have hpoint : (fun p => I.restrict (xiPathFamily Ξ p)) =
        F ∘ row ∘ xiPathFamily Ξ := by
      funext p i
      apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
      intro t
      exact (xiPathFamily_restrict_overlap Ξ p (hI i) t t rfl).symm
    have hae : Z =ᵐ[R.jumpHoldLaw ⊥] Zf := uncappedJumpHoldPath_ae_eq_finite Ξ K
    rw [hpoint, ← Measure.map_map hF.measurable (hrow.comp (measurable_xiPathFamily Ξ)),
      ← Measure.map_map hrow (measurable_xiPathFamily Ξ),
      show ((xiProcessLaw Ξ).map (xiPathFamily Ξ)).map row =
        (R.jumpHoldLaw ⊥).map Zf from map_xiJointPathLaw_sample Ξ K,
      ← Measure.map_congr hae,
      AEMeasurable.map_map_of_aemeasurable hF.measurable.aemeasurable hun.aemeasurable_limit]
  have hEnd' :
      (⟨(R.jumpHoldLaw ⊥).map (F ∘ Z), inferInstance⟩ : ProbabilityMeasure Y) =
        ⟨(xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)), inferInstance⟩ :=
    Subtype.ext hEnd
  rw [← hEnd']
  apply hlim.tendsto.congr
  intro N
  apply Subtype.ext
  symm
  let μ := xiAffineDiscretePathLaw Ξ (a N) (C N) (hC N)
  have hL : ∀ {m n} (h : m ≤ n),
      (C N n).Lumps (restrictAlong (Fin.castLE h)) (C N m) :=
    CanningsModel.xi_affine_transition_lumps Ξ (a N) (C N) (hC N)
  let f (p : DiscreteSamplePathSpace) (t : ℕ) := p (K, t)
  have hf : Measurable f := Measurable.of_eval fun t => measurable_pi_apply (K, t)
  have hmap : μ.map f = (C N K).pathLaw ⊥ :=
    map_discreteSamplePathLaw_sample (C N) hL K
  have hpoint : (fun w => I.restrict (discreteSampleGridPath (a N) w)) =ᵐ[μ] (F ∘ X N) ∘ f := by
    filter_upwards [ae_discreteSamplePathLaw_restrict (C N) hL] with w hw
    funext i
    unfold F X discreteSampleGridPath integerGridPath Finset.restrict
    simp only [Function.comp_apply, skorokhodStateMap_finiteArrivalPath]
    congr 1
    funext t
    exact (hw i.1.1 K t (hI i)).symm
  have hFX : AEMeasurable (F ∘ X N) (μ.map f) := by
    rw [hmap]
    exact hlim.forall_aemeasurable N
  change μ.map (fun p => I.restrict (discreteSampleGridPath (a N) p)) =
    ((C N K).pathLaw ⊥).map (F ∘ X N)
  rw [Measure.map_congr hpoint, ← AEMeasurable.map_map_of_aemeasurable hFX hf.aemeasurable, hmap]

include hC in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_xiAffineDiscretePathLaw_grid
    (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0)) :
    let : MeasurableSpace XiPathSpace := borel _
    let : BorelSpace XiPathSpace := ⟨rfl⟩
    TendstoInDistribution (fun N => discreteSampleGridPath (a N)) atTop (xiPathFamily Ξ)
      (fun N => xiAffineDiscretePathLaw Ξ (a N) (C N) (hC N)) (xiProcessLaw Ξ) := by
  let A (i : ℕ × ℕ) := D (xiIntegerHorizon i.2) (XiPrefixState i.1)
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let : ∀ i, MeasurableSpace (A i) := fun _ => borel _
  let : ∀ i, BorelSpace (A i) := fun _ => ⟨rfl⟩
  let P (i : ℕ × ℕ) := ↥(finiteMeshPaths (xiIntegerHorizon i.2) (XiPrefixState i.1))
  let : ∀ i, TopologicalSpace.SeparableSpace (P i) :=
    fun i => (isSeparable_finiteMeshPaths (xiIntegerHorizon i.2)).separableSpace
  let : ∀ i, SecondCountableTopology (P i) := fun _ => UniformSpace.secondCountable_of_separable _
  let Q := ∀ i, P i
  let : MeasurableSpace Q := inferInstanceAs (MeasurableSpace (∀ i, P i))
  let : BorelSpace Q := inferInstanceAs (BorelSpace (∀ i, P i))
  let f (q : Q) : XiPathSpace := fun i => (q i).val
  have hf : Continuous f := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let Z (p : ℝ≥0 → EInf) : Q := fun i =>
    ⟨xiPathFamily Ξ p i, xiCompactPath_mem_finiteMeshPaths Ξ i.1 (xiIntegerHorizon_pos i.2) p⟩
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    (measurable_xiCompactPath Ξ i.1 (xiIntegerHorizon_pos i.2)).subtype_mk
  have hGrid (N : ℕ) : Measurable (discreteSampleGridPath (a N)) :=
    measurable_discreteSampleGridPath (a N)
  have hXi : Measurable (xiPathFamily Ξ) := measurable_xiPathFamily Ξ
  refine ⟨fun N => (hGrid N).aemeasurable, hXi.aemeasurable, ?_⟩
  let μ (N : ℕ) : ProbabilityMeasure XiPathSpace :=
    ⟨(xiAffineDiscretePathLaw Ξ (a N) (C N) (hC N)).map (discreteSampleGridPath (a N)),
      inferInstance⟩
  let ν : ProbabilityMeasure Q := ⟨(xiProcessLaw Ξ).map Z, inferInstance⟩
  let η : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
    isProbabilityMeasure_xiJointPathLaw Ξ⟩
  have hη : ν.map f = η := by
    apply Subtype.ext
    change ((xiProcessLaw Ξ).map Z).map f = (xiProcessLaw Ξ).map (xiPathFamily Ξ)
    rw [Measure.map_map hf.measurable hZ]
    rfl
  change Tendsto μ atTop (𝓝 η)
  rw [← hη]
  apply tendsto_probabilityMeasure_of_finite_projections hf ν μ
  intro I
  let Y := ∀ i : I, A i
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  change Tendsto (fun N => (μ N).map (I.restrict : XiPathSpace → Y)) atTop
    (𝓝 ((ν.map f).map I.restrict))
  rw [hη]
  have hπ : Measurable (I.restrict : XiPathSpace → Y) := I.continuous_restrict.measurable
  have hlim := tendstoInDistribution_discreteSampleGridPath_restrict Ξ C hC hc hc0 I
  have hEnd : η.map I.restrict =
      (⟨(xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)),
        inferInstance⟩ : ProbabilityMeasure Y) :=
    Subtype.ext (Measure.map_map hπ hXi)
  rw [hEnd]
  apply hlim.tendsto.congr
  intro N
  exact Subtype.ext (Measure.map_map hπ (hGrid N)).symm

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def xiAffineGridProbabilityMeasure (a : ℝ)
    (C : ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ n, (C n).P = 1 + a • (xiPartitionChain (α := Fin n) Ξ).Q) :
    let : MeasurableSpace XiPathSpace := borel _
    ProbabilityMeasure XiPathSpace := by
  let : MeasurableSpace XiPathSpace := borel _
  exact ⟨(xiAffineDiscretePathLaw Ξ a C hC).map (discreteSampleGridPath a),
    (Measure.isProbabilityMeasure_map_iff (measurable_discreteSampleGridPath a).aemeasurable).mpr
      inferInstance⟩

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendsto_xiAffineGridProbabilityMeasure_of_stochastic
    (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0))
    (h : ∀ (N n : ℕ), (1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q) ∈
      Matrix.rowStochastic ℝ (XiPrefixState n)) :
    let : MeasurableSpace XiPathSpace := borel _
    let : BorelSpace XiPathSpace := ⟨rfl⟩
    Tendsto (fun N => xiAffineGridProbabilityMeasure Ξ (a N)
      (fun n => FinChain.ofRowStochastic _ (h N n)) (fun _ => rfl)) atTop
      (𝓝 (⟨xiJointPathLaw Ξ, isProbabilityMeasure_xiJointPathLaw Ξ⟩ :
        ProbabilityMeasure XiPathSpace)) := by
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let C (N n : ℕ) : FinChain (XiPrefixState n) := FinChain.ofRowStochastic _ (h N n)
  have hP (N n : ℕ) : (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q := rfl
  let : ∀ N, IsProbabilityMeasure (xiAffineDiscretePathLaw Ξ (a N) (C N) (hP N)) :=
    fun N => isProbabilityMeasure_xiAffineDiscretePathLaw Ξ (a N) (C N) (hP N)
  exact (tendstoInDistribution_xiAffineDiscretePathLaw_grid Ξ C hP hc hc0).tendsto

end Rhone.Coalescent.ExchangeablePartition
