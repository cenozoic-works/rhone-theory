/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsPopulationPathLaw

/-! # Finite collections of sample and horizon observations -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology MeasureTheory
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open External.RandomTrees.Skorokhod
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
variable [∀ n, MetricSpace (XiPrefixState n)]

private theorem restrictPopulationGridPath_eq {N K : ℕ} {I : Finset (ℕ × ℕ)}
    (hI : ∀ i ∈ I, i.1 ≤ K) (hK : K ≤ N) (c : ℝ) (w : ℕ → XiPrefixState N) (i : I) :
    populationGridPath c w i =
      skorokhodStateMap (continuous_of_discreteTopology :
        Continuous (restrictAlong (Fin.castLE (hI i i.2))))
        (integerGridPath c (xiIntegerHorizon_pos i.1.2)
          (fun t => restrictAlong (Fin.castLE hK) (w t))) := by
  unfold populationGridPath integerGridPath
  rw [dite_eq_left ((hI i i.2).trans hK), skorokhodStateMap_finiteArrivalPath]
  congr 1
  funext t
  simp only [Function.comp_apply, ← restrictAlong_comp]
  rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_populationGridPath_restrict_of_generator
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : ∀ n : ℕ, Tendsto (fun N => fun π σ : XiPrefixState n =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q))
    (I : Finset (ℕ × ℕ)) :
    let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
    let : MeasurableSpace Y := borel _
    let : BorelSpace Y := ⟨rfl⟩
    TendstoInDistribution (fun N w => I.restrict (populationGridPath (c N) w)) atTop
      (fun p => I.restrict (xiPathFamily Ξ p))
      (fun N => (M N).populationAncestralLaw) (xiProcessLaw Ξ) := by
  classical
  let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let K := I.sup Prod.fst
  have hI (i : ℕ × ℕ) (hi : i ∈ I) : i.1 ≤ K := Finset.le_sup hi
  let W := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState K)
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let row (p : XiPathSpace) : W := fun h => p (K, h)
  have hrow : Measurable row := (continuous_pi fun h => continuous_apply (K, h)).measurable
  let F (w : W) : Y := fun i =>
    skorokhodStateMap (continuous_of_discreteTopology :
      Continuous (restrictAlong (Fin.castLE (hI i i.2)))) (w i.1.2)
  have hF : Continuous F := continuous_pi fun i =>
    (continuous_skorokhodStateMap_finite (xiIntegerHorizon_pos i.1.2).le
      (restrictAlong (Fin.castLE (hI i i.2)))).comp (continuous_apply i.1.2)
  have hA : 0 < Fintype.card (XiPrefixState K) := Fintype.card_pos_iff.mpr ⟨⊥⟩
  have he : Fintype.card (XiPrefixState K) = (Fintype.card (XiPrefixState K) - 1) + 1 := by omega
  let e : Fin ((Fintype.card (XiPrefixState K) - 1) + 1) ≃ XiPrefixState K :=
    (Fintype.equivFinOfCardEq he).symm
  let R := xiPartitionChain (α := Fin K) Ξ
  let Z (p : (ℕ → XiPrefixState K) × (ℕ → ℝ)) : W := fun h =>
    R.finiteJumpHoldPath (k := Fintype.card (XiPrefixState K) - 1) (xiIntegerHorizon_pos h) id p
  let X (N : ℕ) (w : ℕ → XiPrefixState K) : W := fun h =>
    integerGridPath (c N) (xiIntegerHorizon_pos h) w
  have hlim : TendstoInDistribution (fun N => F ∘ X N) atTop (F ∘ Z)
      (fun N => (ancestralChainForAll M (Fin K) N).pathLaw ⊥) (R.jumpHoldLaw ⊥) :=
    (tendstoInDistribution_ancestral_integerGridPath_family_of_generator M c R hc hc0 (hG K)
      xiIntegerHorizon xiIntegerHorizon_pos e ⊥).continuous_comp hF
  have hproj : Measurable (I.restrict : XiPathSpace → Y) :=
    (continuous_pi fun i : I => continuous_apply i.1).measurable
  refine ⟨fun N => (hproj.comp (measurable_populationGridPath (c N))).aemeasurable,
    (hproj.comp (measurable_xiPathFamily Ξ)).aemeasurable, ?_⟩
  have hEnd : (R.jumpHoldLaw ⊥).map (F ∘ Z) =
      (xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)) := by
    have hpoint : (fun p => I.restrict (xiPathFamily Ξ p)) =
        F ∘ row ∘ xiPathFamily Ξ := by
      funext p i
      apply External.RandomTrees.Skorokhod.ext
      intro t
      exact (xiPathFamily_restrict_overlap Ξ p (hI i i.2) t t rfl).symm
    rw [hpoint, ← Measure.map_map hF.measurable (hrow.comp (measurable_xiPathFamily Ξ)),
      ← Measure.map_map hrow (measurable_xiPathFamily Ξ)]
    have hZm : AEMeasurable Z (R.jumpHoldLaw ⊥) := by
      apply Measurable.aemeasurable
      apply measurable_pi_of_mem_finiteMeshPaths xiIntegerHorizon
      · intro h
        let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState K)) := borel _
        let : BorelSpace (D (xiIntegerHorizon h) (XiPrefixState K)) := ⟨rfl⟩
        exact R.measurable_finiteJumpHoldPath (xiIntegerHorizon_pos h) id
      · exact fun p h => finiteArrivalPath_mem_finiteMeshPaths (xiIntegerHorizon_pos h) _ _
    rw [← AEMeasurable.map_map_of_aemeasurable hF.measurable.aemeasurable hZm,
      show ((xiProcessLaw Ξ).map (xiPathFamily Ξ)).map row =
        (R.jumpHoldLaw ⊥).map Z from map_xiJointPathLaw_sample Ξ K]
  have hEnd' :
      (⟨(R.jumpHoldLaw ⊥).map (F ∘ Z), inferInstance⟩ : ProbabilityMeasure Y) =
        ⟨(xiProcessLaw Ξ).map (fun p => I.restrict (xiPathFamily Ξ p)), inferInstance⟩ :=
    Subtype.ext hEnd
  rw [← hEnd']
  apply hlim.tendsto.congr'
  filter_upwards [eventually_ge_atTop K] with N hKN
  apply Subtype.ext
  symm
  let f (w : ℕ → XiPrefixState N) (t : ℕ) := restrictAlong (Fin.castLE hKN) (w t)
  have hf : Measurable f := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := restrictAlong (Fin.castLE hKN))).comp (measurable_pi_apply t)
  have hpoint : (fun w => I.restrict (populationGridPath (c N) w)) = (F ∘ X N) ∘ f := by
    funext w i
    exact restrictPopulationGridPath_eq hI hKN (c N) w i
  have hmap : (M N).populationAncestralLaw.map f =
      (ancestralChainForAll M (Fin K) N).pathLaw ⊥ := by
    rw [map_populationAncestralLaw_prefix (M N) hKN]
    simp only [ancestralChainForAll, Fintype.card_fin, dite_eq_left hKN]
  have hFX : AEMeasurable (F ∘ X N) ((M N).populationAncestralLaw.map f) := by
    rw [hmap]
    exact hlim.forall_aemeasurable N
  change _ = Measure.map (F ∘ X N) ((ancestralChainForAll M (Fin K) N).pathLaw ⊥)
  change Measure.map (fun w => I.restrict (populationGridPath (c N) w))
    (M N).populationAncestralLaw = _
  rw [hpoint, ← AEMeasurable.map_map_of_aemeasurable hFX hf.aemeasurable, hmap]

end Rhone.MarkovChain.CanningsModel
