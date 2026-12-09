/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.CollapsedDiscreteRestriction
public import Rhone.Coalescent.Xi.FiniteHorizonRestrictionLimit
public import Rhone.Coalescent.Xi.Process

/-! # The global collapsed two-type genealogy from one physical population -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain ExchangeablePartition
open Rhone.MarkovChain.CanningsModel TwoTypeAugmented
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "c" => fun N : ℕ => (N : ℝ) * ε N
local notation "P[" k "," N "]" =>
  twoTypeStationaryCollapsedPartitionProbability (α := Fin k) w ρ ε hw hρ hε u hu₀ husum hu N

theorem tendstoInDistribution_twoTypeCollapsedPopulationInfiniteGridPath_of_rate
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ)))
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hR : ∀ k, xiPartitionChain (α := Fin k) Ξ =
      lambdaPartitionChain (Fin k) (excursionLambda η (founderCaptureLaw φ r hφ hr))) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
    TendstoInDistribution (fun N => populationInfiniteGridPath (c N)) atTop
      (xiInfinitePartitionPathFamily Ξ) (fun N => P[N,N].toMeasure) (xiProcessLaw Ξ) := by
  classical
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  have hpop (N : ℕ) : Measurable (populationInfiniteGridPath (N := N) (c N)) :=
    measurable_populationInfiniteGridPath (c N)
  have hXi : Measurable (xiInfinitePartitionPathFamily Ξ) :=
    measurable_xiInfinitePartitionPathFamily Ξ
  refine ⟨fun N => (hpop N).aemeasurable, hXi.aemeasurable, ?_⟩
  let μ (N : ℕ) := P[N,N].map (populationInfiniteGridPath (c N))
  change Tendsto μ atTop (𝓝 (⟨xiInfinitePartitionPathLaw Ξ,
    isProbabilityMeasure_xiInfinitePartitionPathLaw Ξ⟩ : ProbabilityMeasure XiInfinitePathSpace))
  apply tendsto_infinitePartitionPathLaw_of_finite_projections Ξ μ
  intro I
  let K := I.sup Prod.fst
  let J := I.sup Prod.snd + 1
  have hK (i : I) : i.1.1 ≤ K := Finset.le_sup i.2
  have hJ (i : I) : xiIntegerHorizon i.1.2 < xiIntegerHorizon J := by
    have h : i.1.2 ≤ I.sup Prod.snd := Finset.le_sup i.2
    unfold xiIntegerHorizon J
    exact_mod_cast (by omega : i.1.2 + 1 < I.sup Prod.snd + 1 + 1)
  let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
  let W := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState K)
  let W' := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState K)
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let : MeasurableSpace W' := borel _
  let : BorelSpace W' := ⟨rfl⟩
  let G (v : W) : Y := fun i => skorokhodStateMap
    (continuous_of_discreteTopology : Continuous (restrictAlong (Fin.castLE (hK i)))) (v i)
  have hG : Continuous G := continuous_pi fun i =>
    (continuous_skorokhodStateMap_finite (xiIntegerHorizon_pos i.1.2).le
      (restrictAlong (Fin.castLE (hK i)))).comp (continuous_apply i)
  let X (N : ℕ) (v : ℕ → XiPrefixState K) : W := fun i =>
    integerGridPath (c N) (xiIntegerHorizon_pos i.1.2) v
  let R := xiPartitionChain (α := Fin K) Ξ
  let Z (p : (ℕ → XiPrefixState K) × (ℕ → ℝ)) : W := fun i =>
    R.uncappedJumpHoldPath (xiIntegerHorizon_pos i.1.2) id p
  have hlim : TendstoInDistribution X atTop Z (fun N => P[K,N].toMeasure)
      (R.jumpHoldLaw ⊥) := by
    unfold Z R
    rw [hR K]
    exact tendstoInDistribution_twoTypeStationaryCollapsedHorizonFamily (α := Fin K) w ρ ε hw hρ hε
      u hu₀ husum hu (fun i : I => xiIntegerHorizon i.1.2) (fun i => xiIntegerHorizon_pos i.1.2)
      (xiIntegerHorizon_pos J) hJ hφ hr hwlim hρlim hc hεpos η hη
  have hmap := hlim.continuous_comp hG
  let ν : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
    isProbabilityMeasure_xiJointPathLaw Ξ⟩
  let row (p : XiPathSpace) : W' := fun h => p (K, h)
  let obs (v : W') : W := fun i => v i.1.2
  have hrow : Measurable row := (continuous_pi fun h => continuous_apply (K, h)).measurable
  have hobs : Measurable obs := (continuous_pi fun i => continuous_apply i.1.2).measurable
  let Z' (p : (ℕ → XiPrefixState K) × (ℕ → ℝ)) : W' := fun h =>
    R.finiteJumpHoldPath (k := Fintype.card (XiPrefixState K) - 1)
      (xiIntegerHorizon_pos h) id p
  have hZ' : Measurable Z' := by
    apply measurable_pi_of_mem_dependent_finiteMeshPaths (fun _ => XiPrefixState K)
      xiIntegerHorizon
    · intro h
      let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState K)) := borel _
      let : BorelSpace (D (xiIntegerHorizon h) (XiPrefixState K)) := ⟨rfl⟩
      exact R.measurable_finiteJumpHoldPath (xiIntegerHorizon_pos h) id
    · intro p h
      exact finiteArrivalPath_mem_finiteMeshPaths (xiIntegerHorizon_pos h) _ _
  let pI : XiPathSpace → Y := I.restrict
  have hpI : Measurable pI := I.continuous_restrict.measurable
  have hEnd : (R.jumpHoldLaw ⊥).map (G ∘ Z) = ν.toMeasure.map pI := by
    have hp : pI =ᵐ[ν.toMeasure] G ∘ obs ∘ row := by
      filter_upwards [ae_xiJointPathLaw_restrict_overlap Ξ] with p hp
      funext i
      apply External.RandomTrees.Skorokhod.ext
      intro t
      change p i.1 t = restrictAlong (Fin.castLE (hK i)) (p (K, i.1.2) t)
      exact (hp i.1.1 K (hK i) i.1.2 i.1.2 le_rfl t).symm
    have hae : Z =ᵐ[R.jumpHoldLaw ⊥] obs ∘ Z' := by
      have hCard : 0 < Fintype.card (XiPrefixState K) := Fintype.card_pos_iff.mpr ⟨⊥⟩
      have hRank (a b : XiPrefixState K) (hne : a ≠ b) (hnz : R.Q a b ≠ 0) : a < b := by
        apply lt_of_le_of_ne _ hne
        by_contra h
        exact hnz (xiPartitionChain_Q_zero_of_not_le Ξ a b h)
      have h (i : I) := R.ae_uncappedJumpHoldPath_eq_finite_of_rank
        id hRank ⊥ (xiIntegerHorizon_pos i.1.2)
        (k := Fintype.card (XiPrefixState K) - 1) (Nat.sub_add_cancel hCard).symm.le id
      exact (ae_all_iff.mpr h).mono fun _ hp => funext hp
    rw [Measure.map_congr hp, ← Function.comp_assoc,
      ← Measure.map_map (hG.measurable.comp hobs) hrow,
      show ν.toMeasure.map row = (R.jumpHoldLaw ⊥).map Z' from
        map_xiJointPathLaw_sample Ξ K,
      Measure.map_map (hG.measurable.comp hobs) hZ']
    exact Measure.map_congr (hae.mono fun _ he => congrArg G he)
  change Tendsto (fun N => (μ N).map (pI ∘ observeInfinitePartitionPathFamily))
    atTop (𝓝 (ν.map pI))
  have hEnd' :
      (⟨(R.jumpHoldLaw ⊥).map (G ∘ Z), inferInstance⟩ : ProbabilityMeasure Y) = ν.map pI :=
    Subtype.ext hEnd
  rw [← hEnd']
  refine hmap.tendsto.congr' ?_
  filter_upwards [eventually_physicalParameters_admissible w ρ ε (Fintype.card (Fin K))
    hφ hwlim hρlim hc hεpos, eventually_ge_atTop K] with N hAd hKN
  have hFull : 0 < N ∧ Fintype.card (Fin N) ≤ N ∧ 0 < w N ∧
      0 < ε N ∧ ε N < 1 ∧ ρ N < 1 := ⟨hAd.1, by simp, hAd.2.2⟩
  have hcN : 0 < c N := mul_pos (by exact_mod_cast hAd.1) hAd.2.2.2.1
  let f (p : ℕ → XiPrefixState N) j := restrictAlong (Fin.castLEEmb hKN) (p j)
  have hf : Measurable f := Measurable.of_eval fun j =>
    (Measurable.of_discrete (f := restrictAlong (Fin.castLEEmb hKN))).comp (measurable_pi_apply j)
  have hrestrict : (P[N,N].toMeasure.map f) = P[K,N].toMeasure :=
    congrArg ProbabilityMeasure.toMeasure
      (twoTypeStationaryCollapsedPartitionProbability_map_restrict w ρ ε hw hρ hε
        u hu₀ husum hu (Fin.castLEEmb hKN) N hFull)
  have hMeas := hpI.comp continuous_observeInfinitePartitionPathFamily.measurable
  have hA : AEMeasurable (G ∘ X N) (P[N,N].toMeasure.map f) := by
    rw [hrestrict]
    exact hmap.forall_aemeasurable N
  apply Subtype.ext
  change P[K,N].toMeasure.map (G ∘ X N) =
    (P[N,N].toMeasure.map (populationInfiniteGridPath (c N))).map
      (pI ∘ observeInfinitePartitionPathFamily)
  rw [← hrestrict, Measure.map_map hMeas (hpop N),
    AEMeasurable.map_map_of_aemeasurable hA hf.aemeasurable]
  congr 1
  funext p i
  change G (X N (f p)) i =
    observeInfinitePartitionPathFamily (populationInfiniteGridPath (c N) p) i.1
  rw [observe_populationInfiniteGridPath hcN p i.1 ((hK i).trans hKN)]
  apply External.RandomTrees.Skorokhod.ext
  intro t
  simp only [G, X, f, populationGridPath, dite_eq_left ((hK i).trans hKN),
    skorokhodStateMap_apply, integerGridPath_apply hcN]
  rw [← restrictAlong_comp]
  rfl

theorem tendstoInDistribution_twoTypeCollapsedPopulationGlobalGridPath
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    let Λ := excursionLambda η (founderCaptureLaw φ r hφ hr)
    let Ξ := lambdaRankedMeasure Λ
    let : IsFiniteMeasure Ξ :=
      isFiniteMeasure_lambdaRankedMeasure Λ (excursionLambda_Icc_ne_top η _)
    TendstoInDistribution (fun N => populationGlobalGridPath (c N)) atTop
      (xiGlobalPartitionPath Ξ) (fun N => P[N,N].toMeasure) (xiProcessLaw Ξ) := by
  dsimp only
  let Λ := excursionLambda η (founderCaptureLaw φ r hφ hr)
  let Ξ := lambdaRankedMeasure Λ
  let : IsFiniteMeasure Ξ :=
    isFiniteMeasure_lambdaRankedMeasure Λ (excursionLambda_Icc_ne_top η _)
  apply tendstoInDistribution_globalPartitionPath_of_restrictions
    (fun N => (measurable_populationGlobalGridPath (c N)).aemeasurable)
    (measurable_xiGlobalPartitionPath Ξ).aemeasurable
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  have hR (k : ℕ) : xiPartitionChain (α := Fin k) Ξ = lambdaPartitionChain (Fin k) Λ :=
    xiPartitionChain_lambdaRankedMeasure_eq_of_finite_on_interval Λ
      (excursionLambda_Icc_ne_top η _)
  exact (tendstoInDistribution_twoTypeCollapsedPopulationInfiniteGridPath_of_rate
    w ρ ε hw hρ hε u hu₀ husum hu hφ hr hwlim hρlim hc hεpos η hη Ξ hR).congr
      (fun N => Eventually.of_forall fun p =>
        (globalPartitionRestrictions_populationGlobalGridPath (c N) p).symm)
      (Eventually.of_forall fun p =>
        (globalPartitionRestrictions_xiGlobalPartitionPath Ξ p).symm)


theorem tendstoInDistribution_twoTypeCollapsedPopulationFiniteHorizon
    {φ r T : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r) (hT : 0 < T)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    let Λ := excursionLambda η (founderCaptureLaw φ r hφ hr)
    let Ξ := lambdaRankedMeasure Λ
    let : IsFiniteMeasure Ξ :=
      isFiniteMeasure_lambdaRankedMeasure Λ (excursionLambda_Icc_ne_top η _)
    let : MeasurableSpace (D T EInf) := borel _
    let : BorelSpace (D T EInf) := ⟨rfl⟩
    TendstoInDistribution (fun N p => integerGridPath (c N) hT (populationInfiniteDiscretePath p))
      atTop (xiInfinitePartitionPath Ξ hT) (fun N => P[N,N].toMeasure) (xiProcessLaw Ξ) := by
  let Λ := excursionLambda η (founderCaptureLaw φ r hφ hr)
  let Ξ := lambdaRankedMeasure Λ
  let : IsFiniteMeasure Ξ :=
    isFiniteMeasure_lambdaRankedMeasure Λ (excursionLambda_Icc_ne_top η _)
  let : MeasurableSpace (D T EInf) := borel _
  let : BorelSpace (D T EInf) := ⟨rfl⟩
  apply tendstoInDistribution_xiFiniteHorizon_of_global Ξ hT
    (tendstoInDistribution_twoTypeCollapsedPopulationGlobalGridPath w ρ ε hw hρ hε
      u hu₀ husum hu hφ hr hwlim hρlim hc hεpos η hη)
    (fun N => ((measurable_integerGridPath (c N) hT).comp
      (measurable_populationInfiniteDiscretePath N)).aemeasurable)
  filter_upwards [hεpos, eventually_ge_atTop 1] with N he hn p t
  have hcN : 0 < c N := mul_pos (by exact_mod_cast hn) he
  exact (integerGridPath_apply hcN hT _ t).trans
    (globalInfiniteDiscreteGridPath_apply hcN (populationInfiniteDiscretePath p)
      ⟨t, t.property.1⟩).symm


end Rhone.Coalescent
