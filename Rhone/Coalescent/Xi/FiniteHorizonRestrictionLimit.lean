/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.GlobalPartitionPathLimit
public import Rhone.Probability.Skorokhod.HorizonRestriction
public import Rhone.MarkovChain.JumpProcesses.JumpHoldFixedTime

/-! # Global Xi convergence at arbitrary positive finite horizons -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Topology

/-- Source: ethier_kurtz1986, ch. 3, sec. 3. -/
theorem tendstoInDistribution_of_aeContinuousAt
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {Ω' : Type*} [MeasurableSpace Ω']
    {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [HasOuterApproxClosed A] [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    {μ : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (μ N)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ N, Ω N → A} {Z : Ω' → A} {Y : ∀ N, Ω N → B} {W : Ω' → B} (F : A → B)
    (h : TendstoInDistribution X atTop Z μ ν)
    (hY : ∀ N, AEMeasurable (Y N) (μ N)) (hW : AEMeasurable W ν)
    (he : ∀ᶠ N in atTop, ∀ w, Y N w = F (X N w))
    (he' : ∀ w, W w = F (Z w))
    (hc : ∀ᵐ w ∂ν, ContinuousAt F (Z w)) :
    TendstoInDistribution Y atTop W μ ν := by
  refine ⟨hY, hW, ?_⟩
  apply tendsto_of_forall_isOpen_le_liminf'
  intro V hV
  let U := interior (F ⁻¹' V)
  have hU : IsOpen U := isOpen_interior
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hU
  have hE : (ν.map W) V = (ν.map Z) U := by
    rw [Measure.map_apply_of_aemeasurable hW hV.measurableSet,
      Measure.map_apply_of_aemeasurable h.aemeasurable_limit hU.measurableSet]
    apply measure_congr
    filter_upwards [hc] with w hw
    apply propext
    change W w ∈ V ↔ Z w ∈ U
    rw [he']
    exact ⟨fun hv => mem_interior_iff_mem_nhds.mpr (hw (hV.mem_nhds hv)),
      fun hv => interior_subset (s := F ⁻¹' V) hv⟩
  have hLE : ∀ᶠ N in atTop, ((μ N).map (X N)) U ≤ ((μ N).map (Y N)) V := by
    filter_upwards [he] with N hN
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable N) hU.measurableSet,
      Measure.map_apply_of_aemeasurable (hY N) hV.measurableSet]
    exact measure_mono fun w hX => by
      change Y N w ∈ V
      rw [hN]
      exact interior_subset (s := F ⁻¹' V) hX
  exact hE.trans_le (hlim.trans (liminf_le_liminf hLE))

end Rhone.MarkovChain

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

local instance xiCutSetoidTopology (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance xiCutSetoidDiscrete (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem ae_continuousAt_xiInfinitePartitionPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {U : ℝ} (hU : 0 < U) (t : Set.Icc (0 : ℝ) U) (ht : 0 < (t : ℝ)) :
    ∀ᵐ p ∂xiProcessLaw Ξ,
      ContinuousAt (fun s : Set.Icc (0 : ℝ) U => xiInfinitePartitionPath Ξ hU p s) t := by
  have hfin (n : ℕ) : ∀ᵐ p ∂xiProcessLaw Ξ, SkorokhodPastMatch t (xiCompactPath Ξ n hU p) := by
    let R := xiPartitionChain (α := Fin n) Ξ
    let : MeasurableSpace (D U (XiPrefixState n)) := borel _
    let : BorelSpace (D U (XiPrefixState n)) := ⟨rfl⟩
    have hmeas := measurableSet_skorokhodPastMatch (S := XiPrefixState n) t
    apply (ae_map_iff (measurable_xiCompactPath Ξ n hU).aemeasurable hmeas).mp
    rw [map_xiProcessLaw_compactPath Ξ n hU]
    apply (ae_map_iff (R.measurable_finiteJumpHoldPath hU id).aemeasurable hmeas).mpr
    have hCard : 0 < Fintype.card (XiPrefixState n) := Fintype.card_pos_iff.mpr ⟨⊥⟩
    have hRank (x y : XiPrefixState n) (hxy : x ≠ y) (hQ : R.Q x y ≠ 0) : x < y := by
      apply lt_of_le_of_ne _ hxy
      by_contra hm
      exact hQ (xiPartitionChain_Q_zero_of_not_le Ξ x y hm)
    have hAE := R.ae_uncappedJumpHoldPath_eq_finite_of_rank id hRank ⊥ hU
      (k := Fintype.card (XiPrefixState n) - 1) (Nat.sub_add_cancel hCard).symm.le id
    filter_upwards [R.ae_uncappedJumpHoldPath_pastMatch ⊥ id hU t ht, hAE] with p hp he
    exact he ▸ hp
  filter_upwards [ae_all_iff.mpr hfin] with p hp
  apply tendsto_partitionPrefix_iff.mpr
  intro n
  let v := xiCompactPath Ξ n hU p
  have hmono : Monotone v := by
    intro s u hsu
    simp only [v, xiCompactPath_apply]
    exact xiPrefixState_mono Ξ n p hsu
  have hv := continuousAt_of_monotone_skorokhodPastMatch v hmono (hp n)
  have hc : ContinuousAt (fun u : Set.Icc (0 : ℝ) U => finpartitionSetoid (v u)) t :=
    (continuous_of_discreteTopology : Continuous (finpartitionSetoid (n := n))).continuousAt.comp hv
  have he : (fun u : Set.Icc (0 : ℝ) U => finpartitionSetoid (v u)) =
      (fun u => restrictInf n (xiInfinitePartitionPath Ξ hU p u)) := by
    funext u
    simp only [v, xiCompactPath_apply, xiPrefixState, xiInfinitePartitionPath_apply,
      finpartitionSetoid_finitePartitionOfSetoid]
  rw [he] at hc
  exact hc

omit [∀ n, MetricSpace (XiPrefixState n)] in
/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem skorokhodHorizonRestrict_xiInfinitePartitionPath
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hTU : T ≤ U) (p : ℝ≥0 → EInf) :
    skorokhodHorizonRestrict hTU (xiInfinitePartitionPath Ξ hU p) =
      xiInfinitePartitionPath Ξ hT p := by
  apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
  intro t
  rw [skorokhodHorizonRestrict_apply, xiInfinitePartitionPath_apply, xiInfinitePartitionPath_apply]
  rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_xiFiniteHorizon_of_global
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {T : ℝ} (hT : 0 < T)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (μ N)]
    {X : ∀ N, Ω N → GlobalPartitionPath} {Y : ∀ N, Ω N → D T EInf}
    (h : TendstoInDistribution X atTop (xiGlobalPartitionPath Ξ) μ (xiProcessLaw Ξ))
    [MeasurableSpace (D T EInf)] [BorelSpace (D T EInf)]
    (hY : ∀ N, AEMeasurable (Y N) (μ N))
    (he : ∀ᶠ N in atTop, ∀ w (t : Set.Icc (0 : ℝ) T), Y N w t = (X N w).val ⟨t, t.property.1⟩) :
    TendstoInDistribution Y atTop (xiInfinitePartitionPath Ξ hT) μ (xiProcessLaw Ξ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt T
  have hTU : T < xiIntegerHorizon n := hn.trans_le (by
    unfold xiIntegerHorizon
    push_cast
    linarith)
  let U := xiIntegerHorizon n
  let : MeasurableSpace (D U EInf) := borel _
  let : BorelSpace (D U EInf) := ⟨rfl⟩
  let G (p : GlobalPartitionPath) : D U EInf := globalPartitionRestrictions p n
  have hG : Continuous G := (continuous_apply n).comp
    isEmbedding_globalPartitionRestrictions.continuous
  have hLim := h.continuous_comp hG
  let F : D U EInf → D T EInf := skorokhodHorizonRestrict hTU.le
  have hW : Measurable (xiInfinitePartitionPath Ξ hT) := by
    rw [BorelSpace.measurable_eq (α := D T EInf)]
    exact measurable_xiInfinitePartitionPath Ξ hT
  apply tendstoInDistribution_of_aeContinuousAt F hLim hY hW.aemeasurable
  · filter_upwards [he] with N hN w
    apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
    intro t
    change Y N w t = skorokhodHorizonRestrict hTU.le (globalPartitionRestrictions (X N w) n) t
    rw [skorokhodHorizonRestrict_apply, globalPartitionRestrictions_apply]
    exact hN w t
  · intro p
    change xiInfinitePartitionPath Ξ hT p = skorokhodHorizonRestrict hTU.le
      (globalPartitionRestrictions (xiGlobalPartitionPath Ξ p) n)
    rw [globalPartitionRestrictions_xiGlobalPartitionPath]
    exact (skorokhodHorizonRestrict_xiInfinitePartitionPath Ξ hT
      (xiIntegerHorizon_pos n) hTU.le p).symm
  · filter_upwards [ae_continuousAt_xiInfinitePartitionPath Ξ (xiIntegerHorizon_pos n)
      ⟨T, hT.le, hTU.le⟩ hT] with p hp
    change ContinuousAt F (globalPartitionRestrictions (xiGlobalPartitionPath Ξ p) n)
    rw [globalPartitionRestrictions_xiGlobalPartitionPath]
    exact continuousAt_skorokhodHorizonRestrict hT hTU hp

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_xiAffineInfiniteDiscretePathLaw_finiteHorizon
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {T : ℝ} (hT : 0 < T)
    {a : ℕ → ℝ} (C : ℕ → ∀ n, FinChain (XiPrefixState n))
    (hC : ∀ N n, (C N n).P = 1 + a N • (xiPartitionChain (α := Fin n) Ξ).Q)
    (hc : ∀ᶠ N in atTop, 0 < a N) (hc0 : Tendsto a atTop (𝓝 0)) :
    let : MeasurableSpace (D T EInf) := borel _
    let : BorelSpace (D T EInf) := ⟨rfl⟩
    TendstoInDistribution (fun N => integerGridPath (a N) hT) atTop
      (xiInfinitePartitionPath Ξ hT)
      (fun N => xiAffineInfiniteDiscretePathLaw Ξ (a N) (C N) (hC N)) (xiProcessLaw Ξ) := by
  let : MeasurableSpace (D T EInf) := borel _
  let : BorelSpace (D T EInf) := ⟨rfl⟩
  apply tendstoInDistribution_xiFiniteHorizon_of_global Ξ hT
    (tendstoInDistribution_xiAffineGlobalDiscretePathLaw_grid Ξ C hC hc hc0)
    (fun N => (measurable_integerGridPath (a N) hT).aemeasurable)
  filter_upwards [hc] with N hN w t
  exact (integerGridPath_apply hN hT w t).trans
    (globalInfiniteDiscreteGridPath_apply hN w ⟨t, t.property.1⟩).symm

end Rhone.Coalescent.ExchangeablePartition

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov
open External.RandomTrees.Skorokhod
open scoped NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_populationInfiniteGridPath_finiteHorizon_of_generator
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : ∀ n : ℕ, Tendsto (fun N => fun π σ : XiPrefixState n =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (xiPartitionChain (α := Fin n) Ξ).Q)) {T : ℝ} (hT : 0 < T) :
    let : MeasurableSpace (D T EInf) := borel _
    let : BorelSpace (D T EInf) := ⟨rfl⟩
    TendstoInDistribution (fun N w => integerGridPath (c N) hT (populationInfiniteDiscretePath w))
      atTop (xiInfinitePartitionPath Ξ hT) (fun N => (M N).populationAncestralLaw)
      (xiProcessLaw Ξ) := by
  let : MeasurableSpace (D T EInf) := borel _
  let : BorelSpace (D T EInf) := ⟨rfl⟩
  apply tendstoInDistribution_xiFiniteHorizon_of_global Ξ hT
    (tendstoInDistribution_populationGlobalGridPath_of_generator M c Ξ hc hc0 hG)
  · intro N
    exact ((measurable_integerGridPath (c N) hT).comp
      (measurable_populationInfiniteDiscretePath N)).aemeasurable
  · filter_upwards [hc] with N hN w t
    unfold populationGlobalGridPath
    exact (integerGridPath_apply hN hT (populationInfiniteDiscretePath w) t).trans
      (globalInfiniteDiscreteGridPath_apply hN _ ⟨t, t.property.1⟩).symm

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_xi_tendstoInDistribution_populationInfiniteGridPath_allFiniteHorizons
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ), ∀ (T : ℝ) (hT : 0 < T),
      let : MeasurableSpace (D T EInf) := borel _
      let : BorelSpace (D T EInf) := ⟨rfl⟩
      TendstoInDistribution (fun N w => integerGridPath (c N) hT (populationInfiniteDiscretePath w))
        atTop (xiInfinitePartitionPath Ξ hT) (fun N => (M N).populationAncestralLaw)
        (xiProcessLaw Ξ) := by
  obtain ⟨Ξ, ⟨hfin, hG, _⟩, _⟩ :=
    existsUnique_xi_generator_limit_with_coordinate_measures M c hc hordered
  let : IsFiniteMeasure Ξ := hfin
  refine ⟨Ξ, hfin, fun _ hT => ?_⟩
  exact tendstoInDistribution_populationInfiniteGridPath_finiteHorizon_of_generator
    M c Ξ hc hc0 (fun n => hG (Fin n)) hT

end Rhone.MarkovChain.CanningsModel
