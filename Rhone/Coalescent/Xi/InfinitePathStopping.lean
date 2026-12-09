/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteStoppedKernel
public import Mathlib.MeasureTheory.Function.Floor

/-! # Strong Markov conditioning with the literal global path law -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_infinitePartitionPath_eval {T : ℝ} (hT : 0 ≤ T)
    (t : Set.Icc (0 : ℝ) T) [MeasurableSpace (D T EInf)] [BorelSpace (D T EInf)] :
    Measurable (fun p : D T EInf => p t) := by
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro i
  let n := max i.1 i.2 + 1
  let a : Fin n := ⟨i.1, Nat.lt_succ_of_le (le_max_left _ _)⟩
  let b : Fin n := ⟨i.2, Nat.lt_succ_of_le (le_max_right _ _)⟩
  let : MeasurableSpace (D T (XiPrefixState n)) := borel _
  let : BorelSpace (D T (XiPrefixState n)) := ⟨rfl⟩
  have hm : Measurable (fun p : D T EInf => partitionPrefixPath n p t) :=
    (measurable_skorokhod_eval_finite t).comp (continuous_partitionPrefixPath hT n).measurable
  classical
  let g (π : XiPrefixState n) := decide ((finpartitionSetoid π).r a b)
  have hg : Measurable g := Measurable.of_discrete
  have he : (fun p : D T EInf => encode (p t) i) =
      g ∘ (fun p : D T EInf => partitionPrefixPath n p t) := by
    funext p
    change _ = decide
      ((finpartitionSetoid (finitePartitionOfSetoid (restrictInf n (p t)))).r a b)
    rw [finpartitionSetoid_finitePartitionOfSetoid]
    rfl
  change Measurable (fun p : D T EInf => encode (p t) i)
  rw [he]
  exact hg.comp hm

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_globalPartitionPath_eval (t : ℝ≥0) :
    Measurable (fun p : GlobalPartitionPath => p.val t) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have ht : (t : ℝ) ≤ xiIntegerHorizon n := hn.le.trans (by
    unfold xiIntegerHorizon
    push_cast
    linarith)
  let T := xiIntegerHorizon n
  let : MeasurableSpace (D T EInf) := borel _
  let : BorelSpace (D T EInf) := ⟨rfl⟩
  let R (p : GlobalPartitionPath) : D T EInf := globalPartitionRestrictions p n
  have hR : Measurable R :=
    ((continuous_apply n).comp isEmbedding_globalPartitionRestrictions.continuous).measurable
  have hf := (measurable_infinitePartitionPath_eval (xiIntegerHorizon_pos n).le
    ⟨t, t.property, ht⟩).comp hR
  have he : (fun p : GlobalPartitionPath => R p ⟨t, t.property, ht⟩) =
      fun p => p.val t := by
    funext p
    exact globalPartitionRestrictions_apply p n _
  exact he ▸ hf

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_globalPartitionPath_jointEval :
    Measurable (fun z : GlobalPartitionPath × ℝ≥0 => z.1.val z.2) := by
  let G (n : ℕ) (z : GlobalPartitionPath × ℝ≥0) := z.1.val (dyadicCeilTime n z.2)
  have hG (n : ℕ) : Measurable (G n) := by
    let e (z : GlobalPartitionPath × ℕ) : EInf :=
      z.1.val ((z.2 : ℝ≥0) / (2 : ℝ≥0) ^ n)
    have he : Measurable e := by
      apply measurable_from_prod_countable_left
      intro k
      change Measurable (fun p : GlobalPartitionPath => p.val ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))
      exact measurable_globalPartitionPath_eval _
    have hc : Measurable (fun z : GlobalPartitionPath × ℝ≥0 =>
        ⌈(z.2 : ℝ) * (2 : ℝ) ^ n⌉₊) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp measurable_snd).mul_const _)
    exact he.comp (measurable_fst.prodMk hc)
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr fun z => ?_)
  exact tendsto_comp_of_rightContinuous_of_eventually_ge z.1.property.isRightContinuous
    (tendsto_dyadicCeilTime z.2) (Eventually.of_forall fun n => le_dyadicCeilTime n z.2)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
noncomputable def globalPartitionFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace GlobalPartitionPath) where
  seq s := MeasurableSpace.comap (fun p (t : Set.Iic s) => p.val t.val) inferInstance
  le' s := (Measurable.of_eval fun t : Set.Iic s =>
    measurable_globalPartitionPath_eval t.val).comap_le
  mono' s u h := by
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (q : Set.Iic u → EInf) (t : Set.Iic s) => q ⟨t.val, t.property.trans h⟩)
    · exact Measurable.of_eval fun t =>
        measurable_pi_apply (⟨t.val, t.property.trans h⟩ : Set.Iic u)
    · rfl

private theorem measurable_globalEval_adapted (s : ℝ≥0) :
    Measurable[globalPartitionFiltration s] (fun p => p.val s) := by
  have hm : Measurable (fun p : Set.Iic s → EInf => p (⟨s, le_rfl⟩ : Set.Iic s)) :=
    measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s)
  exact hm.comp (comap_measurable _)

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem comap_globalPartitionFiltration_xiGlobalPartitionPath (s : ℝ≥0) :
    (globalPartitionFiltration s).comap (xiGlobalPartitionPath Ξ) = xiPast Ξ s := by
  change (MeasurableSpace.comap (fun p : GlobalPartitionPath => fun t : Set.Iic s =>
    p.val t.val) inferInstance).comap (xiGlobalPartitionPath Ξ) = _
  rw [MeasurableSpace.comap_comp]
  unfold xiPast
  congr 1
  funext p t
  exact xiGlobalPartitionPath_apply Ξ p t.val

private theorem isStoppingTime_xiGlobalPartitionPath_pullback {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0))) :
    IsStoppingTime (xiFiltration Ξ) (fun p => (τ (xiGlobalPartitionPath Ξ p) : WithTop ℝ≥0)) := by
  intro t
  change MeasurableSet[xiPast Ξ t] (xiGlobalPartitionPath Ξ ⁻¹' {p | (τ p : WithTop ℝ≥0) ≤ t})
  rw [← comap_globalPartitionFiltration_xiGlobalPartitionPath]
  exact comap_measurable _ (hτ t)

private theorem measurableSet_xiGlobalPartitionPath_pullback_stopped
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b)
    {A : Set GlobalPartitionPath} (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_xiGlobalPartitionPath_pullback Ξ hτ).measurableSpace]
      (xiGlobalPartitionPath Ξ ⁻¹' A) := by
  let hStop := isStoppingTime_xiGlobalPartitionPath_pullback Ξ hτ
  apply (hStop.measurableSet _).mpr
  constructor
  · apply le_iSup (xiFiltration Ξ) b
    change MeasurableSet[xiPast Ξ b] (xiGlobalPartitionPath Ξ ⁻¹' A)
    rw [← comap_globalPartitionFiltration_xiGlobalPartitionPath]
    exact comap_measurable _
      (hτ.measurableSpace_le_of_le_const (fun p => WithTop.coe_le_coe.mpr (hb p)) _ hA)
  · intro t
    change MeasurableSet[xiPast Ξ t] (xiGlobalPartitionPath Ξ ⁻¹'
      (A ∩ {p | (τ p : WithTop ℝ≥0) ≤ t}))
    rw [← comap_globalPartitionFiltration_xiGlobalPartitionPath]
    exact comap_measurable _ ((hτ.measurableSet A).mp hA |>.2 t)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_globalPartitionPath_boundedStopped
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) :
    Measurable[hτ.measurableSpace] (fun p => p.val (τ p)) :=
  measurable_boundedStopped_of_rightContinuous measurable_globalEval_adapted
    (fun p => p.property.isRightContinuous) hτ hb

private theorem measurable_globalPartitionPath_boundedStopped_future
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (d : ℝ≥0) :
    Measurable (fun p : GlobalPartitionPath => p.val (τ p + d)) := by
  have ht : Measurable τ :=
    (hτ.measurable_of_le (i := b) (fun p => WithTop.coe_le_coe.mpr (hb p))).untopA.mono
      (globalPartitionFiltration.le b) le_rfl
  exact measurable_globalPartitionPath_jointEval.comp (measurable_id.prodMk (ht.add_const d))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiGlobalPartitionPathLaw_boundedStopped_future
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (d : ℝ≥0)
    (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (xiGlobalPartitionPathLaw Ξ)[(fun p => g (p.val (τ p + d))) | hτ.measurableSpace]
      =ᵐ[xiGlobalPartitionPathLaw Ξ] fun p => xiTransitionExpectation Ξ d g (p.val (τ p)) := by
  let F (p : GlobalPartitionPath) := xiTransitionExpectation Ξ d g (p.val (τ p))
  let G (p : GlobalPartitionPath) := g (p.val (τ p + d))
  have hF : Measurable[hτ.measurableSpace] F :=
    (measurable_xiTransitionExpectation Ξ d hg).comp
      (measurable_globalPartitionPath_boundedStopped hτ hb)
  have hG : Measurable G :=
    hg.comp (measurable_globalPartitionPath_boundedStopped_future hτ hb d)
  have hFm : Measurable F := hF.mono hτ.measurableSpace_le le_rfl
  have hi : Integrable F (xiGlobalPartitionPathLaw Ξ) :=
    Integrable.of_bound hFm.aestronglyMeasurable
      C (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hj : Integrable G (xiGlobalPartitionPathLaw Ξ) := Integrable.of_bound hG.aestronglyMeasurable
    C (Eventually.of_forall fun _ => hC _)
  change (xiGlobalPartitionPathLaw Ξ)[G | hτ.measurableSpace] =ᵐ[xiGlobalPartitionPathLaw Ξ] F
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hj
    (fun _ _ _ => hi.integrableOn) _ hF.aestronglyMeasurable
  intro A hA _
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hP : AEMeasurable (xiGlobalPartitionPath Ξ) (xiProcessLaw Ξ) :=
    (measurable_xiGlobalPartitionPath Ξ).aemeasurable
  have hAp := measurableSet_xiGlobalPartitionPath_pullback_stopped Ξ hτ hb hA
  have hRaw := setIntegral_xiProcess_boundedStopped_future Ξ
    (isStoppingTime_xiGlobalPartitionPath_pullback Ξ hτ) (fun p => hb (xiGlobalPartitionPath Ξ p))
    d g hg C hC hAp
  change (∫ p in A, F p ∂(xiProcessLaw Ξ).map (xiGlobalPartitionPath Ξ)) =
    ∫ p in A, G p ∂(xiProcessLaw Ξ).map (xiGlobalPartitionPath Ξ)
  rw [setIntegral_map hAm hFm.aestronglyMeasurable hP,
    setIntegral_map hAm hG.aestronglyMeasurable hP]
  simpa only [F, G, xiGlobalPartitionPath_apply] using hRaw

end Rhone.Coalescent.ExchangeablePartition
