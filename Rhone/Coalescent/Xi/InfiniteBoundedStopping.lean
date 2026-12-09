/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteFiniteStopping
public import Rhone.Coalescent.ExchangeablePartition.GlobalPartitionPathLimit
public import Rhone.Probability.Skorokhod.DyadicStoppingTime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong Markov conditioning at bounded stopping times -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

private theorem rightContinuous_xiProcess (p : ℝ≥0 → EInf) :
    IsRightContinuous (fun t => xiProcess Ξ t p) := by
  have he : (xiGlobalPartitionPath Ξ p).val = (fun t => xiProcess Ξ t p) :=
    funext (xiGlobalPartitionPath_apply Ξ p)
  rw [← he]
  exact (xiGlobalPartitionPath Ξ p).property.isRightContinuous

private theorem measurable_min_boundedStopping {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable[F t] (X t))
    (hRight : ∀ p, IsRightContinuous (fun t => X t p))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (t : ℝ≥0) :
    Measurable[F t] (fun p => X (min (τ p) t) p) := by
  refine @measurable_of_tendsto_metrizable Ω S (F t) _ _ _ _
    (fun m p => X (min (dyadicCeilTime m (τ p)) t) p) _ ?_ ?_
  · intro m
    classical
    obtain ⟨V, hV⟩ := exists_finset_dyadicCeilTime_of_le hb m
    have hStop : IsStoppingTime F
        (fun p => ((min (dyadicCeilTime m (τ p)) t : ℝ≥0) : WithTop ℝ≥0)) := by
      simpa only [WithTop.coe_min] using (isStoppingTime_dyadicCeilTime hτ m).min_const t
    have hV' (p : Ω) : min (dyadicCeilTime m (τ p)) t ∈ V.image (fun s => min s t) :=
      Finset.mem_image.mpr ⟨_, hV p, rfl⟩
    have h := finite_stopped_measurable hStop _ hV' hX
    exact h.mono (hStop.measurableSpace_le_of_le_const
      (fun p => WithTop.coe_le_coe.mpr (min_le_right _ _))) le_rfl
  · apply tendsto_pi_nhds.mpr
    intro p
    apply tendsto_comp_of_rightContinuous_of_eventually_ge (hRight p)
    · exact (tendsto_dyadicCeilTime (τ p)).min tendsto_const_nhds
    · exact Eventually.of_forall fun m => min_le_min (le_dyadicCeilTime m (τ p)) le_rfl

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_boundedStopped_of_rightContinuous {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable[F t] (X t))
    (hRight : ∀ p, IsRightContinuous (fun t => X t p))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) :
    Measurable[hτ.measurableSpace] (fun p => X (τ p) p) := by
  intro A hA
  apply (hτ.measurableSet _).mpr
  constructor
  · apply le_iSup F b
    have he : (fun p => X (min (τ p) b) p) = fun p => X (τ p) p := by
      funext p
      rw [min_eq_left (hb p)]
    rw [← he]
    exact (measurable_min_boundedStopping hX hRight hτ hb b) hA
  · intro t
    have h := (measurable_min_boundedStopping hX hRight hτ hb t) hA
    have he : (fun p => X (τ p) p) ⁻¹' A ∩ {p | (τ p : WithTop ℝ≥0) ≤ t} =
        (fun p => X (min (τ p) t) p) ⁻¹' A ∩ {p | (τ p : WithTop ℝ≥0) ≤ t} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, WithTop.coe_le_coe]
      exact and_congr_left fun hp => by rw [min_eq_left hp]
    rw [he]
    exact h.inter (hτ.measurableSet_le t)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_xiProcess_boundedStopped
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) :
    Measurable[hτ.measurableSpace] (fun p => xiProcess Ξ (τ p) p) :=
  measurable_boundedStopped_of_rightContinuous (measurable_xiProcess_xiPast Ξ)
    (rightContinuous_xiProcess Ξ) hτ hb

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_xiProcess_boundedStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (d : ℝ≥0) :
    Measurable (fun p => xiProcess Ξ (τ p + d) p) := by
  have h := hτ.measurable_of_le (i := b) (fun p => WithTop.coe_le_coe.mpr (hb p))
  have ht : Measurable τ := h.untopA.mono (xiPast_le Ξ b) le_rfl
  exact (xiProcess_correct Ξ).2.1.comp ((ht.add_const d).prodMk measurable_id)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiTransitionExpectation_comp_transitionPrefix (d : ℝ≥0) (n : ℕ)
    (g : XiPrefixState n → ℝ) (R : EInf) :
    xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) R =
      ((xiPartitionChain (α := Fin n) Ξ).semigroupChain d d.property).expect
        g (transitionPrefix n R) := by
  let ν := transitionLaw (xiPartitionFamily Ξ) d R
  have hg : Measurable g := Measurable.of_discrete
  change (∫ y, g (transitionPrefix n y) ∂ν) = _
  rw [← integral_map (measurable_transitionPrefix n).aemeasurable hg.aestronglyMeasurable,
    show ν.map (transitionPrefix n) = _ from transitionLaw_prefix _ d R n, FinChain.integral_kernel]
  rfl

private theorem eventually_xiPrefixState_dyadicCeilTime (p : ℝ≥0 → EInf)
    (t d : ℝ≥0) (n : ℕ) :
    ∀ᶠ m in atTop, xiPrefixState Ξ n (dyadicCeilTime m t + d) p = xiPrefixState Ξ n (t + d) p := by
  obtain ⟨u, hu, h⟩ := xiPrefixState_right Ξ n p (t + d)
  filter_upwards [((tendsto_dyadicCeilTime t).add_const d).eventually_lt_const hu] with m hm
  exact h _ (add_le_add_left (le_dyadicCeilTime m t) d) hm

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem setIntegral_xiPrefix_boundedStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) {b : ℝ≥0} (hb : ∀ p, τ p ≤ b)
    (d : ℝ≥0) (n : ℕ) (g : XiPrefixState n → ℝ)
    {A : Set (ℝ≥0 → EInf)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (xiProcess Ξ (τ p) p)
        ∂xiProcessLaw Ξ) =
      ∫ p in A, g (xiPrefixState Ξ n (τ p + d) p) ∂xiProcessLaw Ξ := by
  classical
  let ψ := g ∘ transitionPrefix n
  have hψ : Measurable ψ := Measurable.of_discrete.comp (measurable_transitionPrefix n)
  let C := ∑ x, ‖g x‖
  have hC (x : EInf) : ‖ψ x‖ ≤ C :=
    Finset.single_le_sum (f := fun x => ‖g x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (transitionPrefix n x))
  let τm (m : ℕ) (p : ℝ≥0 → EInf) := dyadicCeilTime m (τ p)
  have hStop (m : ℕ) : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τm m p : WithTop ℝ≥0)) := isStoppingTime_dyadicCeilTime hτ m
  have hStop_le (m : ℕ) : hτ.measurableSpace ≤ (hStop m).measurableSpace :=
    hτ.measurableSpace_mono (hStop m)
      (fun p => WithTop.coe_le_coe.mpr (le_dyadicCeilTime m (τ p)))
  choose V hV using exists_finset_dyadicCeilTime_of_le hb
  let F (s : (ℝ≥0 → EInf) → ℝ≥0) (p : ℝ≥0 → EInf) :=
    xiTransitionExpectation Ξ d ψ (xiProcess Ξ (s p) p)
  let G (s : (ℝ≥0 → EInf) → ℝ≥0) (p : ℝ≥0 → EInf) := ψ (xiProcess Ξ (s p + d) p)
  let μ := (xiProcessLaw Ξ).restrict A
  have hF (m : ℕ) : Measurable (F (τm m)) :=
    (measurable_xiTransitionExpectation Ξ d hψ).comp
      ((measurable_xiProcess_finiteStopped Ξ (hStop m) (V m) (hV m)).mono
        (hStop m).measurableSpace_le le_rfl)
  have hG (m : ℕ) : Measurable (G (τm m)) :=
    hψ.comp (measurable_xiProcess_future_finiteStopped Ξ (hStop m) (V m) (hV m) d)
  have hFE (p : ℝ≥0 → EInf) : ∀ᶠ m in atTop, F (τm m) p = F τ p := by
    filter_upwards [eventually_xiPrefixState_dyadicCeilTime Ξ p (τ p) 0 n] with m hm
    unfold F ψ
    simp only [xiTransitionExpectation_comp_transitionPrefix]
    let hE := ((xiPartitionChain (α := Fin n) Ξ).semigroupChain d d.property).expect g
    change hE (xiPrefixState Ξ n (dyadicCeilTime m (τ p)) p) =
      hE (xiPrefixState Ξ n (τ p) p)
    exact congrArg hE (by simpa only [add_zero] using hm)
  have hGE (p : ℝ≥0 → EInf) : ∀ᶠ m in atTop, G (τm m) p = G τ p := by
    exact (eventually_xiPrefixState_dyadicCeilTime Ξ p (τ p) d n).mono fun _ hm => congrArg g hm
  have hlimF : Tendsto (fun m => ∫ p, F (τm m) p ∂μ) atTop (𝓝 (∫ p, F τ p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hF m).aestronglyMeasurable) (integrable_const C)
      (fun _ => Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
      (Eventually.of_forall fun p => by
        have he : (fun m => F (τm m) p) =ᶠ[atTop] (fun _ => F τ p) := hFE p
        exact tendsto_const_nhds.congr' he.symm)
  have hlimG : Tendsto (fun m => ∫ p, G (τm m) p ∂μ) atTop (𝓝 (∫ p, G τ p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hG m).aestronglyMeasurable) (integrable_const C)
      (fun _ => Eventually.of_forall fun _ => hC _)
      (Eventually.of_forall fun p => by
        have he : (fun m => G (τm m) p) =ᶠ[atTop] (fun _ => G τ p) := hGE p
        exact tendsto_const_nhds.congr' he.symm)
  have he (m : ℕ) : (∫ p, F (τm m) p ∂μ) = ∫ p, G (τm m) p ∂μ :=
    setIntegral_xiProcess_finiteStopped_future Ξ (hStop m) (V m) (hV m)
      d ψ hψ C hC (hStop_le m _ hA)
  change (∫ p, F τ p ∂μ) = ∫ p, G τ p ∂μ
  exact tendsto_nhds_unique hlimF (hlimG.congr (fun m => (he m).symm))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiPrefix_boundedStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) {b : ℝ≥0} (hb : ∀ p, τ p ≤ b)
    (d : ℝ≥0) (n : ℕ) (g : XiPrefixState n → ℝ) :
    (xiProcessLaw Ξ)[(fun p => g (xiPrefixState Ξ n (τ p + d) p)) | hτ.measurableSpace]
      =ᵐ[xiProcessLaw Ξ]
      fun p => xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (xiProcess Ξ (τ p) p) := by
  let ψ := g ∘ transitionPrefix n
  have hψ : Measurable ψ := Measurable.of_discrete.comp (measurable_transitionPrefix n)
  let C := ∑ x, ‖g x‖
  have hC (x : EInf) : ‖ψ x‖ ≤ C :=
    Finset.single_le_sum (f := fun x => ‖g x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (transitionPrefix n x))
  have hF := (measurable_xiTransitionExpectation Ξ d hψ).comp
    (measurable_xiProcess_boundedStopped Ξ hτ hb)
  have hG := hψ.comp (measurable_xiProcess_boundedStopped_future Ξ hτ hb d)
  have hi : Integrable (fun p => xiTransitionExpectation Ξ d ψ (xiProcess Ξ (τ p) p))
      (xiProcessLaw Ξ) := Integrable.of_bound
    (hF.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable C
      (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hj : Integrable (fun p => g (xiPrefixState Ξ n (τ p + d) p)) (xiProcessLaw Ξ) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hj
    (fun _ _ _ => hi.integrableOn)
    (fun _ hA _ => setIntegral_xiPrefix_boundedStopped_future Ξ hτ hb d n g hA)
    hF.aestronglyMeasurable

end Rhone.Coalescent.ExchangeablePartition
