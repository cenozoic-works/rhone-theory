/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePathKernel
public import Rhone.Coalescent.Xi.InfiniteUnboundedStopping

/-! # The Xi Markov property from any initial partition -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory Topology ProbabilityTheory
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

private noncomputable def pastPrefixes (s : ℝ≥0) (p : ℝ≥0 → EInf) (i : ℕ × Set.Iic s) :
    XiPrefixState i.1 :=
  xiPrefixState Ξ i.1 i.2.val p

private theorem xiPast_eq_prefix_comap (s : ℝ≥0) :
    xiPast Ξ s = MeasurableSpace.comap (pastPrefixes Ξ s) inferInstance := by
  unfold xiPast
  apply le_antisymm
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (p : ∀ i : ℕ × Set.Iic s, XiPrefixState i.1) (t : Set.Iic s) =>
        infinitePartitionOfObservations (fun n => p (n, t)))
    · exact Measurable.of_eval fun t => measurable_infinitePartitionOfObservations.comp
        (Measurable.of_eval fun n => measurable_pi_apply (n, t))
    · funext p t
      exact (Rhone.Coalescent.infinitePartitionOfObservations_finitePrefixes
        (xiProcess Ξ t.val p)).symm
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (p : Set.Iic s → EInf) (i : ℕ × Set.Iic s) => transitionPrefix i.1 (p i.2))
    · exact Measurable.of_eval fun i =>
        (measurable_transitionPrefix i.1).comp (measurable_pi_apply i.2)
    · rfl

private noncomputable def pastCylinders (s : ℝ≥0) : Set (Set (ℝ≥0 → EInf)) :=
  (Set.preimage (pastPrefixes Ξ s)) '' measurableCylinders
    (fun i : ℕ × Set.Iic s => XiPrefixState i.1)

private theorem xiPast_eq_generateFrom (s : ℝ≥0) :
    xiPast Ξ s = MeasurableSpace.generateFrom (pastCylinders Ξ s) := by
  rw [xiPast_eq_prefix_comap, ← generateFrom_measurableCylinders,
    MeasurableSpace.comap_generateFrom]
  rfl

private theorem isPiSystem_pastCylinders (s : ℝ≥0) : IsPiSystem (pastCylinders Ξ s) :=
  isPiSystem_measurableCylinders.comap (pastPrefixes Ξ s)

variable (μ : Measure (ℝ≥0 → EInf)) [IsProbabilityMeasure μ]
variable {x : ∀ n, XiPrefixState n}
variable (hLaw : ∀ n, ((xiPartitionFamily Ξ).chains n).HasFDD (x n) μ (xiPrefixState Ξ n))

omit [IsProbabilityMeasure μ] in
include hLaw in
private theorem setIntegral_xiPrefixFuture_cylinder {s u : ℝ≥0} (hsu : s ≤ u)
    (n : ℕ) (g : XiPrefixState n → ℝ) {B : Set (ℝ≥0 → EInf)}
    (hB : B ∈ pastCylinders Ξ s) :
    (∫ p in B, xiPrefixFuture Ξ n hsu g p ∂μ) =
      ∫ p in B, g (xiPrefixState Ξ n u p) ∂μ := by
  classical
  obtain ⟨C, hC, rfl⟩ := hB
  obtain ⟨I, D, _, rfl⟩ := (mem_measurableCylinders C).mp hC
  let J : Finset (Set.Iic s) := I.image Prod.snd
  let e := J.orderIsoOfFin rfl
  let v : Fin (J.card + 1) → ℝ≥0 := Fin.snoc (fun i => (e i).val.val) s
  have hv : Monotone v := by
    intro i j hij
    induction j using Fin.lastCases with
    | cast j =>
      induction i using Fin.lastCases with
      | cast i =>
        simp only [v, Fin.snoc_castSucc]
        exact e.monotone (Fin.castSucc_le_castSucc_iff.mp hij)
      | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
    | last =>
      induction i using Fin.lastCases with
      | cast i =>
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
        exact Set.mem_Iic.mp (e i).val.property
      | last => exact le_rfl
  let K := max (I.sup Prod.fst) n
  have hIK (i : I) : i.val.1 ≤ K := (Finset.le_sup i.property).trans (le_max_left _ _)
  let select (i : I) : Fin J.card :=
    e.symm ⟨i.val.2, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  have hselect (i : I) : v (select i).castSucc = i.val.2.val := by
    simp [v, select]
  let obs (z : Fin (J.card + 1) → XiPrefixState K) (i : I) :=
    restrictAlong (Fin.castLEEmb (hIK i)) (z (select i).castSucc)
  let P (p : ℝ≥0 → EInf) (j : Fin (J.card + 1)) := xiPrefixState Ξ K (v j) p
  have he : pastPrefixes Ξ s ⁻¹' cylinder I D = {p | P p ∈ obs ⁻¹' D} := by
    ext p
    change I.restrict (pastPrefixes Ξ s p) ∈ D ↔ obs (P p) ∈ D
    have hp : I.restrict (pastPrefixes Ξ s p) = obs (P p) := by
      funext i
      change xiPrefixState Ξ i.val.1 i.val.2.val p =
        restrictAlong (Fin.castLEEmb (hIK i)) (xiPrefixState Ξ K (v (select i).castSucc) p)
      rw [hselect]
      exact (restrictAlong_transitionPrefix (hIK i) (xiProcess Ξ i.val.2.val p)).symm
    rw [hp]
  let f := restrictAlong (Fin.castLEEmb (le_max_right (I.sup Prod.fst) n))
  have hF (t : ℝ≥0) (p : ℝ≥0 → EInf) : f (xiPrefixState Ξ K t p) = xiPrefixState Ξ n t p :=
    restrictAlong_transitionPrefix (le_max_right (I.sup Prod.fst) n) (xiProcess Ξ t p)
  have hlast : v (Fin.last J.card) = s := Fin.snoc_last _ _
  have hvu : v (Fin.last J.card) ≤ u := by
    rw [hlast]
    exact hsu
  have hPast := (hLaw K).setIntegral_future_eq v hv u hvu (obs ⁻¹' D) (g ∘ f)
  rw [he]
  have hR := RateChain.Lumps.semigroupChain_lumps
    (xiPartitionChain_lumps_restrictAlong Ξ (Fin.castLEEmb (le_max_right (I.sup Prod.fst) n)))
    ((u : ℝ) - (s : ℝ)) (sub_nonneg.mpr hsu)
  have hE (p : ℝ≥0 → EInf) :
      ((xiPartitionChain (α := Fin K) Ξ).semigroupChain ((u : ℝ) - s) (sub_nonneg.mpr hsu)).expect
          (g ∘ f) (xiPrefixState Ξ K s p) = xiPrefixFuture Ξ n hsu g p := by
    unfold xiPrefixFuture
    rw [congrFun (hR.expect_comp g), Function.comp_apply]
    exact congrArg _ (hF s p)
  change (∫ p in {p | P p ∈ obs ⁻¹' D}, (g ∘ f) (xiPrefixState Ξ K u p) ∂μ) =
    ∫ p in {p | P p ∈ obs ⁻¹' D},
      ((xiPartitionChain (α := Fin K) Ξ).semigroupChain
        ((u : ℝ) - v (Fin.last J.card)) (sub_nonneg.mpr hvu)).expect
          (g ∘ f) (xiPrefixState Ξ K (v (Fin.last J.card)) p) ∂μ at hPast
  simpa only [hlast, Function.comp_apply, hF, hE] using hPast.symm

include hLaw in
private theorem integrable_xiPrefix_futureValue (n : ℕ) (t : ℝ≥0) (g : XiPrefixState n → ℝ) :
    Integrable (g ∘ xiPrefixState Ξ n t) (μ) := by
  have hM := (hLaw n).measurable t
  have : IsProbabilityMeasure ((μ).map (xiPrefixState Ξ n t)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  exact Integrable.of_finite.comp_measurable hM

include hLaw in
private theorem setIntegral_xiPrefixFuture_from {s u : ℝ≥0} (hsu : s ≤ u)
    (n : ℕ) (g : XiPrefixState n → ℝ) {B : Set (ℝ≥0 → EInf)}
    (hB : MeasurableSet[xiPast Ξ s] B) :
    (∫ p in B, xiPrefixFuture Ξ n hsu g p ∂μ) =
      ∫ p in B, g (xiPrefixState Ξ n u p) ∂μ := by
  have hi : Integrable (xiPrefixFuture Ξ n hsu g) (μ) :=
    integrable_xiPrefix_futureValue Ξ μ hLaw n s _
  have hj : Integrable (fun p => g (xiPrefixState Ξ n u p)) (μ) :=
    integrable_xiPrefix_futureValue Ξ μ hLaw n u g
  have hUniv : (∫ p, xiPrefixFuture Ξ n hsu g p ∂μ) =
      ∫ p, g (xiPrefixState Ξ n u p) ∂μ := by
    have h := setIntegral_xiPrefixFuture_cylinder Ξ μ hLaw hsu n g (B := Set.univ)
      ⟨Set.univ, univ_mem_measurableCylinders _, Set.preimage_univ⟩
    simpa only [Measure.restrict_univ] using h
  induction B, hB using MeasurableSpace.induction_on_inter
      (xiPast_eq_generateFrom Ξ s) (isPiSystem_pastCylinders Ξ s) with
  | empty => simp
  | basic B h => exact setIntegral_xiPrefixFuture_cylinder Ξ μ hLaw hsu n g h
  | compl B hm ih =>
    have hm' := (xiPast_le Ξ s) _ hm
    rw [setIntegral_compl hm' hi, setIntegral_compl hm' hj, hUniv, ih]
  | iUnion B hd hm ih =>
    have hs (i : ℕ) := (xiPast_le Ξ s) _ (hm i)
    rw [integral_iUnion hs hd hi.integrableOn, integral_iUnion hs hd hj.integrableOn]
    exact tsum_congr ih

private theorem started_prefix_hasFDD (R : EInf) (n : ℕ) :
    ((xiPartitionFamily Ξ).chains n).HasFDD (transitionPrefix n R)
      (processLaw_from (xiPartitionFamily Ξ) R) (xiPrefixState Ξ n) := by
  let F := xiPartitionFamily Ξ
  let μ := processLaw_from F R
  have hF := processLaw_hasFDD_from F R n
  refine ⟨(xiPrefixState_hasFDD Ξ n).measurable, ?_⟩
  intro k t ht
  have hall : ∀ᵐ p ∂μ, ∀ i, regularizedProcess F (t i) p = p (t i) :=
    ae_all_iff.mpr fun i => regularizedProcess_ae_eq_from F R
      (xiPartitionFamily_coarsens Ξ) (t i)
  have he : (fun p i => xiPrefixState Ξ n (t i) p) =ᵐ[μ]
      (fun p i => transitionPrefix n (p (t i))) := by
    filter_upwards [hall] with p hp
    exact funext fun i => congrArg (transitionPrefix n) (hp i)
  rw [Measure.map_congr he]
  exact hF.map_fdd k t ht

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem setIntegral_xiPathKernel_prefix_future (R : EInf) (s d : ℝ≥0)
    (n : ℕ) (g : XiPrefixState n → ℝ) {A : Set GlobalPartitionPath}
    (hA : MeasurableSet[globalPartitionFiltration s] A) :
    (∫ p in A, xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (p.val s)
      ∂(xiPathKernel Ξ) R) =
    ∫ p in A, g (transitionPrefix n (p.val (s + d))) ∂(xiPathKernel Ξ) R := by
  let M := processLaw_from (xiPartitionFamily Ξ) R
  let P := xiGlobalPartitionPath Ξ
  have hAm := globalPartitionFiltration.le s _ hA
  have hPA : MeasurableSet[xiPast Ξ s] (P ⁻¹' A) := by
    rw [← comap_globalPartitionFiltration_xiGlobalPartitionPath Ξ]
    exact comap_measurable _ hA
  have hg : Measurable (g ∘ transitionPrefix n) := Measurable.of_discrete.comp
    (measurable_transitionPrefix n)
  let f (p : GlobalPartitionPath) :=
    xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (p.val s)
  let z (p : GlobalPartitionPath) := g (transitionPrefix n (p.val (s + d)))
  have hF : Measurable f := (measurable_xiTransitionExpectation Ξ d hg).comp
    (measurable_globalPartitionPath_eval s)
  have hG : Measurable z := hg.comp (measurable_globalPartitionPath_eval (s + d))
  have hP : AEMeasurable P M := (measurable_xiGlobalPartitionPath Ξ).aemeasurable
  change (∫ p in A, f p ∂M.map P) = ∫ p in A, z p ∂M.map P
  rw [setIntegral_map hAm hF.aestronglyMeasurable hP,
    setIntegral_map hAm hG.aestronglyMeasurable hP]
  simp only [f, z, P, xiGlobalPartitionPath_apply, xiTransitionExpectation_comp_transitionPrefix]
  have hs : s ≤ s + d := le_add_of_nonneg_right zero_le
  have hlag : ((s + d : ℝ≥0) : ℝ) - (s : ℝ) = d := by push_cast; ring
  simpa only [xiPrefixFuture, hlag, P, xiPrefixState, transitionPrefix] using
    setIntegral_xiPrefixFuture_from Ξ M (started_prefix_hasFDD Ξ R) hs n g hPA

private theorem setIntegral_xiPathKernel_prefix_countableStopped (R : EInf)
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (hcount : (Set.range τ).Countable) (d : ℝ≥0) (n : ℕ) (g : XiPrefixState n → ℝ)
    {A : Set GlobalPartitionPath} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (p.val (τ p))
      ∂(xiPathKernel Ξ) R) =
    ∫ p in A, g (transitionPrefix n (p.val (τ p + d))) ∂(xiPathKernel Ξ) R := by
  let M := (xiPathKernel Ξ) R
  let ψ := g ∘ transitionPrefix n
  have hψ : Measurable ψ := Measurable.of_discrete.comp (measurable_transitionPrefix n)
  let C := ∑ x, ‖g x‖
  have hC (x : EInf) : ‖ψ x‖ ≤ C :=
    Finset.single_le_sum (f := fun x => ‖g x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (transitionPrefix n x))
  let F (p : GlobalPartitionPath) := xiTransitionExpectation Ξ d ψ (p.val (τ p))
  let G (p : GlobalPartitionPath) := ψ (p.val (τ p + d))
  have hv := (measurable_globalPartitionPath_stopped hτ).mono hτ.measurableSpace_le le_rfl
  have hi : Integrable F M := Integrable.of_bound
    ((measurable_xiTransitionExpectation Ξ d hψ).comp hv).aestronglyMeasurable C
    (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hj : Integrable G M := Integrable.of_bound
    (hψ.comp (measurable_globalPartitionPath_stopped_future hτ d)).aestronglyMeasurable C
    (Eventually.of_forall fun _ => hC _)
  let V := Set.range τ
  let : Countable V := hcount.to_subtype
  let B (t : V) : Set GlobalPartitionPath := A ∩ {p | (τ p : WithTop ℝ≥0) = t.val}
  have hB (t : V) : MeasurableSet[globalPartitionFiltration t.val] (B t) :=
    (hτ.measurableSet_inter_eq_iff A t.val).mp (hA.inter (hτ.measurableSet_eq' t.val))
  have hBm (t : V) : MeasurableSet (B t) := globalPartitionFiltration.le _ _ (hB t)
  have hBd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hij (Subtype.ext (WithTop.coe_injective (hp.2.symm.trans hq.2)))
  have hU : A = ⋃ t : V, B t := by
    ext p
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_eq_coe]
    exact ⟨fun hp => ⟨⟨τ p, Set.mem_range_self p⟩, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
  change (∫ p in A, F p ∂M) = ∫ p in A, G p ∂M
  rw [hU, integral_iUnion hBm hBd hi.integrableOn, integral_iUnion hBm hBd hj.integrableOn]
  apply tsum_congr
  intro t
  have hvB {p : GlobalPartitionPath} (hp : p ∈ B t) : τ p = t.val :=
    WithTop.coe_injective hp.2
  calc
    ∫ p in B t, F p ∂M = ∫ p in B t, xiTransitionExpectation Ξ d ψ (p.val t.val) ∂M :=
      setIntegral_congr_fun (hBm t) (fun p hp => by simp only [F, hvB hp])
    _ = ∫ p in B t, ψ (p.val (t.val + d)) ∂M :=
      setIntegral_xiPathKernel_prefix_future Ξ R t.val d n g (hB t)
    _ = ∫ p in B t, G p ∂M :=
      setIntegral_congr_fun (hBm t) (fun p hp => by simp only [G, hvB hp])

omit [∀ n, MetricSpace (XiPrefixState n)] in
private theorem eventually_prefix_dyadicCeilTime (p : GlobalPartitionPath) (t d : ℝ≥0) (n : ℕ) :
    ∀ᶠ m in atTop,
      transitionPrefix n (p.val (dyadicCeilTime m t + d)) =
      transitionPrefix n (p.val (t + d)) := by
  have hConv : Tendsto (fun m => dyadicCeilTime m t + d) atTop (𝓝 (t + d)) :=
    (tendsto_dyadicCeilTime t).add_const d
  have hSide : ∀ᶠ m in atTop, dyadicCeilTime m t + d ∈ Set.Ici (t + d) :=
    Eventually.of_forall fun m => add_le_add_left (le_dyadicCeilTime m t) d
  have hRight := continuousWithinAt_Ioi_iff_Ici.mp (p.property.isRightContinuous (t + d))
  have hR : Tendsto p.val (𝓝[≥] (t + d)) (𝓝 (p.val (t + d))) := hRight
  have hLimit := hR.comp (tendsto_nhdsWithin_iff.mpr ⟨hConv, hSide⟩)
  filter_upwards [hLimit (Metric.ball_mem_nhds (p.val (t + d))
    (show 0 < (1 / 2 : ℝ) ^ n by positivity))] with m hm
  exact congrArg Rhone.Coalescent.finitePartitionOfSetoid
    (restrictInf_eq_of_dist_lt (Metric.mem_ball.mp hm))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem setIntegral_xiPathKernel_prefix_stopped (R : EInf)
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (d : ℝ≥0) (n : ℕ) (g : XiPrefixState n → ℝ)
    {A : Set GlobalPartitionPath} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (p.val (τ p))
      ∂(xiPathKernel Ξ) R) =
    ∫ p in A, g (transitionPrefix n (p.val (τ p + d))) ∂(xiPathKernel Ξ) R := by
  let M := ((xiPathKernel Ξ) R).restrict A
  let ψ := g ∘ transitionPrefix n
  have hψ : Measurable ψ := Measurable.of_discrete.comp (measurable_transitionPrefix n)
  let C := ∑ x, ‖g x‖
  have hC (x : EInf) : ‖ψ x‖ ≤ C :=
    Finset.single_le_sum (f := fun x => ‖g x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (transitionPrefix n x))
  let u (m : ℕ) (p : GlobalPartitionPath) := dyadicCeilTime m (τ p)
  have hu (m : ℕ) : IsStoppingTime globalPartitionFiltration (fun p => (u m p : WithTop ℝ≥0)) :=
    isStoppingTime_dyadicCeilTime hτ m
  have hAu (m : ℕ) : MeasurableSet[(hu m).measurableSpace] A :=
    hτ.measurableSpace_mono (hu m)
      (fun p => WithTop.coe_le_coe.mpr (le_dyadicCeilTime m (τ p))) _ hA
  have hc (m : ℕ) : (Set.range (u m)).Countable := by
    apply (Set.countable_range (fun k : ℕ => (k : ℝ≥0) / (2 : ℝ≥0) ^ m)).mono
    rintro _ ⟨p, rfl⟩
    exact ⟨⌈(τ p : ℝ) * (2 : ℝ) ^ m⌉₊, rfl⟩
  let F (s : GlobalPartitionPath → ℝ≥0) (p : GlobalPartitionPath) :=
    xiTransitionExpectation Ξ d ψ (p.val (s p))
  let G (s : GlobalPartitionPath → ℝ≥0) (p : GlobalPartitionPath) := ψ (p.val (s p + d))
  have hlimF : Tendsto (fun m => ∫ p, F (u m) p ∂M) atTop (𝓝 (∫ p, F τ p ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro m
      have hm := (measurable_globalPartitionPath_stopped (hu m)).mono
        (hu m).measurableSpace_le le_rfl
      exact ((measurable_xiTransitionExpectation Ξ d hψ).comp hm).aestronglyMeasurable
    · exact integrable_const C
    · exact fun _ => Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _
    · apply Eventually.of_forall
      intro p
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_prefix_dyadicCeilTime p (τ p) 0 n] with m hm
      have he : transitionPrefix n (p.val (u m p)) = transitionPrefix n (p.val (τ p)) := by
        simpa only [u, add_zero] using hm
      simp only [F, ψ, xiTransitionExpectation_comp_transitionPrefix, he]
  have hlimG : Tendsto (fun m => ∫ p, G (u m) p ∂M) atTop (𝓝 (∫ p, G τ p ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun m => (hψ.comp
        (measurable_globalPartitionPath_stopped_future (hu m) d)).aestronglyMeasurable
    · exact integrable_const C
    · exact fun _ => Eventually.of_forall fun _ => hC _
    · exact Eventually.of_forall fun p => tendsto_const_nhds.congr'
        ((eventually_prefix_dyadicCeilTime p (τ p) d n).mono fun _ hm => (congrArg g hm).symm)
  exact tendsto_nhds_unique hlimF (hlimG.congr fun m =>
    (setIntegral_xiPathKernel_prefix_countableStopped Ξ R (hu m) (hc m) d n g (hAu m)).symm)

end Rhone.Coalescent.ExchangeablePartition
