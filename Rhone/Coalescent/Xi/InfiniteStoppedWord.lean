/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteStoppedCylinder
public import Rhone.Coalescent.Xi.InfiniteShiftedPath

/-! # The conditional law of finite prefix words after a stopping time -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Finset
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private noncomputable def prefixTest (n : ℕ) (y : XiPrefixState n) (R : EInf) : ℝ :=
  if transitionPrefix n R = y then 1 else 0

private theorem measurable_prefixTest (n : ℕ) (y : XiPrefixState n) :
    Measurable (prefixTest n y) := by
  apply (Measurable.of_discrete (f := fun z : XiPrefixState n => if z = y then (1 : ℝ) else 0)).comp
  exact measurable_transitionPrefix n

private theorem norm_prefixTest_le (n : ℕ) (y : XiPrefixState n) (R : EInf) :
    ‖prefixTest n y R‖ ≤ 1 := by
  unfold prefixTest
  split <;> simp

private noncomputable def prefixWord (n : ℕ) :
    {k : ℕ} → (Fin k → ℝ≥0) → (Fin k → XiPrefixState n) → List (ℝ≥0 × (EInf → ℝ))
  | 0, _, _ => []
  | _ + 1, t, y => (t 0, prefixTest n (y 0)) :: prefixWord n
      (fun i => t i.succ - t 0) (Fin.tail y)

private theorem prefixWord_measurable_bounded (n : ℕ) {k : ℕ}
    (t : Fin k → ℝ≥0) (y : Fin k → XiPrefixState n) :
    ∀ q ∈ prefixWord n t y, Measurable q.2 ∧ ∃ C : ℝ, ∀ x, ‖q.2 x‖ ≤ C := by
  induction k with
  | zero => simp [prefixWord]
  | succ k ih =>
    intro q hq
    rw [prefixWord, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨measurable_prefixTest n _, 1, norm_prefixTest_le n _⟩
    · exact ih _ _ q hq

private theorem xiFutureCylinder_prefixWord (p : GlobalPartitionPath) (s : ℝ≥0)
    (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (y : Fin k → XiPrefixState n) :
    xiFutureCylinder p s (prefixWord n t y) =
      if ∀ i, transitionPrefix n (p.val (s + t i)) = y i then 1 else 0 := by
  induction k generalizing s with
  | zero => simp [prefixWord, xiFutureCylinder]
  | succ k ih =>
    let u (i : Fin k) := t i.succ - t 0
    have hu : Monotone u := fun _ _ h => tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr h)) _
    rw [prefixWord, xiFutureCylinder, ih _ u hu]
    have he (i : Fin k) : s + t 0 + u i = s + t i.succ := by
      rw [add_assoc, add_tsub_cancel_of_le (ht (Fin.zero_le i.succ))]
    simp only [he, prefixTest, Fin.tail, Fin.forall_fin_succ]
    split <;> simp_all

private theorem xiCylinderExpectation_prefixWord (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (y : Fin k → XiPrefixState n)
    (R : EInf) :
    xiCylinderExpectation Ξ (prefixWord n t y) R =
      ((xiPartitionFamily Ξ).chains n).fddMass (transitionPrefix n R)
        (fun i => (t i : ℝ)) y := by
  let F := xiPartitionFamily Ξ
  let Q := F.chains n
  induction k generalizing R with
  | zero => simp [prefixWord, xiCylinderExpectation, RateChain.fddMass]
  | succ k ih =>
    let u (i : Fin k) := t i.succ - t 0
    have hu : Monotone u := fun _ _ h => tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr h)) _
    let a (π : XiPrefixState n) := if π = y 0 then
      Q.fddMass (y 0) (fun i => (u i : ℝ)) (Fin.tail y) else 0
    have he (S : EInf) :
        prefixTest n (y 0) S * xiCylinderExpectation Ξ (prefixWord n u (Fin.tail y)) S =
          a (transitionPrefix n S) := by
      rw [ih u hu]
      unfold prefixTest a
      split
      · rename_i h
        rw [h, one_mul]
      · rw [zero_mul]
    change (∫ S, prefixTest n (y 0) S *
      xiCylinderExpectation Ξ (prefixWord n u (Fin.tail y)) S ∂transitionLaw F (t 0) R) = _
    simp_rw [he]
    rw [← integral_map (measurable_transitionPrefix n).aemeasurable
      (Measurable.of_discrete (f := a)).aestronglyMeasurable,
      transitionLaw_prefix, FinChain.integral_kernel,
      RateChain.fddMass_succ]
    have hlag (i : Fin k) : (u i : ℝ) = (t i.succ : ℝ) - (t 0 : ℝ) :=
      NNReal.coe_sub (ht (Fin.zero_le i.succ))
    simp only [a, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hlag,
      FinChain.expect, RateChain.semigroupChain, Q, F, Matrix.mulVec, dotProduct]

variable [∀ n, MetricSpace (XiPrefixState n)]
variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

private theorem measurable_xiShiftedPath_stopped {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0))) :
    Measurable (fun p => xiShiftedPath Ξ (p, τ p)) :=
  (measurable_xiShiftedPath Ξ).comp (measurable_id.prodMk hτ.measurable'.untopA)

private theorem xiShiftedPath_stopped_eval_ae {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (t : ℝ≥0) :
    (fun p => (xiShiftedPath Ξ (p, τ p)).val t) =ᵐ[xiGlobalPartitionPathLaw Ξ]
      fun p => p.val (τ p + t) := by
  have hm : MeasurableSet {p : GlobalPartitionPath |
      (xiShiftedPath Ξ (p, τ p)).val t = p.val (τ p + t)} :=
    measurableSet_eq_fun ((measurable_globalPartitionPath_eval t).comp
      (measurable_xiShiftedPath_stopped Ξ hτ))
      (measurable_globalPartitionPath_stopped_future hτ t)
  change ∀ᵐ p ∂(xiProcessLaw Ξ).map (xiGlobalPartitionPath Ξ),
    (xiShiftedPath Ξ (p, τ p)).val t = p.val (τ p + t)
  apply (ae_map_iff (measurable_xiGlobalPartitionPath Ξ).aemeasurable hm).mpr
  exact ae_of_all _ fun p => xiShiftedPath_apply Ξ _ (monotone_xiGlobalPartitionPath Ξ p) _ t

private theorem xiPathKernel_real_word (R : EInf) (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (y : Fin k → XiPrefixState n) :
    ((xiPathKernel Ξ) R).real
        {p | ∀ i, transitionPrefix n (p.val (t i)) = y i} =
      ((xiPartitionFamily Ξ).chains n).fddMass (transitionPrefix n R)
        (fun i => (t i : ℝ)) y := by
  have hm (s : ℝ≥0) : Measurable (fun p : GlobalPartitionPath =>
      transitionPrefix n (p.val s)) :=
    (measurable_transitionPrefix n).comp (measurable_globalPartitionPath_eval s)
  have hF := finiteChain_hasFDD_of_fddFinset (R := (xiPartitionFamily Ξ).chains n)
    (transitionPrefix n R) ((xiPathKernel Ξ) R)
    (fun s (p : GlobalPartitionPath) => transitionPrefix n (p.val s)) hm
    (fun T => map_xiPathKernel_finiteTimeSample Ξ R T n)
  have he := congrArg (fun m : Measure (Fin k → XiPrefixState n) => m {y}) (hF.map_fdd k t ht)
  rw [Measure.map_apply (measurable_pi_iff.2 fun i => hm (t i)) (measurableSet_singleton _),
    RateChain.fdd_apply_singleton] at he
  have hEq : (fun (p : GlobalPartitionPath) i => transitionPrefix n (p.val (t i))) ⁻¹' {y} =
      {p | ∀ i, transitionPrefix n (p.val (t i)) = y i} := by
    ext p
    exact ⟨fun hp i => congrFun hp i, fun hp => funext hp⟩
  rw [hEq] at he
  rw [Measure.real, he, ENNReal.toReal_ofReal]
  exact RateChain.fddMass_nonneg _ _ (fun _ _ h => ht h) (fun i => (t i).coe_nonneg) _

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiGlobalPartitionPathLaw_stopped_prefixWord {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (y : Fin k → XiPrefixState n) :
    let B := {p : GlobalPartitionPath | ∀ i, transitionPrefix n (p.val (t i)) = y i}
    (xiGlobalPartitionPathLaw Ξ)[(fun p =>
      B.indicator (fun _ => (1 : ℝ)) (xiShiftedPath Ξ (p, τ p))) | hτ.measurableSpace]
      =ᵐ[xiGlobalPartitionPathLaw Ξ] fun p => ((xiPathKernel Ξ) (p.val (τ p))).real B := by
  classical
  let μ := xiGlobalPartitionPathLaw Ξ
  let B := {p : GlobalPartitionPath | ∀ i, transitionPrefix n (p.val (t i)) = y i}
  have he : (fun p => B.indicator (fun _ => (1 : ℝ)) (xiShiftedPath Ξ (p, τ p))) =ᵐ[μ]
      fun p => xiFutureCylinder p (τ p) (prefixWord n t y) := by
    have hall : ∀ᵐ p ∂μ, ∀ i, (xiShiftedPath Ξ (p, τ p)).val (t i) = p.val (τ p + t i) :=
      ae_all_iff.mpr (fun i => xiShiftedPath_stopped_eval_ae Ξ hτ (t i))
    filter_upwards [hall] with p hp
    rw [xiFutureCylinder_prefixWord p _ n t ht y, Set.indicator_apply]
    simp only [B, Set.mem_ofPred_eq, hp]
  change μ[(fun p => B.indicator (fun _ => (1 : ℝ)) (xiShiftedPath Ξ (p, τ p))) |
    hτ.measurableSpace] =ᵐ[μ] fun p => ((xiPathKernel Ξ) (p.val (τ p))).real B
  refine (condExp_congr_ae he).trans
    ((condExp_xiGlobalPartitionPathLaw_stopped_cylinder Ξ (prefixWord n t y)
      (prefixWord_measurable_bounded n t y) hτ).mono fun p hp => ?_)
  rw [hp]
  change xiCylinderExpectation Ξ (prefixWord n t y) (p.val (τ p)) =
    ((xiPathKernel Ξ) (p.val (τ p))).real B
  rw [xiCylinderExpectation_prefixWord Ξ n t ht y, xiPathKernel_real_word Ξ _ n t ht y]

private theorem xiStoppedPath_map_eval_eq {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    {A : Set GlobalPartitionPath} (hA : MeasurableSet[hτ.measurableSpace] A)
    (T : Finset ℝ≥0) (n : ℕ) :
    let μ := (xiGlobalPartitionPathLaw Ξ).restrict A
    let f (p : GlobalPartitionPath) (t : T) := transitionPrefix n (p.val t)
    (μ.map (fun p => xiShiftedPath Ξ (p, τ p))).map f =
      (xiPathKernel Ξ ∘ₘ (μ.map fun p => p.val (τ p))).map f := by
  classical
  let μ := xiGlobalPartitionPathLaw Ξ
  let L := μ.restrict A
  let K := xiPathKernel Ξ
  let g (p : GlobalPartitionPath) := xiShiftedPath Ξ (p, τ p)
  let v (p : GlobalPartitionPath) := p.val (τ p)
  let f (p : GlobalPartitionPath) (t : T) := transitionPrefix n (p.val t)
  have hAm := hτ.measurableSpace_le _ hA
  have hg : Measurable g := measurable_xiShiftedPath_stopped Ξ hτ
  have hv : Measurable v := (measurable_globalPartitionPath_stopped hτ).mono
    hτ.measurableSpace_le le_rfl
  have hf : Measurable f := measurable_pi_iff.2 fun t =>
    (measurable_transitionPrefix n).comp (measurable_globalPartitionPath_eval t)
  change ((L.map g).map f) = (K ∘ₘ (L.map v)).map f
  apply ext_iff_measureReal_singleton.mpr
  intro y
  let e := T.orderIsoOfFin rfl
  have ht : Monotone (fun i => (e i).val) := fun _ _ h => e.monotone h
  let B : Set GlobalPartitionPath := f ⁻¹' {y}
  have hB : MeasurableSet B := hf (measurableSet_singleton _)
  have hBword : {p : GlobalPartitionPath |
      ∀ i, transitionPrefix n (p.val (e i).val) = y (e i)} = B := by
    ext p
    change (∀ i, f p (e i) = y (e i)) ↔ f p = y
    refine ⟨fun h => funext fun t => ?_, fun h i => congrFun h (e i)⟩
    obtain ⟨i, rfl⟩ := e.surjective t
    exact h i
  have hce := condExp_xiGlobalPartitionPathLaw_stopped_prefixWord Ξ hτ n
    (fun i => (e i).val) ht (fun i => y (e i))
  dsimp only at hce
  rw [hBword] at hce
  let w : GlobalPartitionPath → ℝ := B.indicator 1
  have hw : Measurable w := measurable_const.indicator hB
  have hwb (p : GlobalPartitionPath) : ‖w p‖ ≤ 1 := by
    change ‖B.indicator (fun _ => (1 : ℝ)) p‖ ≤ 1
    rw [Set.indicator_apply]
    split <;> simp
  have hwi : Integrable (w ∘ g) μ :=
    Integrable.of_bound (hw.comp hg).aestronglyMeasurable 1
      (Eventually.of_forall fun p => hwb (g p))
  rw [show ((L.map g).map f).real {y} = (L.map g).real B by
        rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton _)]
        rfl,
      show ((K ∘ₘ L.map v).map f).real {y} = (K ∘ₘ L.map v).real B by
        rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton _)]
        rfl]
  calc
    (L.map g).real B = ∫ p, w p ∂(L.map g) := (integral_indicator_one hB).symm
    _ = ∫ p in A, w (g p) ∂μ := integral_map hg.aemeasurable hw.aestronglyMeasurable
    _ = ∫ p in A, μ[w ∘ g | hτ.measurableSpace] p ∂μ :=
      (setIntegral_condExp hτ.measurableSpace_le hwi hA).symm
    _ = ∫ p in A, (K (v p)).real B ∂μ :=
      setIntegral_congr_ae hAm (hce.mono fun _ h _ => h)
    _ = ∫ R, (K R).real B ∂(L.map v) :=
      (integral_map hv.aemeasurable
        (K.measurable_coe hB).ennreal_toReal.aestronglyMeasurable).symm
    _ = (K ∘ₘ L.map v).real B := by
      rw [measureReal_def, Measure.bind_apply hB K.aemeasurable]
      simp only [measureReal_def]
      exact integral_toReal (K.measurable_coe hB).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _)

private theorem map_observation_eq_of_map_finiteTimeSample_eq
    {μ ν : Measure GlobalPartitionPath} [IsFiniteMeasure μ]
    (h : ∀ (T : Finset ℝ≥0) (n : ℕ),
      μ.map (fun (p : GlobalPartitionPath) (t : T) => transitionPrefix n (p.val t)) =
        ν.map (fun (p : GlobalPartitionPath) (t : T) => transitionPrefix n (p.val t))) :
    μ.map (Rhone.Coalescent.lambdaProcessObservation ∘ GlobalPartitionPath.val) =
      ν.map (Rhone.Coalescent.lambdaProcessObservation ∘ GlobalPartitionPath.val) := by
  let f := Rhone.Coalescent.lambdaProcessObservation ∘ GlobalPartitionPath.val
  have hm : Measurable f := Rhone.Coalescent.measurable_lambdaProcessObservation.comp
    (measurable_pi_iff.2 measurable_globalPartitionPath_eval)
  let P (I : Finset Rhone.Coalescent.LambdaObservationIndex) := (μ.map f).map I.restrict
  have hP (I) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  apply IsProjectiveLimit.unique (P := P) (fun I => rfl)
  intro I
  let n := Rhone.Coalescent.lambdaObservationSize I
  let T := Rhone.Coalescent.lambdaObservationTimes I
  let v (p : GlobalPartitionPath) (t : T) := transitionPrefix n (p.val t)
  have hv : Measurable v := measurable_pi_iff.2 fun t =>
    (measurable_transitionPrefix n).comp (measurable_globalPartitionPath_eval t)
  have he : I.restrict ∘ f = Rhone.Coalescent.lambdaObservationMap I ∘ v := by
    funext p i
    exact (restrictAlong_transitionPrefix
      (Finset.le_sup (f := Prod.snd) i.property) (p.val i.val.1)).symm
  change (ν.map f).map I.restrict = (μ.map f).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) hm,
    Measure.map_map (Finset.measurable_restrict I) hm, he,
    ← Measure.map_map Measurable.of_discrete hv,
    ← Measure.map_map Measurable.of_discrete hv, h T n]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem map_restrict_xiGlobalPartitionPathLaw_stopped_path
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    {A : Set GlobalPartitionPath} (hA : MeasurableSet[hτ.measurableSpace] A) :
    let μ := (xiGlobalPartitionPathLaw Ξ).restrict A
    μ.map (fun p => xiShiftedPath Ξ (p, τ p)) =
      xiPathKernel Ξ ∘ₘ (μ.map fun p => p.val (τ p)) := by
  let μ := (xiGlobalPartitionPathLaw Ξ).restrict A
  let g (p : GlobalPartitionPath) := xiShiftedPath Ξ (p, τ p)
  let v (p : GlobalPartitionPath) := p.val (τ p)
  let f := Rhone.Coalescent.lambdaProcessObservation ∘ GlobalPartitionPath.val
  let d (y : ∀ i, Rhone.Coalescent.LambdaObservationState i) :=
    xiGlobalPartitionPath Ξ fun t => Rhone.Coalescent.infiniteLambdaProcess t y
  have hf : Measurable f := Rhone.Coalescent.measurable_lambdaProcessObservation.comp
    (measurable_pi_iff.2 measurable_globalPartitionPath_eval)
  have hd : Measurable d := (measurable_xiGlobalPartitionPath Ξ).comp
    (measurable_pi_iff.2 Rhone.Coalescent.measurable_infiniteLambdaProcess)
  have hg : Measurable g := measurable_xiShiftedPath_stopped Ξ hτ
  have hdec (p : GlobalPartitionPath) (hp : Monotone p.val) : d (f p) = p := by
    apply GlobalPartitionPath.ext
    funext t
    change (xiGlobalPartitionPath Ξ (fun u => Rhone.Coalescent.infiniteLambdaProcess u
      (Rhone.Coalescent.lambdaProcessObservation p.val))).val t = p.val t
    simp_rw [Rhone.Coalescent.infiniteLambdaProcess_observe]
    simpa only [xiShiftedPath, zero_add] using xiShiftedPath_apply Ξ p hp 0 t
  have hg' : (d ∘ f) ∘ g = g := by
    funext p
    exact hdec (g p) (monotone_xiGlobalPartitionPath Ξ _)
  change μ.map g = xiPathKernel Ξ ∘ₘ (μ.map v)
  have he := map_observation_eq_of_map_finiteTimeSample_eq
    (fun T n => xiStoppedPath_map_eval_eq Ξ hτ hA T n)
  change (μ.map g).map f = (xiPathKernel Ξ ∘ₘ μ.map v).map f at he
  have h := congrArg (Measure.map d) he
  rw [Measure.map_map hd hf, Measure.map_map (hd.comp hf) hg, hg',
    Measure.map_map hd hf, Measure.map_comp _ _ (hd.comp hf)] at h
  refine h.trans (Measure.comp_congr (Eventually.of_forall fun R => ?_))
  rw [Kernel.map_apply _ (hd.comp hf)]
  change (((processLaw_from (xiPartitionFamily Ξ) R).map (xiGlobalPartitionPath Ξ)).map
    (d ∘ f)) = (processLaw_from (xiPartitionFamily Ξ) R).map (xiGlobalPartitionPath Ξ)
  rw [Measure.map_map (hd.comp hf) (measurable_xiGlobalPartitionPath Ξ)]
  congr 1
  funext p
  exact hdec _ (monotone_xiGlobalPartitionPath Ξ p)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiGlobalPartitionPathLaw_stopped_path
    {τ : GlobalPartitionPath → ℝ≥0}
    (hτ : IsStoppingTime globalPartitionFiltration (fun p => (τ p : WithTop ℝ≥0)))
    (g : GlobalPartitionPath → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ p, ‖g p‖ ≤ C) :
    (xiGlobalPartitionPathLaw Ξ)[(fun p => g (xiShiftedPath Ξ (p, τ p))) | hτ.measurableSpace]
      =ᵐ[xiGlobalPartitionPathLaw Ξ] fun p =>
        ∫ q, g q ∂(xiPathKernel Ξ) (p.val (τ p)) := by
  let μ := xiGlobalPartitionPathLaw Ξ
  let s (p : GlobalPartitionPath) := xiShiftedPath Ξ (p, τ p)
  let v (p : GlobalPartitionPath) := p.val (τ p)
  let K := xiPathKernel Ξ
  let G (R : EInf) := ∫ q, g q ∂K R
  have hG : Measurable G := hg.stronglyMeasurable.integral_kernel.measurable
  have hGh (R : EInf) : ‖G R‖ ≤ C := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K R) (Eventually.of_forall hC)
  have hs : Measurable s := measurable_xiShiftedPath_stopped Ξ hτ
  have hv : Measurable[hτ.measurableSpace] v := measurable_globalPartitionPath_stopped hτ
  have hv' := hv.mono hτ.measurableSpace_le le_rfl
  have hi : Integrable (g ∘ s) μ := Integrable.of_bound (hg.comp hs).aestronglyMeasurable C
    (Eventually.of_forall fun p => hC (s p))
  have hj : Integrable (G ∘ v) μ := Integrable.of_bound (hG.comp hv').aestronglyMeasurable C
    (Eventually.of_forall fun p => hGh (v p))
  change μ[g ∘ s | hτ.measurableSpace] =ᵐ[μ] G ∘ v
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hi
    (fun _ _ _ => hj.integrableOn) _ (hG.comp hv).aestronglyMeasurable
  intro A hA _
  let M := μ.restrict A
  have hpath : M.map s = K ∘ₘ (M.map v) :=
    map_restrict_xiGlobalPartitionPathLaw_stopped_path Ξ hτ hA
  have hgi : Integrable g (K ∘ₘ (M.map v)) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have hIk : (∫ q, g q ∂(K ∘ₘ (M.map v))) = ∫ R, G R ∂(M.map v) := by
    rw [Measure.comp_eq_comp_const_apply] at hgi ⊢
    exact Kernel.integral_comp hgi
  calc
    ∫ p in A, G (v p) ∂μ = ∫ R, G R ∂(M.map v) :=
      (integral_map hv'.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ q, g q ∂(K ∘ₘ (M.map v)) := hIk.symm
    _ = ∫ q, g q ∂(M.map s) := by rw [hpath]
    _ = ∫ p in A, g (s p) ∂μ := integral_map hs.aemeasurable hg.aestronglyMeasurable

end Rhone.Coalescent.ExchangeablePartition
