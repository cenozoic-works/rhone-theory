/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCoupledTrace
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalThinning
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalMartingaleExistence
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalDensity

/-! # Intrinsic physical marginals of the paired spatial trace step -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open Rhone.Coalescent.IntervalProcess (measurable_sigma_of_fibers)
open scoped NNReal ENNReal BigOperators

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

theorem measurable_traceProfile_fixed (p : X → ℝ) (hp : Measurable p)
    (n : ℕ) (h : Trace X n) : Measurable (traceProfile p n h) :=
  (measurable_traceProfile p hp n).comp
    (measurable_prodMk_left : Measurable (fun x : X ↦ (h,x)))

noncomputable def encodeTraceProfile (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (n : ℕ) (h : Trace X n) : PhysicalProfile μ :=
  physicalProfileOfDensity μ (traceProfile p n h) (measurable_traceProfile_fixed p hp n h)
    (traceProfile_mem p hp01 n h)

omit [IsOpenPosMeasure μ] in
theorem measurable_encodeTraceProfile (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) :
    Measurable (encodeTraceProfile μ p hp hp01 n) :=
  measurable_physicalProfileOfDensity μ (measurable_traceProfile p hp n)
    (measurable_traceProfile_fixed p hp n) (traceProfile_mem p hp01 n)

omit [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
theorem encodeTraceProfile_snoc (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (n : ℕ) (h : Trace X n) (e : EventSpec X) (b : Bool) :
    encodeTraceProfile μ p hp hp01 (n+1) (Fin.snoc h (e,b)) =
      physicalUpdate μ (encodeTraceProfile μ p hp hp01 n h) e b := by
  apply Subtype.ext
  have hfun : traceProfile p (n+1) (Fin.snoc h (e,b)) = update (traceProfile p n h) e b := by
    funext x
    simp only [traceProfile, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]
  change profileJointMeasure μ (traceProfile p (n+1) (Fin.snoc h (e,b))) = _
  rw [hfun]
  exact profileJointMeasure_update μ _ (measurable_traceProfile_fixed p hp n h)
    (traceProfile_mem p hp01 n h) e b

theorem lintegral_physicalEventStep_ofDensity (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X)
    {F : PhysicalProfile μ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂physicalEventStep μ (physicalProfileOfDensity μ p hp hp01,e)) =
      ∫⁻ z, ∑ b : Bool, ENNReal.ofReal (parentAlleleMass p (e,z) b) *
        F (physicalUpdate μ (physicalProfileOfDensity μ p hp hp01) e b) ∂parentKernel μ e := by
  let M := physicalProfileOfDensity μ p hp hp01
  have hu := measurable_physicalUpdate μ
  have hFu : Measurable (fun q : (PhysicalProfile μ × EventSpec X) × Bool ↦
      F (physicalUpdate μ q.1.1 q.1.2 q.2)) := hF.comp hu
  rw [physicalEventStep, Kernel.lintegral_map _ hu _ hF, Kernel.lintegral_id_prod hFu _ _,
    Kernel.map_apply _ measurable_snd, lintegral_fintype]
  change (∑ b : Bool, F (physicalUpdate μ M e b) * ((physicalParent μ (M,e)).map Prod.snd) {b}) = _
  have hparent (b : Bool) : ((physicalParent μ (M,e)).map Prod.snd) {b} =
      ∫⁻ z, ENNReal.ofReal (parentAlleleMass p (e,z) b) ∂parentKernel μ e :=
    physicalParent_type_ofDensity μ p hp hp01 e b
  have hm (b : Bool) : Measurable (fun z : X ↦ ENNReal.ofReal (parentAlleleMass p (e,z) b)) :=
    ((measurable_parentAlleleMass p hp).comp
      (measurable_prodMk_left.prodMk measurable_const : Measurable (fun z : X ↦ ((e,z),b)))).ennreal_ofReal
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [hparent b, lintegral_mul_const _ (hm b), mul_comm]
  · exact fun b _ ↦ (hm b).mul_const _

noncomputable def encodeCoupledRight (q : X → ℝ) (hq : Measurable q)
    (hq01 : ∀ x, q x ∈ Set.Icc 0 1) (h : CoupledTraceState X) : PhysicalProfile μ :=
  encodeTraceProfile μ q hq hq01 h.1 h.2.2

noncomputable def encodeCoupledLeft (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (h : CoupledTraceState X) : PhysicalProfile μ :=
  encodeTraceProfile μ p hp hp01 h.1 h.2.1

omit [IsOpenPosMeasure μ] in
theorem measurable_encodeCoupledRight (q : X → ℝ) (hq : Measurable q)
    (hq01 : ∀ x, q x ∈ Set.Icc 0 1) : Measurable (encodeCoupledRight μ q hq hq01) := by
  apply measurable_sigma_of_fibers
  intro n
  exact (measurable_encodeTraceProfile μ q hq hq01 n).comp measurable_snd

omit [IsOpenPosMeasure μ] in
theorem measurable_encodeCoupledLeft (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) : Measurable (encodeCoupledLeft μ p hp hp01) := by
  apply measurable_sigma_of_fibers
  intro n
  exact (measurable_encodeTraceProfile μ p hp hp01 n).comp measurable_fst

omit [BorelSpace X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem lintegral_step_afterEvent (K : Kernel (PhysicalProfile μ × EventSpec X) (PhysicalProfile μ))
    [IsMarkovKernel K] (m : PhysicalProfile μ) {F : PhysicalProfile μ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂(K ∘ₖ Kernel.id.prod (Kernel.const _ ν)) m) = ∫⁻ e, ∫⁻ y, F y ∂K (m,e) ∂ν := by
  have hk : Measurable (fun me ↦ ∫⁻ y, F y ∂K me) := hF.lintegral_kernel
  rw [Kernel.lintegral_comp _ _ _ hF, Kernel.lintegral_id_prod hk _ _, Kernel.const_apply]

omit [BorelSpace X] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
private theorem lintegral_coupledTraceStep_fiber (E : Set (EventSpec X)) (p q : X → ℝ)
    (n : ℕ) (h : CoupledTrace X n) {F : CoupledTraceState X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k ∂coupledTraceStep μ ν E p q ⟨n,h⟩) =
      ∫⁻ k, F ⟨n+1,k⟩ ∂coupledTraceFiberStep μ ν E p q n h := by
  have hm : Measurable (Sigma.mk (n+1) : CoupledTrace X (n+1) → CoupledTraceState X) := by
    rw [measurable_iff_le_map]
    exact iInf_le _ (n+1)
  exact Kernel.lintegral_map _ hm _ hF

theorem lintegral_coupledTraceStep_encodeRight (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (h : CoupledTraceState X) {F : PhysicalProfile μ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F (encodeCoupledRight μ q hq hq01 k) ∂coupledTraceStep μ ν E p q h) =
      ∫⁻ y, F y ∂physicalStep μ ν (encodeCoupledRight μ q hq hq01 h) := by
  obtain ⟨n,h⟩ := h
  have hm : Measurable (fun k : CoupledTraceState X ↦ F (encodeCoupledRight μ q hq hq01 k)) :=
    hF.comp (measurable_encodeCoupledRight μ q hq hq01)
  rw [lintegral_coupledTraceStep_fiber μ ν E p q n h hm]
  change (∫⁻ k, F (encodeTraceProfile μ q hq hq01 (n+1) k.2)
      ∂coupledTraceFiberStep μ ν E p q n h) =
    ∫⁻ y, F y ∂physicalStep μ ν (encodeTraceProfile μ q hq hq01 n h.2)
  have hfm : Measurable (fun k : Trace X (n+1) ↦ F (encodeTraceProfile μ q hq hq01 (n+1) k)) :=
    hF.comp (measurable_encodeTraceProfile μ q hq hq01 (n+1))
  rw [lintegral_coupledTraceFiberStep_right μ ν E hE p q hp hq hp01 hq01 n h hfm,
    physicalStep, lintegral_step_afterEvent μ ν _ _ hF]
  apply lintegral_congr
  intro e
  change _ = ∫⁻ y, F y ∂physicalEventStep μ
    (physicalProfileOfDensity μ (traceProfile q n h.2) (measurable_traceProfile_fixed q hq n h.2)
      (traceProfile_mem q hq01 n h.2),e)
  rw [lintegral_physicalEventStep_ofDensity μ _ _ _ e hF]
  simp_rw [encodeTraceProfile_snoc]
  rfl

omit [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
theorem encodeTraceProfile_suppress_hold (E : Set (EventSpec X)) (p : X → ℝ)
    (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (n : ℕ) (h : Trace X n) (e : EventSpec X) (he : e ∉ E) (b : Bool) :
    encodeTraceProfile μ p hp hp01 (n+1) (Fin.snoc h (suppressEvent E e,b)) =
      encodeTraceProfile μ p hp hp01 n h := by
  apply Subtype.ext
  have hfun : traceProfile p (n+1) (Fin.snoc h (suppressEvent E e,b)) = traceProfile p n h := by
    funext x
    simp only [traceProfile, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]
    rw [update_suppressEvent]
    simp [scheduledLeftUpdate, eventRetentionFlag, he]
  change profileJointMeasure μ (traceProfile p (n+1) (Fin.snoc h (suppressEvent E e,b))) =
    profileJointMeasure μ (traceProfile p n h)
  rw [hfun]

theorem lintegral_coupledTraceStep_encodeLeft (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (h : CoupledTraceState X) {F : PhysicalProfile μ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F (encodeCoupledLeft μ p hp hp01 k) ∂coupledTraceStep μ ν E p q h) =
      ∫⁻ y, F y ∂physicalSuppressedStep μ ν E hE (encodeCoupledLeft μ p hp hp01 h) := by
  classical
  obtain ⟨n,h⟩ := h
  have hm : Measurable (fun k : CoupledTraceState X ↦ F (encodeCoupledLeft μ p hp hp01 k)) :=
    hF.comp (measurable_encodeCoupledLeft μ p hp hp01)
  rw [lintegral_coupledTraceStep_fiber μ ν E p q n h hm]
  change (∫⁻ k, F (encodeTraceProfile μ p hp hp01 (n+1) k.1)
      ∂coupledTraceFiberStep μ ν E p q n h) =
    ∫⁻ y, F y ∂physicalSuppressedStep μ ν E hE (encodeTraceProfile μ p hp hp01 n h.1)
  have hfm : Measurable (fun k : Trace X (n+1) ↦ F (encodeTraceProfile μ p hp hp01 (n+1) k)) :=
    hF.comp (measurable_encodeTraceProfile μ p hp hp01 (n+1))
  rw [lintegral_coupledTraceFiberStep_left μ ν E hE p q hp hq hp01 hq01 n h hfm,
    physicalSuppressedStep, lintegral_step_afterEvent μ ν _ _ hF]
  apply lintegral_congr
  intro e
  rw [physicalSuppressedEventStep, Kernel.piecewise_apply]
  by_cases he : e ∈ E
  · rw [ite_eq_left (show (encodeTraceProfile μ p hp hp01 n h.1,e) ∈ Prod.snd ⁻¹' E from he)]
    simp only [show suppressEvent E e = e by simp [suppressEvent, he], encodeTraceProfile_snoc]
    change _ = ∫⁻ y, F y ∂physicalEventStep μ
      (physicalProfileOfDensity μ (traceProfile p n h.1) (measurable_traceProfile_fixed p hp n h.1)
        (traceProfile_mem p hp01 n h.1),e)
    rw [lintegral_physicalEventStep_ofDensity μ _ _ _ e hF]
    simp only [traceAlleleMass, parentAlleleMass, encodeTraceProfile]
  · rw [ite_eq_right (show (encodeTraceProfile μ p hp hp01 n h.1,e) ∉ Prod.snd ⁻¹' E from he),
      Kernel.deterministic_apply, lintegral_dirac' _ hF]
    simp_rw [encodeTraceProfile_suppress_hold μ E p hp hp01 n h.1 e he]
    calc
      _ = ∫⁻ _z, F (encodeTraceProfile μ p hp hp01 n h.1) ∂parentKernel μ e := by
        apply lintegral_congr
        intro z
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by
          have h0 := traceProfile_mem p hp01 n h.1 z
          cases i
          · exact sub_nonneg.mpr h0.2
          · exact h0.1)]
        simp [traceAlleleMass]
      _ = _ := by simp

private theorem lintegral_poissonized_projection
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (K : Kernel S S) (H : Kernel T T) [IsMarkovKernel K] [IsMarkovKernel H]
    {φ : S → T} (hφ : Measurable φ)
    (h : ∀ (x : S) (F : T → ℝ≥0∞), Measurable F →
      (∫⁻ y, F (φ y) ∂K x) = ∫⁻ y, F y ∂H (φ x))
    (x : S) (t : ℝ≥0) {F : T → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F (φ y) ∂poissonizedKernel K t x) =
      ∫⁻ y, F y ∂poissonizedKernel H t (φ x) := by
  have hFc : Measurable (fun y ↦ F (φ y)) := hF.comp hφ
  have hpow (n : ℕ) (x : S) :
      (∫⁻ y, F (φ y) ∂(K ^ n) x) = ∫⁻ y, F y ∂(H ^ n) (φ x) := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, pow_zero]
      change (∫⁻ y, F (φ y) ∂Kernel.id x) = ∫⁻ y, F y ∂Kernel.id (φ x)
      rw [Kernel.lintegral_id' hFc _, Kernel.lintegral_id' hF _]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (∫⁻ y, F (φ y) ∂((K ^ n) ∘ₖ K) x) = ∫⁻ y, F y ∂((H ^ n) ∘ₖ H) (φ x)
      rw [Kernel.lintegral_comp _ _ _ hFc, Kernel.lintegral_comp _ _ _ hF]
      calc
        _ = ∫⁻ y, (∫⁻ z, F z ∂(H ^ n) (φ y)) ∂K x := lintegral_congr ih
        _ = _ := h x _ hF.lintegral_kernel
  rw [poissonizedKernel_apply, poissonizedKernel_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) hFc.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable]
  exact lintegral_congr fun n ↦ hpow n x

private theorem coupledTraceClockLaw_eval_zero {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)
    (x : S) {r : ℝ≥0} (hr : 0 < r) :
    (P.exponentialClockPathLaw x r).map (fun ω ↦ ω 0) = Measure.dirac x := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  unfold DiscreteProcess.exponentialClockPathLaw
  rw [Measure.map_map (measurable_pi_apply _) measurable_exponentialClockPath]
  have hmap :
      ((P.pathLaw x).prod (exponentialClock (r : ℝ))).map
          ((fun ω : ℝ≥0 → S ↦ ω 0) ∘ exponentialClockPath) =
        ((P.pathLaw x).prod (exponentialClock (r : ℝ))).map
          ((fun ω : ℕ → S ↦ ω 0) ∘ Prod.fst) := by
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_zero hr)]
      with q h
    simp [exponentialClockPath, clockedEval, h]
  rw [hmap, ← Measure.map_map (measurable_pi_apply _) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, P.map_eval_zero]

private theorem coupledTraceClockLaw_map_eval {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)
    (x : S) {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    (P.exponentialClockPathLaw x r).map (fun ω ↦ ω t) = poissonizedKernel P.step (r*t) x := by
  have h := P.exponentialClockPathLaw_transition x hr 0 t (B := Set.univ) (by exact MeasurableSet.univ)
  simpa only [Measure.restrict_univ, zero_add, coupledTraceClockLaw_eval_zero P x hr,
    Measure.dirac_bind (Kernel.measurable _)] using h

theorem coupledTraceClockLaw_encodeRight (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r t : ℝ≥0) (hr : 0 < r) :
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    L.map (fun ω ↦ encodeCoupledRight μ q hq hq01 (ω t)) =
      physicalTransition μ ν r t (physicalProfileOfDensity μ q hq hq01) := by
  intro L
  let P := coupledTraceProcess μ ν E hE p q hp hq hp01 hq01
  let _ : IsMarkovKernel P.step := P.isMarkov
  let x := emptyCoupledTrace X
  let φ := encodeCoupledRight μ q hq hq01
  have hφ : Measurable φ := measurable_encodeCoupledRight μ q hq hq01
  change L.map (φ ∘ fun ω ↦ ω t) = physicalTransition μ ν r t (φ x)
  rw [← Measure.map_map hφ (measurable_pi_apply t)]
  change ((P.exponentialClockPathLaw x r).map (fun ω ↦ ω t)).map φ = _
  rw [coupledTraceClockLaw_map_eval P x hr t]
  ext A hA
  let F : PhysicalProfile μ → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hh := lintegral_poissonized_projection P.step (physicalStep μ ν) hφ
    (fun s f hf ↦ lintegral_coupledTraceStep_encodeRight μ ν E hE p q hp hq hp01 hq01 s hf)
    x (r*t) hF
  rw [← lintegral_map hF hφ] at hh
  simpa only [F, lintegral_indicator_const hA, one_mul, physicalTransition] using hh

theorem coupledTraceClockLaw_encodeLeft [Nonempty (EventSpec X)]
    (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r t : ℝ≥0) (hr : 0 < r) :
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    let Q := retainedPhysicalEventMeasure ν E
    L.map (fun ω ↦ encodeCoupledLeft μ p hp hp01 (ω t)) =
      physicalTransition μ (Q.normalize : Measure (EventSpec X)) (r*Q.mass) t
        (physicalProfileOfDensity μ p hp hp01) := by
  intro L Q
  let P := coupledTraceProcess μ ν E hE p q hp hq hp01 hq01
  let _ : IsMarkovKernel P.step := P.isMarkov
  let x := emptyCoupledTrace X
  let φ := encodeCoupledLeft μ p hp hp01
  have hφ : Measurable φ := measurable_encodeCoupledLeft μ p hp hp01
  change L.map (φ ∘ fun ω ↦ ω t) =
    physicalTransition μ (Q.normalize : Measure (EventSpec X)) (r*Q.mass) t (φ x)
  rw [← physicalSuppressedStep_poissonized μ ν E hE r t,
    ← Measure.map_map hφ (measurable_pi_apply t)]
  change ((P.exponentialClockPathLaw x r).map (fun ω ↦ ω t)).map φ = _
  rw [coupledTraceClockLaw_map_eval P x hr t]
  ext A hA
  let F : PhysicalProfile μ → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hh := lintegral_poissonized_projection P.step (physicalSuppressedStep μ ν E hE) hφ
    (fun s f hf ↦ lintegral_coupledTraceStep_encodeLeft μ ν E hE p q hp hq hp01 hq01 s hf)
    x (r*t) hF
  rw [← lintegral_map hF hφ] at hh
  simpa only [F, lintegral_indicator_const hA, one_mul] using hh

private theorem map_poissonized_comp_projection
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (K : Kernel S S) (H : Kernel T T) [IsMarkovKernel K] [IsMarkovKernel H]
    {φ : S → T} (hφ : Measurable φ)
    (h : ∀ (x : S) (F : T → ℝ≥0∞), Measurable F →
      (∫⁻ y, F (φ y) ∂K x) = ∫⁻ y, F y ∂H (φ x))
    (m : Measure S) (t : ℝ≥0) :
    (poissonizedKernel K t ∘ₘ m).map φ = poissonizedKernel H t ∘ₘ m.map φ := by
  ext A hA
  rw [Measure.map_apply hφ hA, Measure.bind_apply (hφ hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hA) hφ]
  apply lintegral_congr
  intro x
  let F : T → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hg : (fun y ↦ F (φ y)) = (φ ⁻¹' A).indicator (fun _ ↦ 1) := by
    funext y
    by_cases hy : φ y ∈ A <;> simp [F, hy]
  have he := lintegral_poissonized_projection K H hφ h x t hF
  change (∫⁻ y, F (φ y) ∂poissonizedKernel K t x) = _ at he
  rw [hg, lintegral_indicator_const (hφ hA), one_mul] at he
  simpa only [F, lintegral_indicator_const hA, one_mul] using he

private theorem clockLaw_projection_transition
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (P : DiscreteProcess S) (x : S) (H : Kernel T T) [IsMarkovKernel H]
    {φ : S → T} (hφ : Measurable φ)
    (h : ∀ (x : S) (F : T → ℝ≥0∞), Measurable F →
      (∫⁻ y, F (φ y) ∂P.step x) = ∫⁻ y, F y ∂H (φ x))
    {r : ℝ≥0} (hr : 0 < r) (s t : ℝ≥0)
    {B : Set (ℝ≥0 → T)} (hB : MeasurableSet[kernelPathPast s] B) :
    let M := (P.exponentialClockPathLaw x r).map (fun ω u ↦ φ (ω u))
    (M.restrict B).map (fun ω ↦ ω (s+t)) =
      poissonizedKernel H (r*t) ∘ₘ (M.restrict B).map (fun ω ↦ ω s) := by
  let proj : (ℝ≥0 → S) → (ℝ≥0 → T) := fun ω u ↦ φ (ω u)
  let L := P.exponentialClockPathLaw x r
  let _ : IsMarkovKernel P.step := P.isMarkov
  have hm : Measurable proj := Measurable.of_eval fun u ↦ hφ.comp (measurable_pi_apply u)
  have hmp : Measurable[kernelPathPast (S := S) s, kernelPathPast (S := T) s] proj := by
    apply Measurable.of_comap_le
    conv_lhs => unfold kernelPathPast
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro u
    rw [MeasurableSpace.comap_comp]
    exact (hφ.comp (measurable_eval_kernelPathPast (S := S) u.2)).comap_le
  let B' := proj ⁻¹' B
  have hB' : MeasurableSet[kernelPathPast (S := S) s] B' := hmp hB
  have hBm : MeasurableSet B := kernelPathPast_le (S := T) s B hB
  have he (u : ℝ≥0) :
      ((L.map proj).restrict B).map (fun ω ↦ ω u) = ((L.restrict B').map (fun ω ↦ ω u)).map φ := by
    rw [Measure.restrict_map_of_aemeasurable hm.aemeasurable hBm,
      Measure.map_map (measurable_pi_apply u) hm, Measure.map_map hφ (measurable_pi_apply u)]
    rfl
  change ((L.map proj).restrict B).map (fun ω ↦ ω (s+t)) =
    poissonizedKernel H (r*t) ∘ₘ ((L.map proj).restrict B).map (fun ω ↦ ω s)
  rw [he, he, P.exponentialClockPathLaw_transition x hr s t hB']
  apply map_poissonized_comp_projection P.step H hφ h

theorem coupledTraceClockLaw_encodeRight_transition (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r : ℝ≥0) (hr : 0 < r) (s t : ℝ≥0)
    {B : Set (ℝ≥0 → PhysicalProfile μ)} (hB : MeasurableSet[kernelPathPast s] B) :
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    let M := L.map (fun ω u ↦ encodeCoupledRight μ q hq hq01 (ω u))
    (M.restrict B).map (fun ω ↦ ω (s+t)) =
      physicalTransition μ ν r t ∘ₘ (M.restrict B).map (fun ω ↦ ω s) :=
  clockLaw_projection_transition (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01)
    (emptyCoupledTrace X) (physicalStep μ ν) (measurable_encodeCoupledRight μ q hq hq01)
    (fun x _ hf ↦ lintegral_coupledTraceStep_encodeRight μ ν E hE p q hp hq hp01 hq01 x hf)
    hr s t hB

theorem coupledTraceClockLaw_encodeLeft_transition [Nonempty (EventSpec X)]
    (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r : ℝ≥0) (hr : 0 < r) (s t : ℝ≥0)
    {B : Set (ℝ≥0 → PhysicalProfile μ)} (hB : MeasurableSet[kernelPathPast s] B) :
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    let M := L.map (fun ω u ↦ encodeCoupledLeft μ p hp hp01 (ω u))
    let Q := retainedPhysicalEventMeasure ν E
    (M.restrict B).map (fun ω ↦ ω (s+t)) =
      physicalTransition μ (Q.normalize : Measure (EventSpec X)) (r*Q.mass) t ∘ₘ
        (M.restrict B).map (fun ω ↦ ω s) := by
  have h := clockLaw_projection_transition (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01)
    (emptyCoupledTrace X) (physicalSuppressedStep μ ν E hE) (measurable_encodeCoupledLeft μ p hp hp01)
    (fun x _ hf ↦ lintegral_coupledTraceStep_encodeLeft μ ν E hE p q hp hq hp01 hq01 x hf)
    hr s t hB
  simp only at h ⊢
  rwa [physicalSuppressedStep_poissonized μ ν E hE r t] at h

private theorem physicalTestedMartingale_of_transition
    (r : ℝ≥0) (hr : 0 < r) (M : Measure (ℝ≥0 → PhysicalProfile μ)) [IsProbabilityMeasure M]
    (h : ∀ (s t : ℝ≥0) (B : Set (ℝ≥0 → PhysicalProfile μ)), MeasurableSet[kernelPathPast s] B →
      (M.restrict B).map (fun ω ↦ ω (s+t)) =
        physicalTransition μ ν r t ∘ₘ (M.restrict B).map (fun ω ↦ ω s)) :
    PhysicalTestedMartingale μ ν r M := by
  let project := physicalIntensityPath (S := PhysicalProfile μ) r
  have hp : Measurable project := Measurable.of_eval fun u ↦ measurable_pi_apply (u/r)
  let M' := M.map project
  let _ : IsProbabilityMeasure M' := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  change BoundedTestedMartingale (physicalStep μ ν) M'
  apply boundedTestedMartingale_of_poissonized_transition
  intro s t B hB
  let C := project ⁻¹' B
  have hpm : Measurable[kernelPathPast (S := PhysicalProfile μ) (s/r), kernelPathPast (S := PhysicalProfile μ) s]
      project := by
    apply Measurable.of_comap_le
    conv_lhs => unfold kernelPathPast
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro u
    rw [MeasurableSpace.comap_comp]
    exact (measurable_eval_kernelPathPast (S := PhysicalProfile μ)
      (div_le_div_of_nonneg_right u.2 (zero_le : 0 ≤ r))).comap_le
  have hC := hpm hB
  have hBm := kernelPathPast_le (S := PhysicalProfile μ) s B hB
  have he (u : ℝ≥0) : (M'.restrict B).map (fun ω ↦ ω u) =
      (M.restrict C).map (fun ω ↦ ω (u/r)) := by
    unfold M'
    rw [Measure.restrict_map_of_aemeasurable hp.aemeasurable hBm,
      Measure.map_map (measurable_pi_apply u) hp]
    rfl
  rw [he, he, add_div, h (s/r) (t/r) C hC]
  have hrt : r * (t/r) = t := by rw [mul_comm r, div_mul_cancel₀ _ hr.ne']
  simp only [physicalTransition, hrt]

theorem coupledTraceClockLaw_encodeRight_path (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r : ℝ≥0) (hr : 0 < r) :
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    L.map (fun ω u ↦ encodeCoupledRight μ q hq hq01 (ω u)) =
      physicalCoordinateLaw μ ν (physicalProfileOfDensity μ q hq hq01) r := by
  intro L
  let f := fun (ω : ℝ≥0 → CoupledTraceState X) u ↦ encodeCoupledRight μ q hq hq01 (ω u)
  let M := L.map f
  let P := physicalProfileOfDensity μ q hq hq01
  have hm : Measurable f := Measurable.of_eval fun u ↦
    (measurable_encodeCoupledRight μ q hq hq01).comp (measurable_pi_apply u)
  let _ : IsProbabilityMeasure L := exists_coupledTraceClockLaw μ ν E hE p q hp hq hp01 hq01 r hr
  let _ : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let _ := isProbabilityMeasure_physicalCoordinateLaw μ ν P hr
  have hM : PhysicalTestedMartingale μ ν r M :=
    physicalTestedMartingale_of_transition μ ν r hr M
      (fun s t _ hB ↦ coupledTraceClockLaw_encodeRight_transition μ ν E hE p q hp hq hp01 hq01 r hr s t hB)
  apply physicalTestedMartingale_unique μ ν hr M _ hM
    (physicalCoordinateLaw_testedMartingale μ ν P hr)
  rw [physicalCoordinateLaw_initial μ ν P hr]
  change (L.map f).map (fun ω ↦ ω 0) = _
  rw [Measure.map_map (measurable_pi_apply 0) hm]
  change L.map (fun ω ↦ encodeCoupledRight μ q hq hq01 (ω 0)) = _
  rw [coupledTraceClockLaw_encodeRight μ ν E hE p q hp hq hp01 hq01 r 0 hr,
    physicalTransition_zero, Kernel.id_apply]

theorem coupledTraceClockLaw_encodeLeft_path [Nonempty (EventSpec X)]
    (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r : ℝ≥0) (hr : 0 < r) :
    let Q := retainedPhysicalEventMeasure ν E
    0 < Q.mass →
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    L.map (fun ω u ↦ encodeCoupledLeft μ p hp hp01 (ω u)) =
      physicalCoordinateLaw μ (Q.normalize : Measure (EventSpec X))
        (physicalProfileOfDensity μ p hp hp01) (r*Q.mass) := by
  intro Q hQ L
  let f := fun (ω : ℝ≥0 → CoupledTraceState X) u ↦ encodeCoupledLeft μ p hp hp01 (ω u)
  let M := L.map f
  let P := physicalProfileOfDensity μ p hp hp01
  let v := (Q.normalize : Measure (EventSpec X))
  have hrate : 0 < r*Q.mass := mul_pos hr hQ
  have hm : Measurable f := Measurable.of_eval fun u ↦
    (measurable_encodeCoupledLeft μ p hp hp01).comp (measurable_pi_apply u)
  let _ : IsProbabilityMeasure L := exists_coupledTraceClockLaw μ ν E hE p q hp hq hp01 hq01 r hr
  let _ : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let _ := isProbabilityMeasure_physicalCoordinateLaw μ v P hrate
  have hM : PhysicalTestedMartingale μ v (r*Q.mass) M :=
    physicalTestedMartingale_of_transition μ v _ hrate M
      (fun s t _ hB ↦ coupledTraceClockLaw_encodeLeft_transition μ ν E hE p q hp hq hp01 hq01 r hr s t hB)
  apply physicalTestedMartingale_unique μ v hrate M _ hM
    (physicalCoordinateLaw_testedMartingale μ v P hrate)
  rw [physicalCoordinateLaw_initial μ v P hrate]
  change (L.map f).map (fun ω ↦ ω 0) = _
  rw [Measure.map_map (measurable_pi_apply 0) hm]
  change L.map (fun ω ↦ encodeCoupledLeft μ p hp hp01 (ω 0)) = _
  rw [coupledTraceClockLaw_encodeLeft μ ν E hE p q hp hq hp01 hq01 r 0 hr,
    physicalTransition_zero, Kernel.id_apply]

end Rhone.Probability.SpatialLambda
