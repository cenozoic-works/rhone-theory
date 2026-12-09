/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumForwardPath
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCoupledClock
public import Rhone.MarkovChain.JumpProcesses.ExponentialPathExistence
public import Rhone.MarkovChain.SamplingLaws.PoissonKernelDynkin

/-! # A common marked-clock realization of two spatial forward traces -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open Rhone.Coalescent.IntervalProcess (measurable_sigma_of_fibers)
open scoped NNReal ENNReal BigOperators

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

def coupledAlleleMass (a b : ℝ) : Bool × Bool → ℝ
  | (true, true) => min a b
  | (true, false) => (a - b)⁺
  | (false, true) => (b - a)⁺
  | (false, false) => 1 - max a b

theorem coupledAlleleMass_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (ij : Bool × Bool) : 0 ≤ coupledAlleleMass a b ij := by
  obtain ⟨i,j⟩ := ij
  cases i <;> cases j
  · exact sub_nonneg.mpr (max_le ha.2 hb.2)
  · exact posPart_nonneg _
  · exact posPart_nonneg _
  · exact le_min ha.1 hb.1

theorem coupledAlleleMass_sum (a b : ℝ) : ∑ ij : Bool × Bool, coupledAlleleMass a b ij = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, coupledAlleleMass]
  have h := coupledAlleleExpectation_marginal_left a b (fun _ ↦ 1)
  unfold coupledAlleleExpectation at h
  simp only [mul_one] at h
  linarith

theorem coupledAlleleMass_marginals (a b : ℝ) :
    (∀ i : Bool, ∑ j : Bool, coupledAlleleMass a b (i, j) = if i then a else 1 - a) ∧
      ∀ j : Bool, ∑ i : Bool, coupledAlleleMass a b (i, j) = if j then b else 1 - b := by
  constructor
  · intro i
    have h := coupledAlleleExpectation_marginal_left a b (fun j ↦ if j = i then 1 else 0)
    cases i <;> simpa [coupledAlleleExpectation, coupledAlleleMass, Fintype.sum_bool,
      add_comm] using h
  · intro j
    have h := coupledAlleleExpectation_marginal_right a b (fun i ↦ if i = j then 1 else 0)
    cases j <;> simpa [coupledAlleleExpectation, coupledAlleleMass, Fintype.sum_bool,
      add_comm] using h

noncomputable def suppressEvent (E : Set (EventSpec X)) (e : EventSpec X) : EventSpec X := by
  classical
  exact if e ∈ E then e else (e.1, e.2.1, ⟨0, le_rfl, zero_le_one⟩)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_suppressEvent (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    Measurable (suppressEvent E) := by
  classical
  exact Measurable.ite hE measurable_id
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem update_suppressEvent (E : Set (EventSpec X)) (p : X → ℝ) (e : EventSpec X) (b : Bool) :
    update p (suppressEvent E e) b = scheduledLeftUpdate (eventRetentionFlag E e) p b := by
  classical
  by_cases he : e ∈ E
  · simp [suppressEvent, he, scheduledLeftUpdate, eventRetentionFlag]
  · simp only [suppressEvent, he, ite_false, scheduledLeftUpdate, eventRetentionFlag,
      decide_false, Bool.false_eq_true]
    funext x
    have hx : hit (e.1, e.2.1, ⟨0, le_rfl, zero_le_one⟩) x = 0 := by
      simp [hit]
    simp [update,hx]

abbrev CoupledTrace (X : Type*) (n : ℕ) := Trace X n × Trace X n
abbrev CoupledTraceState (X : Type*) := Σ n : ℕ, CoupledTrace X n

noncomputable def coupledTraceAlleleMass (p q : X → ℝ) (n : ℕ)
    (hs : CoupledTrace X n × (EventSpec X × X)) (ij : Bool × Bool) : ℝ :=
  coupledAlleleMass (traceProfile p n hs.1.1 hs.2.2) (traceProfile q n hs.1.2 hs.2.2) ij

theorem measurable_coupledTraceAlleleMass (p q : X → ℝ) (hp : Measurable p)
    (hq : Measurable q) (n : ℕ) :
    Measurable (Function.uncurry (coupledTraceAlleleMass p q n)) := by
  apply measurable_from_prod_countable_left
  intro ij
  have h₁ : Measurable (fun hs : CoupledTrace X n × (EventSpec X × X) ↦
      traceProfile p n hs.1.1 hs.2.2) :=
    (measurable_traceProfile p hp n).comp (measurable_fst.fst.prodMk measurable_snd.snd)
  have h₂ : Measurable (fun hs : CoupledTrace X n × (EventSpec X × X) ↦
      traceProfile q n hs.1.2 hs.2.2) :=
    (measurable_traceProfile q hq n).comp (measurable_fst.snd.prodMk measurable_snd.snd)
  obtain ⟨i,j⟩ := ij
  cases i <;> cases j
  · exact measurable_const.sub (h₁.max h₂)
  · exact (h₂.sub h₁).max measurable_const
  · exact (h₁.sub h₂).max measurable_const
  · exact h₁.min h₂

noncomputable def coupledTraceFiberStep (E : Set (EventSpec X)) (p q : X → ℝ)
    (n : ℕ) : Kernel (CoupledTrace X n) (CoupledTrace X (n+1)) :=
  (Kernel.id.prod ((Kernel.const (CoupledTrace X n) (proposal μ ν)).compProd
      (finiteOutcomeKernel (coupledTraceAlleleMass p q n)))).map
    (fun z ↦ (Fin.snoc z.1.1 (suppressEvent E z.2.1.1, z.2.2.1),
      Fin.snoc z.1.2 (z.2.1.1, z.2.2.2)))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_coupledAppend (E : Set (EventSpec X)) (hE : MeasurableSet E) (n : ℕ) :
    Measurable (fun z : CoupledTrace X n × ((EventSpec X × X) × (Bool × Bool)) ↦
      ((Fin.snoc z.1.1 (suppressEvent E z.2.1.1, z.2.2.1),
        Fin.snoc z.1.2 (z.2.1.1, z.2.2.2)) : CoupledTrace X (n+1))) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact ((measurable_suppressEvent E hE).comp measurable_snd.fst.fst).prodMk measurable_snd.snd.fst
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.fst
  · apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_snd.fst.fst.prodMk measurable_snd.snd.snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.snd

theorem coupledTraceFiberStep_isMarkov (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1) (n : ℕ) :
    IsMarkovKernel (coupledTraceFiberStep μ ν E p q n) := by
  let _ := finiteOutcomeKernel_isMarkov (coupledTraceAlleleMass p q n)
    (measurable_coupledTraceAlleleMass p q hp hq n)
    (fun hs ij ↦ coupledAlleleMass_nonneg (traceProfile_mem p hp01 n hs.1.1 hs.2.2)
      (traceProfile_mem q hq01 n hs.1.2 hs.2.2) ij)
    (fun _ ↦ coupledAlleleMass_sum _ _)
  unfold coupledTraceFiberStep
  apply Kernel.IsMarkovKernel.map
  exact measurable_coupledAppend E hE n

noncomputable def coupledTraceStep (E : Set (EventSpec X)) (p q : X → ℝ) :
    Kernel (CoupledTraceState X) (CoupledTraceState X) where
  toFun h := ((coupledTraceFiberStep μ ν E p q h.1).map (Sigma.mk (h.1 + 1))) h.2
  measurable' := by
    apply measurable_sigma_of_fibers
    intro n
    exact Kernel.measurable ((coupledTraceFiberStep μ ν E p q n).map (Sigma.mk (n + 1)))

theorem coupledTraceStep_isMarkov (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1) :
    IsMarkovKernel (coupledTraceStep μ ν E p q) := by
  constructor
  rintro ⟨n, h⟩
  let _ := coupledTraceFiberStep_isMarkov μ ν E hE p q hp hq hp01 hq01 n
  have hm : Measurable (Sigma.mk (n + 1) : CoupledTrace X (n+1) → CoupledTraceState X) := by
    rw [measurable_iff_le_map]
    exact iInf_le _ (n + 1)
  let _ := Kernel.IsMarkovKernel.map (κ := coupledTraceFiberStep μ ν E p q n) hm
  change IsProbabilityMeasure (((coupledTraceFiberStep μ ν E p q n).map (Sigma.mk (n + 1))) h)
  infer_instance

noncomputable def coupledTraceProcess (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1) :
    DiscreteProcess (CoupledTraceState X) where
  step := coupledTraceStep μ ν E p q
  isMarkov := coupledTraceStep_isMarkov μ ν E hE p q hp hq hp01 hq01

def emptyCoupledTrace (X : Type*) [PseudoMetricSpace X] : CoupledTraceState X :=
  ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

theorem exists_coupledTraceClockLaw (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1) (r : ℝ≥0) (hr : 0 < r) :
    IsProbabilityMeasure ((coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r) :=
  (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).isProbabilityMeasure_exponentialClockPathLaw
    (emptyCoupledTrace X) hr

theorem coupledTraceClockLaw_transition (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (r : ℝ≥0) (hr : 0 < r) (s t : ℝ≥0)
    {B : Set (ℝ≥0 → CoupledTraceState X)} (hB : MeasurableSet[kernelPathPast s] B) :
    let L := (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    (L.restrict B).map (fun ω ↦ ω (s + t)) =
      poissonizedKernel (coupledTraceStep μ ν E p q) (r * t) ∘ₘ
        (L.restrict B).map (fun ω ↦ ω s) :=
  (coupledTraceProcess μ ν E hE p q hp hq hp01 hq01).exponentialClockPathLaw_transition
    (emptyCoupledTrace X) hr s t hB

theorem lintegral_coupledTraceFiberStep (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (n : ℕ) (h : CoupledTrace X n) {F : CoupledTrace X (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k ∂coupledTraceFiberStep μ ν E p q n h) =
      ∫⁻ e, ∫⁻ z, ∑ ij : Bool × Bool, ENNReal.ofReal (coupledTraceAlleleMass p q n (h,(e,z)) ij) *
        F (Fin.snoc h.1 (suppressEvent E e, ij.1), Fin.snoc h.2 (e, ij.2))
        ∂parentKernel μ e ∂ν := by
  let η : Kernel (CoupledTrace X n × (EventSpec X × X)) (Bool × Bool) :=
    finiteOutcomeKernel (coupledTraceAlleleMass p q n)
  let _ : IsMarkovKernel η := finiteOutcomeKernel_isMarkov _ (measurable_coupledTraceAlleleMass p q hp hq n)
    (fun hs ij ↦ coupledAlleleMass_nonneg (traceProfile_mem p hp01 n hs.1.1 hs.2.2)
      (traceProfile_mem q hq01 n hs.1.2 hs.2.2) ij)
    (fun _ ↦ coupledAlleleMass_sum _ _)
  let app : CoupledTrace X n × ((EventSpec X × X) × (Bool × Bool)) → CoupledTrace X (n+1) :=
    fun z ↦ (Fin.snoc z.1.1 (suppressEvent E z.2.1.1, z.2.2.1),
      Fin.snoc z.1.2 (z.2.1.1, z.2.2.2))
  have happ : Measurable app := measurable_coupledAppend E hE n
  let g : (EventSpec X × X) × (Bool × Bool) → ℝ≥0∞ := fun eb ↦ F (app (h,eb))
  have hg : Measurable g := (hF.comp happ).comp measurable_prodMk_left
  have hmg := hg.lintegral_kernel_prod_right'' (η := η) (a := h)
  change (∫⁻ k, F k ∂((Kernel.id.prod
    ((Kernel.const (CoupledTrace X n) (proposal μ ν)).compProd η)).map app) h) = _
  have hfa : Measurable (fun k : CoupledTrace X n × ((EventSpec X × X) × (Bool × Bool)) ↦ F (app k)) :=
    hF.comp happ
  rw [Kernel.lintegral_map _ happ _ hF, Kernel.lintegral_id_prod hfa _ _]
  change (∫⁻ eb, g eb ∂((Kernel.const (CoupledTrace X n) (proposal μ ν)).compProd η) h) = _
  rw [Kernel.lintegral_compProd _ _ _ hg, Kernel.const_apply, proposal, Measure.lintegral_compProd hmg]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro z
  have hw : Measurable (fun ij : Bool × Bool ↦ g ((e,z), ij)) := hg.comp measurable_prodMk_left
  change (∫⁻ ij, g ((e,z), ij) ∂finiteOutcomeKernel (coupledTraceAlleleMass p q n) (h,(e,z))) = _
  rw [finiteOutcomeKernel, Kernel.lintegral_withDensity _
    (measurable_coupledTraceAlleleMass p q hp hq n).ennreal_ofReal _ hw,
    Kernel.const_apply, lintegral_count, tsum_fintype]

theorem lintegral_coupledTraceFiberStep_right (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (n : ℕ) (h : CoupledTrace X n) {F : Trace X (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k.2 ∂coupledTraceFiberStep μ ν E p q n h) =
      ∫⁻ e, ∫⁻ z, ∑ j : Bool, ENNReal.ofReal (traceAlleleMass q n (h.2,(e,z)) j) *
        F (Fin.snoc h.2 (e,j)) ∂parentKernel μ e ∂ν := by
  have hm : Measurable (fun k : CoupledTrace X (n+1) ↦ F k.2) := hF.comp measurable_snd
  rw [lintegral_coupledTraceFiberStep μ ν E hE p q hp hq hp01 hq01 n h hm]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro z
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ i : Bool, ENNReal.ofReal (coupledTraceAlleleMass p q n (h,(e,z)) (i,j)) *
    F (Fin.snoc h.2 (e,j))) = _
  unfold coupledTraceAlleleMass
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    coupledAlleleMass_nonneg (traceProfile_mem p hp01 n h.1 z)
      (traceProfile_mem q hq01 n h.2 z) (i,j))]
  rw [(coupledAlleleMass_marginals (traceProfile p n h.1 z) (traceProfile q n h.2 z)).2 j]
  rfl

theorem lintegral_coupledTraceFiberStep_left (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (n : ℕ) (h : CoupledTrace X n) {F : Trace X (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k.1 ∂coupledTraceFiberStep μ ν E p q n h) =
      ∫⁻ e, ∫⁻ z, ∑ i : Bool, ENNReal.ofReal (traceAlleleMass p n (h.1,(e,z)) i) *
        F (Fin.snoc h.1 (suppressEvent E e,i)) ∂parentKernel μ e ∂ν := by
  have hm : Measurable (fun k : CoupledTrace X (n+1) ↦ F k.1) := hF.comp measurable_fst
  rw [lintegral_coupledTraceFiberStep μ ν E hE p q hp hq hp01 hq01 n h hm]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro z
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Bool, ENNReal.ofReal (coupledTraceAlleleMass p q n (h,(e,z)) (i,j)) *
    F (Fin.snoc h.1 (suppressEvent E e,i))) = _
  unfold coupledTraceAlleleMass
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
    coupledAlleleMass_nonneg (traceProfile_mem p hp01 n h.1 z)
      (traceProfile_mem q hq01 n h.2 z) (i,j))]
  rw [(coupledAlleleMass_marginals (traceProfile p n h.1 z) (traceProfile q n h.2 z)).1 i]
  rfl

private theorem measurable_coupledTraceFiberObservable (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q) (n : ℕ) (h : CoupledTrace X n)
    {F : CoupledTrace X (n+1) → ℝ} (hF : Measurable F) :
    Measurable (fun ez : EventSpec X × X ↦
      ∑ ij : Bool × Bool, coupledTraceAlleleMass p q n (h,ez) ij *
        F (Fin.snoc h.1 (suppressEvent E ez.1, ij.1), Fin.snoc h.2 (ez.1, ij.2))) := by
  apply Finset.measurable_sum
  intro ij _
  apply Measurable.mul
  · exact (measurable_coupledTraceAlleleMass p q hp hq n).comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  · exact (hF.comp (measurable_coupledAppend E hE n)).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))

private theorem integral_nonneg_coupledTraceFiberStep (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (n : ℕ) (h : CoupledTrace X n) {F : CoupledTrace X (n+1) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ k, F k ∈ Set.Icc 0 C) :
    (∫ k, F k ∂coupledTraceFiberStep μ ν E p q n h) =
      ∫ e, ∫ z, ∑ ij : Bool × Bool, coupledTraceAlleleMass p q n (h,(e,z)) ij *
        F (Fin.snoc h.1 (suppressEvent E e, ij.1), Fin.snoc h.2 (e, ij.2))
        ∂parentKernel μ e ∂ν := by
  let Q := coupledTraceFiberStep μ ν E p q n h
  let _ := coupledTraceFiberStep_isMarkov μ ν E hE p q hp hq hp01 hq01 n
  let G : EventSpec X × X → ℝ := fun ez ↦
    ∑ ij : Bool × Bool, coupledTraceAlleleMass p q n (h,ez) ij *
      F (Fin.snoc h.1 (suppressEvent E ez.1, ij.1), Fin.snoc h.2 (ez.1, ij.2))
  have hm : Measurable G := measurable_coupledTraceFiberObservable E hE p q hp hq n h hF
  have hw (ez : EventSpec X × X) (ij : Bool × Bool) :
      0 ≤ coupledTraceAlleleMass p q n (h,ez) ij :=
    coupledAlleleMass_nonneg (traceProfile_mem p hp01 n h.1 ez.2)
      (traceProfile_mem q hq01 n h.2 ez.2) ij
  have hG (ez : EventSpec X × X) : G ez ∈ Set.Icc 0 C := by
    constructor
    · exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hw ez ij) (hC _).1
    · calc
        _ ≤ ∑ ij : Bool × Bool, coupledTraceAlleleMass p q n (h,ez) ij * C :=
          Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_left (hC _).2 (hw ez ij)
        _ = C := by
          rw [← Finset.sum_mul]
          unfold coupledTraceAlleleMass
          rw [coupledAlleleMass_sum, one_mul]
  have hmeas : Measurable (fun e ↦ ∫ z, G (e,z) ∂parentKernel μ e) :=
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := parentKernel μ)).measurable
  have hx (e : EventSpec X) : Integrable (fun z ↦ G (e,z)) (parentKernel μ e) :=
    Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ (Real.norm_of_nonneg (hG (e,z)).1).trans_le (hG (e,z)).2)
  have hnn (e : EventSpec X) : 0 ≤ ∫ z, G (e,z) ∂parentKernel μ e :=
    integral_nonneg fun z ↦ (hG (e,z)).1
  have hy : Integrable (fun e ↦ ∫ z, G (e,z) ∂parentKernel μ e) ν := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable C
    refine Filter.Eventually.of_forall fun e ↦ ?_
    rw [Real.norm_of_nonneg (hnn e)]
    simpa using integral_mono (hx e) (integrable_const C) (fun z ↦ (hG (e,z)).2)
  have hI : Integrable F Q := Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun k ↦ (Real.norm_of_nonneg (hC k).1).trans_le (hC k).2)
  change (∫ k, F k ∂Q) = ∫ e, ∫ z, G (e,z) ∂parentKernel μ e ∂ν
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun k ↦ (hC k).1)
    (integral_nonneg hnn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun k ↦ (hC k).1),
    ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall hnn),
    lintegral_coupledTraceFiberStep μ ν E hE p q hp hq hp01 hq01 n h hF.ennreal_ofReal]
  apply lintegral_congr
  intro e
  rw [ofReal_integral_eq_lintegral_ofReal (hx e) (Filter.Eventually.of_forall fun z ↦ (hG (e,z)).1)]
  apply lintegral_congr
  intro z
  unfold G
  rw [ENNReal.ofReal_sum_of_nonneg (fun ij _ ↦ mul_nonneg (hw (e,z) ij) (hC _).1)]
  exact Finset.sum_congr rfl fun ij _ ↦ (ENNReal.ofReal_mul (hw (e,z) ij)).symm

noncomputable def coupledTraceDistance (p q : X → ℝ) (h : CoupledTraceState X) : ℝ :=
  profileDiscrepancy μ (traceProfile p h.1 h.2.1) (traceProfile q h.1 h.2.2)

theorem measurable_coupledTraceDistance (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q) :
    Measurable (coupledTraceDistance μ p q) := by
  apply measurable_sigma_of_fibers
  intro n
  have h₁ := (measurable_traceProfile p hp n).comp (measurable_fst.fst.prodMk measurable_snd :
    Measurable (fun hx : CoupledTrace X n × X ↦ (hx.1.1,hx.2)))
  have h₂ := (measurable_traceProfile q hq n).comp (measurable_fst.snd.prodMk measurable_snd :
    Measurable (fun hx : CoupledTrace X n × X ↦ (hx.1.2,hx.2)))
  exact measurable_scheduledDiscrepancy μ [] (by simp) h₁ h₂

omit [IsOpenPosMeasure μ] in
theorem coupledTraceDistance_bounds (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1) (h : CoupledTraceState X) :
    coupledTraceDistance μ p q h ∈ Set.Icc 0 (μ Set.univ).toReal := by
  let a := traceProfile p h.1 h.2.1
  let b := traceProfile q h.1 h.2.2
  have ha : Measurable a := (measurable_traceProfile p hp h.1).comp
    (measurable_prodMk_left : Measurable (fun x : X ↦ (h.2.1,x)))
  have hb : Measurable b := (measurable_traceProfile q hq h.1).comp
    (measurable_prodMk_left : Measurable (fun x : X ↦ (h.2.2,x)))
  have hw (x : X) : |a x - b x| ≤ 1 := by
    have h₁ := traceProfile_mem p hp01 h.1 h.2.1 x
    have h₂ := traceProfile_mem q hq01 h.1 h.2.2 x
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],
      by change _ ≤ (1 : ℝ); linarith only [h₁.2,h₂.1]⟩
  have hm : Measurable (fun x ↦ a x - b x) := ha.sub hb
  have hm' : Measurable (fun x ↦ |a x - b x|) := by simpa only [Real.norm_eq_abs] using hm.norm
  have hi : Integrable (fun x ↦ |a x - b x|) μ := Integrable.of_bound hm'.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hw x)
  refine ⟨integral_nonneg fun x ↦ abs_nonneg _, ?_⟩
  change (∫ x, |a x - b x| ∂μ) ≤ _
  simpa only [integral_const, measureReal_def, smul_eq_mul, mul_one] using
    integral_mono hi (integrable_const (1 : ℝ)) hw

private theorem coupledAlleleMass_mul_sum (a b : ℝ) (f : Bool → Bool → ℝ) :
    (∑ ij : Bool × Bool, coupledAlleleMass a b ij * f ij.1 ij.2) =
      coupledAlleleExpectation a b f := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, coupledAlleleMass, coupledAlleleExpectation]
  ring

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem traceProfile_snoc (p : X → ℝ) (n : ℕ) (h : Trace X n) (e : EventSpec X) (i : Bool) :
    traceProfile p (n+1) (Fin.snoc h (e,i)) = update (traceProfile p n h) e i := by
  funext x
  simp only [traceProfile, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]

set_option maxHeartbeats 650000 in
theorem coupledTraceDistance_step_le (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (hq01 : ∀ x, q x ∈ Set.Icc 0 1)
    (h : CoupledTraceState X) (hI : Integrable (omittedEventMass μ E) ν) :
    (∫ k, coupledTraceDistance μ p q k ∂coupledTraceStep μ ν E p q h) ≤
      coupledTraceDistance μ p q h + ∫ e, omittedEventMass μ E e ∂ν := by
  obtain ⟨n, h⟩ := h
  let F : CoupledTrace X (n+1) → ℝ := fun k ↦ coupledTraceDistance μ p q ⟨n+1,k⟩
  have hF : Measurable F := (measurable_coupledTraceDistance μ p q hp hq).comp (by
    rw [measurable_iff_le_map]
    exact iInf_le _ (n+1))
  let a := traceProfile p n h.1
  let b := traceProfile q n h.2
  have am : Measurable a := (measurable_traceProfile p hp n).comp
    (measurable_prodMk_left : Measurable (fun x : X ↦ (h.1,x)))
  have bm : Measurable b := (measurable_traceProfile q hq n).comp
    (measurable_prodMk_left : Measurable (fun x : X ↦ (h.2,x)))
  let K := coupledTraceFiberStep μ ν E p q n
  let _ : IsMarkovKernel K := coupledTraceFiberStep_isMarkov μ ν E hE p q hp hq hp01 hq01 n
  have hmap : Measurable (Sigma.mk (n+1) : CoupledTrace X (n+1) → CoupledTraceState X) := by
    rw [measurable_iff_le_map]
    exact iInf_le _ (n+1)
  change (∫ k, coupledTraceDistance μ p q k ∂K.map (Sigma.mk (n+1)) h) ≤ _
  rw [Kernel.map_apply _ hmap, integral_map hmap.aemeasurable
    (measurable_coupledTraceDistance μ p q hp hq).aestronglyMeasurable]
  change (∫ k, F k ∂K h) ≤ profileDiscrepancy μ a b + _
  rw [integral_nonneg_coupledTraceFiberStep μ ν E hE p q hp hq hp01 hq01 n h hF
    (fun k ↦ coupledTraceDistance_bounds μ p q hp hq hp01 hq01 ⟨n+1,k⟩)]
  let G (ez : EventSpec X × X) := ∑ ij : Bool × Bool, coupledTraceAlleleMass p q n (h,ez) ij *
    F (Fin.snoc h.1 (suppressEvent E ez.1, ij.1), Fin.snoc h.2 (ez.1, ij.2))
  have hG (e : EventSpec X) :
      (∫ z, G (e,z) ∂parentKernel μ e) =
        coupledScheduledEvent μ (eventRetentionFlag E e) a b (profileDiscrepancy μ) := by
    unfold coupledScheduledEvent
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z ↦ ?_
    let f : Bool → Bool → ℝ := fun i j ↦
      F (Fin.snoc h.1 (suppressEvent E e,i), Fin.snoc h.2 (e,j))
    change (∑ ij : Bool × Bool, coupledAlleleMass (a z) (b z) ij * f ij.1 ij.2) = _
    rw [coupledAlleleMass_mul_sum]
    simp only [f, F, coupledTraceDistance, traceProfile_snoc, update_suppressEvent]
    rfl
  have ho (e : EventSpec X) :
      (if (eventRetentionFlag E e).2 then 0 else ∫ x, hit e x ∂μ) = omittedEventMass μ E e := by
    classical
    by_cases he : e ∈ E <;> simp [eventRetentionFlag, omittedEventMass, he]
  have hbnd (e : EventSpec X) : (∫ z, G (e,z) ∂parentKernel μ e) ≤
      profileDiscrepancy μ a b + omittedEventMass μ E e := by
    rw [hG, ← ho]
    exact coupledScheduledEvent_profileDiscrepancy_le μ _ a b am bm
      (traceProfile_mem p hp01 n h.1) (traceProfile_mem q hq01 n h.2)
  have hMeas : Measurable G := measurable_coupledTraceFiberObservable E hE p q hp hq n h hF
  have hlower (e : EventSpec X) : 0 ≤ ∫ z, G (e,z) ∂parentKernel μ e := by
    apply integral_nonneg
    intro z
    change (0 : ℝ) ≤ ∑ ij : Bool × Bool, coupledTraceAlleleMass p q n (h,(e,z)) ij *
      F (Fin.snoc h.1 (suppressEvent E e,ij.1), Fin.snoc h.2 (e,ij.2))
    refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg
      (coupledAlleleMass_nonneg (traceProfile_mem p hp01 n h.1 z)
        (traceProfile_mem q hq01 n h.2 z) ij) ?_
    exact (coupledTraceDistance_bounds μ p q hp hq hp01 hq01 ⟨n+1,_⟩).1
  have hright := (integrable_const (μ := ν) (profileDiscrepancy μ a b)).add hI
  have hleft := hright.mono'
    (hMeas.stronglyMeasurable.integral_kernel_prod_right' (κ := parentKernel μ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun e ↦ (Real.norm_of_nonneg (hlower e)).trans_le (hbnd e))
  change (∫ e, ∫ z, G (e,z) ∂parentKernel μ e ∂ν) ≤ _
  have hsum : (∫ e, profileDiscrepancy μ a b + omittedEventMass μ E e ∂ν) =
      profileDiscrepancy μ a b + ∫ e, omittedEventMass μ E e ∂ν := by
    rw [integral_add (integrable_const _) hI]
    simp
  rw [← hsum]
  exact integral_mono hleft hright hbnd

private theorem commonClockLaw_eval_zero {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)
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

private theorem integral_poissonizedKernel_le_of_drift {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K] (x : S) (T : ℝ≥0) {f : S → ℝ}
    (hf : Measurable f) {C c : ℝ} (hC : ∀ k, |f k| ≤ C) (hc : ∀ k, unitJumpDrift K f k ≤ c) :
    (∫ y, f y ∂poissonizedKernel K T x) ≤ f x + T * c := by
  rw [← sub_le_iff_le_add']
  rw [poissonizedKernel_dynkin K hf hC x T]
  have hI := (continuous_poissonizedKernel_integral K x (measurable_unitJumpDrift K hf)
    (unitJumpDrift_abs_le K hC)).intervalIntegrable (μ := volume) (0 : ℝ) T
  have hM (u : ℝ) : (∫ y, unitJumpDrift K f y ∂poissonizedKernel K u.toNNReal x) ≤ c := by
    have h := Integrable.of_bound
      (μ := poissonizedKernel K u.toNNReal x)
      (measurable_unitJumpDrift K hf).aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (unitJumpDrift_abs_le K hC y))
    simpa using integral_mono h (integrable_const c) hc
  have hv := intervalIntegral.integral_mono_on T.coe_nonneg hI (intervalIntegrable_const (c := c))
    (fun u _ ↦ hM u)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hv

theorem coupledTraceClockLaw_distance_le (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (r t : ℝ≥0) (hr : 0 < r) (hI : Integrable (omittedEventMass μ E) ν) :
    let L := (coupledTraceProcess μ ν E hE p p hp hp hp01 hp01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    (∫ ω, coupledTraceDistance μ p p (ω t) ∂L) ≤
      (r : ℝ) * t * ∫ e, omittedEventMass μ E e ∂ν := by
  let P := coupledTraceProcess μ ν E hE p p hp hp hp01 hp01
  let x := emptyCoupledTrace X
  let L := P.exponentialClockPathLaw x r
  let f := coupledTraceDistance μ p p
  let c := ∫ e, omittedEventMass μ E e ∂ν
  let _ : IsMarkovKernel P.step := P.isMarkov
  have hf : Measurable f := measurable_coupledTraceDistance μ p p hp hp
  have hC (k : CoupledTraceState X) : |f k| ≤ (μ Set.univ).toReal := by
    have hb := coupledTraceDistance_bounds μ p p hp hp hp01 hp01 k
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have h0 : f x = 0 := by
    simp [f, x, coupledTraceDistance, emptyCoupledTrace, traceProfile, profileDiscrepancy]
  have hmetric (k : CoupledTraceState X) : unitJumpDrift P.step f k ≤ c := by
    unfold unitJumpDrift
    exact sub_le_iff_le_add'.mpr (coupledTraceDistance_step_le μ ν E hE p p hp hp hp01 hp01 k hI)
  have hm : L.map (fun ω ↦ ω t) = poissonizedKernel P.step (r * t) x := by
    have he := P.exponentialClockPathLaw_transition x hr 0 t
      (B := Set.univ) (by exact MeasurableSet.univ)
    rw [Measure.restrict_univ, zero_add, commonClockLaw_eval_zero P x hr,
      Measure.dirac_bind (Kernel.measurable _)] at he
    exact he
  change (∫ ω, f (ω t) ∂L) ≤ (r : ℝ) * t * c
  rw [← integral_map (measurable_pi_apply t).aemeasurable hf.aestronglyMeasurable, hm]
  simpa only [h0, zero_add, NNReal.coe_mul] using
    integral_poissonizedKernel_le_of_drift P.step x (r*t) hf hC hmetric

theorem coupledTraceClockLaw_distance_le_window (E : Set (EventSpec X)) (hE : MeasurableSet E)
    (r T : ℝ≥0) (hr : 0 < r) (hI : Integrable (omittedEventMass μ E) ν) :
    ∀ (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (t : ℝ≥0), t ≤ T →
    let L := (coupledTraceProcess μ ν E hE p p hp hp hp01 hp01).exponentialClockPathLaw
      (emptyCoupledTrace X) r
    (∫ ω, coupledTraceDistance μ p p (ω t) ∂L) ≤
      (r : ℝ) * T * ∫ e, omittedEventMass μ E e ∂ν := by
  intro p hp hp01 t ht
  have hnonneg : 0 ≤ ∫ e, omittedEventMass μ E e ∂ν := by
    apply integral_nonneg
    intro e
    change (0 : ℝ) ≤ omittedEventMass μ E e
    classical
    by_cases he : e ∈ Eᶜ
    · rw [omittedEventMass, Set.indicator_of_mem he]
      exact integral_nonneg fun x ↦ (hit_mem e x).1
    · simp [omittedEventMass, he]
  refine (coupledTraceClockLaw_distance_le μ ν E hE p hp hp01 r t hr hI).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) r.coe_nonneg) hnonneg

end Rhone.Probability.SpatialLambda
