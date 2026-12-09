/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# A reproduction event in a continuous spatial Λ-Fleming–Viot model

Source: barton_etheridge_veber2010_spatial, Definition 2.2. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

abbrev EventSpec (X : Type*) := X × Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1

def eventBall (e : EventSpec X) : Set X := Metric.ball e.1 e.2.1.val

omit [SecondCountableTopology X] in
theorem measurableSet_eventBall (e : EventSpec X) : MeasurableSet (eventBall e) :=
  Metric.isOpen_ball.measurableSet

theorem measurableSet_eventBall_graph :
    MeasurableSet {q : EventSpec X × X | q.2 ∈ eventBall q.1} := by
  change MeasurableSet {q : EventSpec X × X | dist q.2 q.1.1 < q.1.2.1.val}
  exact measurableSet_lt (by fun_prop) (by fun_prop)

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem measurable_eventBall_mass : Measurable fun e : EventSpec X ↦ μ (eventBall e) := by
  have h := (Kernel.measurable_kernel_prodMk_left
      (κ := Kernel.const (EventSpec X) μ) (measurableSet_eventBall_graph (X := X)))
  have he (e : EventSpec X) :
      Prod.mk e ⁻¹' {q : EventSpec X × X | q.2 ∈ eventBall q.1} = eventBall e := rfl
  simpa only [Kernel.const_apply, he] using h

noncomputable def parentDensity (e : EventSpec X) (z : X) : ℝ≥0∞ :=
  (eventBall e).indicator (fun _ ↦ (μ (eventBall e))⁻¹) z

theorem measurable_parentDensity : Measurable (Function.uncurry (parentDensity μ)) := by
  have h : Measurable fun q : EventSpec X × X ↦ (μ (eventBall q.1))⁻¹ :=
    ENNReal.inv_strictAnti.antitone.measurable.comp ((measurable_eventBall_mass μ).comp measurable_fst)
  exact h.indicator measurableSet_eventBall_graph

noncomputable def parentKernel : Kernel (EventSpec X) X :=
  (Kernel.const (EventSpec X) μ).withDensity (parentDensity μ)

theorem parentKernel_apply (e : EventSpec X) :
    parentKernel μ e = (μ (eventBall e))⁻¹ • μ.restrict (eventBall e) := by
  rw [parentKernel, Kernel.withDensity_apply _ (measurable_parentDensity μ),
    Kernel.const_apply]
  change μ.withDensity ((eventBall e).indicator (fun _ ↦ (μ (eventBall e))⁻¹)) = _
  rw [withDensity_indicator (measurableSet_eventBall e), withDensity_const]

variable [IsOpenPosMeasure μ]

instance parentKernel_isMarkov : IsMarkovKernel (parentKernel μ) := by
  refine ⟨fun e ↦ ⟨?_⟩⟩
  have hpos : μ (eventBall e) ≠ 0 := (Metric.measure_ball_pos μ e.1 e.2.1.property).ne'
  rw [parentKernel_apply, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos (measure_ne_top μ _)]

omit [IsOpenPosMeasure μ] in
theorem parentKernel_compl (e : EventSpec X) :
    parentKernel μ e (eventBall e)ᶜ = 0 := by
  rw [parentKernel_apply, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_eventBall e).compl,
    compl_inter_self, measure_empty, smul_zero]

noncomputable def hit (e : EventSpec X) (x : X) : ℝ :=
  (eventBall e).indicator (fun _ ↦ e.2.2.val) x

theorem measurable_hit : Measurable (Function.uncurry (hit (X := X))) := by
  exact (show Measurable fun q : EventSpec X × X ↦ q.1.2.2.val by fun_prop).indicator
    measurableSet_eventBall_graph

theorem measurable_hit_comp {A : Type*} [MeasurableSpace A] {e : A → EventSpec X}
    {x : A → X} (he : Measurable e) (hx : Measurable x) :
    Measurable fun a ↦ hit (e a) (x a) := by
  have hh := (measurable_hit (X := X)).comp (he.prodMk hx)
  have hfun : Function.uncurry (hit (X := X)) ∘ (fun a ↦ (e a, x a)) =
      fun a ↦ hit (e a) (x a) := by funext a; rfl
  rw [hfun] at hh
  exact hh

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem hit_mem (e : EventSpec X) (x : X) : hit e x ∈ Set.Icc 0 1 := by
  unfold hit
  by_cases h : x ∈ eventBall e
  · rw [indicator_of_mem h]
    exact e.2.2.property
  · simp [h]

noncomputable def update (p : X → ℝ) (e : EventSpec X) (b : Bool) (x : X) : ℝ :=
  (1 - hit e x) * p x + hit e x * (if b then 1 else 0)

theorem measurable_update (p : X → ℝ) (hp : Measurable p) (b : Bool) :
    Measurable fun q : EventSpec X × X ↦ update p q.1 b q.2 := by
  unfold update
  exact ((measurable_const.sub measurable_hit).mul (hp.comp measurable_snd)).add
    (measurable_hit.mul_const _)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem update_mem (p : X → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X)
    (b : Bool) (x : X) : update p e b x ∈ Set.Icc 0 1 := by
  have h := hit_mem e x
  have ha := sub_nonneg.mpr h.2
  have hx := hp x
  have hbound := mul_le_mul_of_nonneg_left hx.2 ha
  cases b <;> simp only [update, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_zero, add_zero]
  · exact ⟨mul_nonneg ha hx.1, by linarith [h.1]⟩
  · exact ⟨add_nonneg (mul_nonneg ha hx.1) h.1, by linarith⟩

section FiniteOutcome

variable {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
  [Fintype D] [MeasurableSingletonClass D]

noncomputable def finiteOutcomeKernel (w : A → D → ℝ) : Kernel A D :=
  (Kernel.const A Measure.count).withDensity (fun a i ↦ ENNReal.ofReal (w a i))

theorem finiteOutcomeKernel_apply_singleton (w : A → D → ℝ)
    (hw : Measurable (Function.uncurry w)) (a : A) (i : D) :
    finiteOutcomeKernel w a {i} = ENNReal.ofReal (w a i) := by
  rw [finiteOutcomeKernel, Kernel.withDensity_apply' _ hw.ennreal_ofReal,
    Kernel.const_apply, lintegral_singleton]
  simp

theorem finiteOutcomeKernel_isMarkov (w : A → D → ℝ)
    (hw : Measurable (Function.uncurry w)) (hpos : ∀ a i, 0 ≤ w a i)
    (hsum : ∀ a, ∑ i, w a i = 1) : IsMarkovKernel (finiteOutcomeKernel w) := by
  refine ⟨fun a ↦ ⟨?_⟩⟩
  rw [finiteOutcomeKernel, Kernel.withDensity_apply' _ hw.ennreal_ofReal,
    Kernel.const_apply, Measure.restrict_univ, lintegral_count, tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hpos a i), hsum, ENNReal.ofReal_one]

end FiniteOutcome

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def markMass (e : EventSpec X) (loc : L → X) (A : Finset L) : ℝ :=
  (∏ i ∈ A, hit e (loc i)) * ∏ i ∈ Finset.univ \ A, (1 - hit e (loc i))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem markMass_nonneg (e : EventSpec X) (loc : L → X) (A : Finset L) :
    0 ≤ markMass e loc A :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hit_mem e (loc i)).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hit_mem e (loc i)).2)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem markMass_sum (e : EventSpec X) (loc : L → X) :
    (∑ A : Finset L, markMass e loc A) = 1 := by
  rw [← Finset.powerset_univ (α := L), show
    (∑ A ∈ (Finset.univ : Finset L).powerset, markMass e loc A) =
      ∏ i : L, (hit e (loc i) + (1 - hit e (loc i))) from (Finset.prod_add _ _ _).symm]
  simp

noncomputable def ancestralMoment (p : X → ℝ) (loc : L → X) (z : X) (A : Finset L) : ℝ :=
  (∏ i ∈ Finset.univ \ A, p (loc i)) * if A = ∅ then 1 else p z

theorem integrable_ancestralMoment (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X) (loc : L → X) (A : Finset L) :
    Integrable (fun z ↦ ancestralMoment p loc z A) (parentKernel μ e) := by
  unfold ancestralMoment
  by_cases h : A = ∅
  · simp only [h, ite_true, mul_one]
    exact integrable_const _
  · simp only [h, ite_false]
    apply Integrable.const_mul
    exact Integrable.of_bound hp.aemeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hp01 z).1]; exact (hp01 z).2)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem moment_update (p : X → ℝ) (e : EventSpec X) (loc : L → X) (b : Bool) :
    (∏ i, update p e b (loc i)) = ∑ A : Finset L, markMass e loc A *
      (∏ i ∈ Finset.univ \ A, p (loc i)) * (if b then 1 else 0 : ℝ) ^ A.card := by
  unfold update
  rw [← Finset.powerset_univ (α := L), show
    (fun i : L ↦ (1 - hit e (loc i)) * p (loc i) + hit e (loc i) * (if b then 1 else 0)) =
      (fun i ↦ hit e (loc i) * (if b then 1 else 0) + (1 - hit e (loc i)) * p (loc i)) from
      funext (fun _ ↦ add_comm _ _), Finset.prod_add]
  apply sum_congr rfl
  intro A _
  simp only [markMass, prod_mul_distrib, prod_const]
  ring

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem conditional_event_duality (p : X → ℝ) (e : EventSpec X) (loc : L → X) (z : X) :
    p z * (∏ i, update p e true (loc i)) +
      (1 - p z) * (∏ i, update p e false (loc i)) =
      ∑ A : Finset L, markMass e loc A * ancestralMoment p loc z A := by
  rw [moment_update, moment_update]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases h : A = ∅
  · simp [ancestralMoment, h]
    ring
  · have hc : A.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    simp [ancestralMoment, h, zero_pow hc]
    ring

theorem event_duality (p : X → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1)
    (e : EventSpec X) (loc : L → X) :
    (∫ z, p z * (∏ i, update p e true (loc i)) +
        (1 - p z) * (∏ i, update p e false (loc i)) ∂parentKernel μ e) =
      ∑ A : Finset L, markMass e loc A *
        ∫ z, ancestralMoment p loc z A ∂parentKernel μ e := by
  simp_rw [conditional_event_duality]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro A _
    exact (integrable_ancestralMoment μ p hp hp01 e loc A).const_mul _

section ReproductionKernels

noncomputable def parentAlleleMass (p : X → ℝ) (q : EventSpec X × X) (b : Bool) : ℝ :=
  if b then p q.2 else 1 - p q.2

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_parentAlleleMass (p : X → ℝ) (hp : Measurable p) :
    Measurable (Function.uncurry (parentAlleleMass p)) := by
  apply measurable_from_prod_countable_left
  intro b
  cases b
  · change Measurable fun q : EventSpec X × X ↦ 1 - p q.2
    exact measurable_const.sub (hp.comp measurable_snd)
  · change Measurable fun q : EventSpec X × X ↦ p q.2
    exact hp.comp measurable_snd

noncomputable def parentAlleleKernel (p : X → ℝ) : Kernel (EventSpec X) (X × Bool) :=
  (parentKernel μ).compProd (finiteOutcomeKernel (parentAlleleMass p))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem parentAlleleMass_isMarkov (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    IsMarkovKernel (finiteOutcomeKernel (parentAlleleMass p)) :=
  finiteOutcomeKernel_isMarkov _ (measurable_parentAlleleMass p hp)
      (fun q b ↦ by
        cases b
        · exact sub_nonneg.mpr (hp01 q.2).2
        · exact (hp01 q.2).1)
      (fun q ↦ by rw [Fintype.sum_bool]; simp [parentAlleleMass])

theorem parentAlleleKernel_isMarkov (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) : IsMarkovKernel (parentAlleleKernel μ p) := by
  let _ := parentAlleleMass_isMarkov p hp hp01
  unfold parentAlleleKernel
  infer_instance

theorem parentAlleleKernel_rectangle (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (e : EventSpec X) {C : Set X}
    (hC : MeasurableSet C) (b : Bool) :
    parentAlleleKernel μ p e (C ×ˢ {b}) =
      ∫⁻ z in C, ENNReal.ofReal (parentAlleleMass p (e, z) b) ∂parentKernel μ e := by
  let _ := parentAlleleMass_isMarkov p hp hp01
  rw [parentAlleleKernel, Kernel.compProd_apply_prod hC (measurableSet_singleton b)]
  simp only [finiteOutcomeKernel_apply_singleton _ (measurable_parentAlleleMass p hp)]

end ReproductionKernels

section AncestryKernels

theorem measurable_markMass :
    Measurable (Function.uncurry (fun q : EventSpec X × (L → X) ↦ markMass q.1 q.2)) := by
  apply measurable_from_prod_countable_left
  intro A
  change Measurable fun q : EventSpec X × (L → X) ↦ markMass q.1 q.2 A
  have hi (i : L) : Measurable fun q : EventSpec X × (L → X) ↦ hit q.1 (q.2 i) :=
    measurable_hit_comp measurable_fst
      ((measurable_pi_apply (X := fun _ : L ↦ X) i).comp measurable_snd)
  have hj (i : L) : Measurable fun q : EventSpec X × (L → X) ↦ 1 - hit q.1 (q.2 i) :=
    measurable_const.sub (hi i)
  unfold markMass
  exact (Finset.measurable_prod A (fun i _ ↦ hi i)).mul
    (Finset.measurable_prod (Finset.univ \ A) (fun i _ ↦ hj i))

noncomputable def marksKernel : Kernel (EventSpec X × (L → X)) (Finset L) :=
  finiteOutcomeKernel fun q ↦ markMass q.1 q.2

instance marksKernel_isMarkov : IsMarkovKernel (marksKernel (X := X) (L := L)) :=
  finiteOutcomeKernel_isMarkov _ measurable_markMass
    (fun q A ↦ markMass_nonneg q.1 q.2 A) (fun q ↦ markMass_sum q.1 q.2)

noncomputable def parentMarksKernel : Kernel (EventSpec X × (L → X)) (X × Finset L) :=
  ((parentKernel μ).comap Prod.fst measurable_fst).prod marksKernel

instance parentMarksKernel_isMarkov :
    IsMarkovKernel (parentMarksKernel (X := X) (L := L) μ) := by
  unfold parentMarksKernel
  infer_instance

theorem parentMarksKernel_rectangle (e : EventSpec X) (loc : L → X)
    (C : Set X) (A : Finset L) :
    parentMarksKernel μ (e, loc) (C ×ˢ {A}) =
      parentKernel μ e C * ENNReal.ofReal (markMass e loc A) := by
  rw [parentMarksKernel, Kernel.prod_apply_prod,
    Kernel.comap_apply, marksKernel, finiteOutcomeKernel_apply_singleton _ measurable_markMass]

def ancestorOf (A : Finset L) (i : L) : Option L := if i ∈ A then none else some i

omit [Fintype L] in
theorem ancestorOf_eq_iff (A : Finset L) (i j : L) :
    ancestorOf A i = ancestorOf A j ↔ i = j ∨ (i ∈ A ∧ j ∈ A) := by
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [ancestorOf, hi, hj]
  · intro h
    subst j
    exact hj hi
  · intro h
    subst j
    exact hi hj

def ancestorSites (loc : L → X) (z : X) : Option L → X :=
  fun i ↦ i.elim z loc

noncomputable def ancestryKernel : Kernel (EventSpec X × (L → X))
    (Finset L × (Option L → X)) :=
  (Kernel.id.prod (parentMarksKernel μ)).map
    (fun q ↦ (q.2.2, ancestorSites q.1.2 q.2.1))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [Fintype L] [DecidableEq L] in
theorem measurable_ancestorSites :
    Measurable (fun q : (EventSpec X × (L → X)) × (X × Finset L) ↦
      (q.2.2, ancestorSites q.1.2 q.2.1)) := by
  apply (measurable_snd.snd).prodMk
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact measurable_snd.fst
  | some i => exact (measurable_pi_apply i).comp measurable_fst.snd

instance ancestryKernel_isMarkov :
    IsMarkovKernel (ancestryKernel (X := X) (L := L) μ) :=
  Kernel.IsMarkovKernel.map _ measurable_ancestorSites

end AncestryKernels

section Torus

abbrev Torus (d : ℕ) (T : ℝ) := Fin d → AddCircle T

noncomputable def torusHaar (d : ℕ) (T : ℝ) [Fact (0 < T)] : Measure (Torus d T) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle T))

instance torusHaar_isAddHaar (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    IsAddHaarMeasure (torusHaar d T) := by
  unfold torusHaar
  infer_instance

theorem torusHaar_univ (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    torusHaar d T Set.univ = (ENNReal.ofReal T) ^ d := by
  simp [torusHaar, Measure.pi_univ, Finset.prod_const]

instance torusHaar_finite (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    IsFiniteMeasure (torusHaar d T) := by
  unfold torusHaar
  infer_instance

instance torusHaar_openPos (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    IsOpenPosMeasure (torusHaar d T) := by
  unfold torusHaar
  infer_instance

noncomputable def torusParentKernel (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    Kernel (EventSpec (Torus d T)) (Torus d T) :=
  parentKernel (torusHaar d T)

instance torusParentKernel_isMarkov (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    IsMarkovKernel (torusParentKernel d T) := by
  unfold torusParentKernel
  infer_instance

noncomputable def torusCenterLaw (d : ℕ) (T : ℝ) [Fact (0 < T)] : Measure (Torus d T) :=
  (torusHaar d T Set.univ)⁻¹ • torusHaar d T

instance torusCenterLaw_isProbability (d : ℕ) (T : ℝ) [hT : Fact (0 < T)] :
    IsProbabilityMeasure (torusCenterLaw d T) := by
  constructor
  rw [torusCenterLaw, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · rw [torusHaar_univ]
    exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hT.out)
  · exact measure_ne_top _ _

noncomputable def torusEventLaw (d : ℕ) (T : ℝ) [Fact (0 < T)]
    (marks : Measure (Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1)) :
    Measure (EventSpec (Torus d T)) := (torusCenterLaw d T).prod marks

instance torusEventLaw_isProbability (d : ℕ) (T : ℝ) [Fact (0 < T)]
    (marks : Measure (Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure marks] :
    IsProbabilityMeasure (torusEventLaw d T marks) := by
  unfold torusEventLaw
  infer_instance

end Torus
end Rhone.Probability.SpatialLambda
