/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.SpatialLambdaEvent
public import Rhone.Probability.PoissonGeneratingFunction
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Poisson event histories and the finite-site spatial Λ-Fleming–Viot dual

Source: barton_etheridge_veber2010_spatial, Definition 2.2, Thm 4.2. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace Rhone.Probability.SLFV

universe u v

structure FiniteEventStep (State : Type u) where
  Outcome : State → Type v
  [outcomeFintype : ∀ x, Fintype (Outcome x)]
  next : ∀ x, Outcome x → State
  mass : ∀ x, Outcome x → ℝ
  mass_nonneg : ∀ x i, 0 ≤ mass x i
  mass_sum : ∀ x, ∑ i, mass x i = 1

attribute [instance] FiniteEventStep.outcomeFintype

namespace FiniteEventStep

variable {X Y : Type*}

noncomputable def apply (K : FiniteEventStep X) (F : X → ℝ) (x : X) : ℝ :=
  ∑ i, K.mass x i * F (K.next x i)

theorem apply_one (K : FiniteEventStep X) : K.apply (fun _ ↦ 1) = fun _ ↦ 1 := by
  funext x
  simpa [apply] using K.mass_sum x

theorem apply_nonneg (K : FiniteEventStep X) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) (x : X) :
    0 ≤ K.apply F x :=
  sum_nonneg fun i _ ↦ mul_nonneg (K.mass_nonneg x i) (hF _)

theorem apply_bound (K : FiniteEventStep X) (F : X → ℝ) (C : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ C) (x : X) : ‖K.apply F x‖ ≤ C := by
  unfold apply
  calc
    _ ≤ ∑ i, ‖K.mass x i * F (K.next x i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, K.mass x i * C := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_of_nonneg (K.mass_nonneg x i)]
      exact mul_le_mul_of_nonneg_left (hF _) (K.mass_nonneg x i)
    _ = C := by rw [← sum_mul, K.mass_sum, one_mul]

theorem iterate_bound (K : FiniteEventStep X) (F : X → ℝ) (C : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ C) (n : ℕ) (x : X) : ‖(K.apply^[n]) F x‖ ≤ C := by
  induction n generalizing x with
  | zero => simpa using hF x
  | succ n ih => rw [Function.iterate_succ_apply']; exact K.apply_bound _ C ih x

private theorem apply_commute (K : FiniteEventStep X) (L : FiniteEventStep Y)
    (H : X → Y → ℝ) (x : X) (y : Y) :
    K.apply (fun q ↦ L.apply (H q) y) x =
      L.apply (fun z ↦ K.apply (fun q ↦ H q z) x) y := by
  simp only [apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

private theorem apply_iterate_commute (K : FiniteEventStep X) (L : FiniteEventStep Y)
    (H : X → Y → ℝ) (x : X) (y : Y) (n : ℕ) :
    K.apply (fun q ↦ (L.apply^[n]) (H q) y) x =
      (L.apply^[n]) (fun z ↦ K.apply (fun q ↦ H q z) x) y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [apply_commute K L (fun q z ↦ (L.apply^[n]) (H q) z)]
    simp only [ih]

theorem iterate_duality (K : FiniteEventStep X) (L : FiniteEventStep Y)
    (H : X → Y → ℝ) (h : ∀ x y, K.apply (fun q ↦ H q y) x = L.apply (H x) y)
    (n : ℕ) (x : X) (y : Y) :
    (K.apply^[n]) (fun q ↦ H q y) x = (L.apply^[n]) (H x) y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have he : (K.apply^[n]) (fun q ↦ H q y) = fun q ↦ (L.apply^[n]) (H q) y :=
      funext (fun q ↦ ih q y)
    rw [he, apply_iterate_commute]
    simp_rw [h]
    rw [Function.iterate_succ_apply]

noncomputable def poisson (K : FiniteEventStep X) (r : ℝ≥0) (F : X → ℝ) (x : X) : ℝ :=
  ∫ n : ℕ, (K.apply^[n]) F x ∂poissonMeasure r

theorem poisson_one (K : FiniteEventStep X) (r : ℝ≥0) (x : X) :
    K.poisson r (fun _ ↦ 1) x = 1 := by
  have h (n : ℕ) : (K.apply^[n]) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, K.apply_one]
  simp [poisson, h]

theorem iterate_nonneg (K : FiniteEventStep X) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x)
    (n : ℕ) (x : X) : 0 ≤ (K.apply^[n]) F x := by
  induction n generalizing x with
  | zero => exact hF x
  | succ n ih => rw [Function.iterate_succ_apply']; exact K.apply_nonneg _ ih x

theorem poisson_nonneg (K : FiniteEventStep X) (r : ℝ≥0)
    (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) (x : X) : 0 ≤ K.poisson r F x :=
  integral_nonneg fun n ↦ K.iterate_nonneg F hF n x

private theorem integrable_iterate (K : FiniteEventStep X) (r : ℝ≥0)
    (F : X → ℝ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) (x : X) :
    Integrable (fun n : ℕ ↦ (K.apply^[n]) F x) (poissonMeasure r) :=
  Integrable.of_bound .of_discrete C (Filter.Eventually.of_forall fun n ↦ K.iterate_bound F C hF n x)

theorem poisson_eq_tsum (K : FiniteEventStep X) (r : ℝ≥0)
    (F : X → ℝ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) (x : X) :
    K.poisson r F x = ∑' n : ℕ,
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) * (K.apply^[n]) F x := by
  rw [poisson, integral_poissonMeasure' (K.integrable_iterate r F C hF x)]
  simp only [smul_eq_mul]

theorem poisson_zero (K : FiniteEventStep X) (F : X → ℝ) (x : X) : K.poisson 0 F x = F x := by
  rw [poisson, poissonMeasure_zero_eq_dirac, integral_dirac]
  rfl

private theorem apply_poisson_integral (K : FiniteEventStep X) (r : ℝ≥0)
    (F : ℕ → X → ℝ) (C : ℝ) (hF : ∀ n x, ‖F n x‖ ≤ C) (x : X) :
    K.apply (fun q ↦ ∫ n, F n q ∂poissonMeasure r) x =
      ∫ n, K.apply (F n) x ∂poissonMeasure r := by
  unfold apply
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    exact (Integrable.of_bound .of_discrete C
      (Filter.Eventually.of_forall fun n ↦ hF n (K.next x i))).const_mul _

private theorem iterate_poisson_integral (K : FiniteEventStep X) (r : ℝ≥0)
    (F : ℕ → X → ℝ) (C : ℝ) (hF : ∀ n x, ‖F n x‖ ≤ C) (k : ℕ) (x : X) :
    (K.apply^[k]) (fun q ↦ ∫ n, F n q ∂poissonMeasure r) x =
      ∫ n, (K.apply^[k]) (F n) x ∂poissonMeasure r := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have he : (K.apply^[k]) (fun q ↦ ∫ n, F n q ∂poissonMeasure r) =
        fun q ↦ ∫ n, (K.apply^[k]) (F n) q ∂poissonMeasure r := funext ih
    rw [he]
    exact K.apply_poisson_integral r _ C (fun n q ↦ K.iterate_bound (F n) C (hF n) k q) x

theorem poisson_add (K : FiniteEventStep X) (r s : ℝ≥0)
    (F : X → ℝ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) (x : X) :
    K.poisson (r + s) F x = K.poisson r (K.poisson s F) x := by
  have hi : Integrable (fun nm : ℕ × ℕ ↦ (K.apply^[nm.1 + nm.2]) F x)
      ((poissonMeasure r).prod (poissonMeasure s)) :=
    Integrable.of_bound .of_discrete C
      (Filter.Eventually.of_forall fun nm ↦ K.iterate_bound F C hF (nm.1 + nm.2) x)
  have hmap : ((poissonMeasure r).prod (poissonMeasure s)).map
      (fun nm : ℕ × ℕ ↦ nm.1 + nm.2) = poissonMeasure (r + s) :=
    poissonMeasure_conv_poissonMeasure r s
  calc
    _ = ∫ nm : ℕ × ℕ, (K.apply^[nm.1 + nm.2]) F x
          ∂((poissonMeasure r).prod (poissonMeasure s)) := by
      rw [poisson, ← hmap, integral_map .of_discrete .of_discrete]
    _ = ∫ n : ℕ, ∫ m : ℕ, (K.apply^[n + m]) F x
          ∂poissonMeasure s ∂poissonMeasure r := integral_prod _ hi
    _ = _ := by
      unfold poisson
      apply integral_congr_ae
      filter_upwards with n
      simp only [Function.iterate_add_apply]
      exact (K.iterate_poisson_integral s (fun m ↦ (K.apply^[m]) F) C
        (fun m q ↦ K.iterate_bound F C hF m q) n x).symm

noncomputable def outcomeLaw (K : FiniteEventStep X) (x : X) : PMF (K.Outcome x) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (K.mass x i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ K.mass_nonneg x i),
      K.mass_sum, ENNReal.ofReal_one])

noncomputable def historyLaw (K : FiniteEventStep X) : ℕ → X → PMF (List X × X)
  | 0, x => PMF.pure ([], x)
  | n + 1, x => (K.outcomeLaw x).bind fun i ↦
      (K.historyLaw n (K.next x i)).map (fun h ↦ (x :: h.1, h.2))

noncomputable def poissonHistoryLaw (K : FiniteEventStep X) (r : ℝ≥0) (x : X) :
    PMF (List X × X) :=
  (poissonMeasure r).toPMF.bind (fun n ↦ K.historyLaw n x)

private theorem pmf_expect_bind {A B : Type*} (p : PMF A) (q : A → PMF B) (f : B → ℝ≥0∞) :
    ∑' b, p.bind q b * f b = ∑' a, p a * ∑' b, q a b * f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

private theorem pmf_expect_pure {A : Type*} (x : A) (f : A → ℝ≥0∞) :
    ∑' a, PMF.pure x a * f a = f x := by
  classical
  rw [tsum_eq_single x]
  · simp
  · intro a ha
    simp [ha]

private theorem pmf_expect_map {A B : Type*} (p : PMF A) (g : A → B) (f : B → ℝ≥0∞) :
    ∑' b, p.map g b * f b = ∑' a, p a * f (g a) := by
  rw [PMF.map, pmf_expect_bind]
  simp only [Function.comp_apply, pmf_expect_pure]

theorem historyLaw_expect (K : FiniteEventStep X) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x)
    (n : ℕ) (x : X) :
    (∑' a : List X × X, K.historyLaw n x a * ENNReal.ofReal (F a.2)) =
      ENNReal.ofReal ((K.apply^[n]) F x) := by
  induction n generalizing x with
  | zero => exact pmf_expect_pure ([], x) (fun a ↦ ENNReal.ofReal (F a.2))
  | succ n ih =>
    rw [historyLaw, pmf_expect_bind]
    simp only [pmf_expect_map, ih, Function.iterate_succ_apply', apply, outcomeLaw,
      PMF.ofFintype_apply, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact sum_congr rfl fun i _ ↦ (ENNReal.ofReal_mul (K.mass_nonneg x i)).symm
    · exact fun i _ ↦ mul_nonneg (K.mass_nonneg x i) (K.iterate_nonneg F hF n _)

theorem poissonHistoryLaw_expect (K : FiniteEventStep X) (r : ℝ≥0) (F : X → ℝ)
    (hF : ∀ x, 0 ≤ F x) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) (x : X) :
    (∑' a : List X × X, K.poissonHistoryLaw r x a * ENNReal.ofReal (F a.2)) =
      ENNReal.ofReal (K.poisson r F x) := by
  rw [poissonHistoryLaw, pmf_expect_bind, K.poisson_eq_tsum r F C hC x]
  have hNonneg : ∀ n : ℕ, 0 ≤ (K.apply^[n]) F x := fun n ↦ K.iterate_nonneg F hF n x
  have hSummable := (integrable_poissonMeasure_iff.mp (K.integrable_iterate r F C hC x))
  simp only [Real.norm_of_nonneg (hNonneg _)] at hSummable
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (hNonneg n)) hSummable]
  apply tsum_congr
  intro n
  rw [K.historyLaw_expect F hF n x, Measure.toPMF_apply, poissonMeasure_singleton,
    ENNReal.ofReal_mul (by positivity)]

end FiniteEventStep

variable {Site EventClass : Type*} [Fintype Site] [DecidableEq Site] [Fintype EventClass]

abbrev Frequency (Site : Type*) := Site → Set.Icc (0 : ℝ) 1

structure EventSystem (Site EventClass : Type*) [Fintype Site] [DecidableEq Site]
    [Fintype EventClass] where
  rate : ℝ≥0
  event : EventClass → Event Site
  classMass : EventClass → ℝ
  classMass_nonneg : ∀ i, 0 ≤ classMass i
  classMass_sum : ∑ i, classMass i = 1

noncomputable def EventSystem.ofRates (event : EventClass → Event Site) (r : EventClass → ℝ≥0)
    (hr : 0 < ∑ i, r i) : EventSystem Site EventClass where
  rate := ∑ i, r i
  event := event
  classMass i := (r i : ℝ) / ((∑ j, r j : ℝ≥0) : ℝ)
  classMass_nonneg i := by positivity
  classMass_sum := by
    rw [← sum_div, ← NNReal.coe_sum, div_self]
    exact_mod_cast hr.ne'

theorem EventSystem.ofRates_rate_mul_mass (event : EventClass → Event Site)
    (r : EventClass → ℝ≥0) (hr : 0 < ∑ i, r i) (i : EventClass) :
    ((EventSystem.ofRates event r hr).rate : ℝ) * (EventSystem.ofRates event r hr).classMass i =
      r i := by
  unfold EventSystem.ofRates
  have h : ((∑ i, r i : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_comm, div_mul_cancel₀ _ h]

noncomputable def ancestralSample (sample : List Site) (z : Site)
    (marked : Finset (Fin sample.length)) : List Site :=
  ((univ \ marked).toList.map sample.get) ++ (if marked = ∅ then [] else [z])

noncomputable def listMoment (p : Frequency Site) (sample : List Site) : ℝ :=
  (sample.map fun x ↦ (p x).val).prod

omit [Fintype Site] [DecidableEq Site] in
theorem listMoment_mem (p : Frequency Site) (sample : List Site) :
    listMoment p sample ∈ Set.Icc 0 1 := by
  induction sample with
  | nil => simp [listMoment]
  | cons x sample ih =>
    change (p x).val * listMoment p sample ∈ Set.Icc 0 1
    exact ⟨mul_nonneg (p x).property.1 ih.1,
      (mul_le_mul_of_nonneg_left ih.2 (p x).property.1).trans (by simpa using (p x).property.2)⟩

omit [Fintype Site] [DecidableEq Site] in
private theorem listMoment_eq (p : Frequency Site) (sample : List Site) :
    listMoment p sample = sampleMoment (fun x ↦ (p x).val) sample.get :=
  (Fin.prod_univ_fun_getElem sample (fun x ↦ (p x).val)).symm

omit [Fintype Site] [DecidableEq Site] in
private theorem listMoment_ancestral_eq (p : Frequency Site) (sample : List Site)
    (z : Site) (marked : Finset (Fin sample.length)) :
    listMoment p (ancestralSample sample z marked) =
      ancestorMoment (fun x ↦ (p x).val) sample.get z marked := by
  rw [ancestorMoment_eq, listMoment, ancestralSample, List.map_append, List.prod_append,
    List.map_map, prod_map_toList]
  by_cases h : marked = ∅ <;> simp [h]

namespace EventSystem

noncomputable def afterEvent (e : Event Site) (p : Frequency Site) (b : Bool) :
    Frequency Site := fun x ↦
  ⟨e.update (fun z ↦ (p z).val) b x, e.update_mem _ (fun z ↦ (p z).property) b x⟩

noncomputable def forwardMass (S : EventSystem Site EventClass)
    (p : Frequency Site) (out : EventClass × Site × Bool) : ℝ :=
  S.classMass out.1 * (S.event out.1).parentWeight out.2.1 *
    (if out.2.2 then (p out.2.1).val else 1 - (p out.2.1).val)

private theorem forwardMass_apply (S : EventSystem Site EventClass)
    (p : Frequency Site) (F : Frequency Site → ℝ) :
    (∑ out, S.forwardMass p out * F (afterEvent (S.event out.1) p out.2.2)) =
      ∑ i, S.classMass i * ∑ z, (S.event i).parentWeight z *
        ((p z).val * F (afterEvent (S.event i) p true) +
          (1 - (p z).val) * F (afterEvent (S.event i) p false)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, forwardMass, ite_true,
    Bool.false_eq_true, ite_false, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  ring

noncomputable def forwardStep (S : EventSystem Site EventClass) :
    FiniteEventStep (Frequency Site) where
  Outcome _ := EventClass × Site × Bool
  outcomeFintype _ := inferInstance
  next p out := afterEvent (S.event out.1) p out.2.2
  mass := S.forwardMass
  mass_nonneg p out := by
    unfold forwardMass
    refine mul_nonneg (mul_nonneg (S.classMass_nonneg _) ((S.event _).parentWeight_nonneg _)) ?_
    split_ifs
    · exact (p _).property.1
    · exact sub_nonneg.mpr (p _).property.2
  mass_sum p := by
    have hm := S.forwardMass_apply p (fun _ ↦ 1)
    simpa [← sum_mul, Event.parentWeight_sum, S.classMass_sum] using hm

noncomputable def backwardMass (S : EventSystem Site EventClass) (sample : List Site)
    (out : EventClass × Site × Finset (Fin sample.length)) : ℝ :=
  S.classMass out.1 * (S.event out.1).parentWeight out.2.1 *
    (S.event out.1).markWeight sample.get out.2.2

private theorem backwardMass_apply (S : EventSystem Site EventClass) (sample : List Site)
    (F : List Site → ℝ) :
    (∑ out, S.backwardMass sample out * F (ancestralSample sample out.2.1 out.2.2)) =
      ∑ i, S.classMass i * (S.event i).backward sample.get
        (fun z marked ↦ F (ancestralSample sample z marked)) := by
  simp only [Fintype.sum_prod_type, backwardMass, Event.backward, powerset_univ, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro marked _
  ring

noncomputable def backwardStep (S : EventSystem Site EventClass) : FiniteEventStep (List Site) where
  Outcome sample := EventClass × Site × Finset (Fin sample.length)
  outcomeFintype _ := inferInstance
  next sample out := ancestralSample sample out.2.1 out.2.2
  mass := S.backwardMass
  mass_nonneg sample out :=
    mul_nonneg (mul_nonneg (S.classMass_nonneg _) ((S.event _).parentWeight_nonneg _))
      ((S.event _).markWeight_nonneg sample.get _)
  mass_sum sample := by
    have hm := S.backwardMass_apply sample (fun _ ↦ 1)
    simpa [Event.backward_one, S.classMass_sum] using hm

theorem one_step_list_duality (S : EventSystem Site EventClass)
    (p : Frequency Site) (sample : List Site) :
    S.forwardStep.apply (fun q ↦ listMoment q sample) p =
      S.backwardStep.apply (listMoment p) sample := by
  change (∑ out, S.forwardMass p out * listMoment (afterEvent (S.event out.1) p out.2.2) sample) =
    ∑ out, S.backwardMass sample out * listMoment p (ancestralSample sample out.2.1 out.2.2)
  rw [S.forwardMass_apply p (fun q ↦ listMoment q sample),
    S.backwardMass_apply sample (listMoment p)]
  apply sum_congr rfl
  intro i _
  congr 1
  simp only [listMoment_ancestral_eq]
  exact event_moment_duality (S.event i) (fun x ↦ (p x).val) sample.get |> fun h ↦ by
    simpa only [Event.forward, listMoment_eq, afterEvent] using h

theorem finite_history_duality (S : EventSystem Site EventClass)
    (n : ℕ) (p : Frequency Site) (sample : List Site) :
    (S.forwardStep.apply^[n]) (fun q ↦ listMoment q sample) p =
      (S.backwardStep.apply^[n]) (listMoment p) sample :=
  FiniteEventStep.iterate_duality S.forwardStep S.backwardStep listMoment S.one_step_list_duality n p sample

noncomputable def forwardAt (S : EventSystem Site EventClass) (t : ℝ≥0)
    (F : Frequency Site → ℝ) : Frequency Site → ℝ := S.forwardStep.poisson (S.rate * t) F

noncomputable def backwardAt (S : EventSystem Site EventClass) (t : ℝ≥0)
    (F : List Site → ℝ) : List Site → ℝ := S.backwardStep.poisson (S.rate * t) F

theorem time_duality (S : EventSystem Site EventClass) (t : ℝ≥0)
    (p : Frequency Site) (sample : List Site) :
    S.forwardAt t (fun q ↦ listMoment q sample) p =
      S.backwardAt t (listMoment p) sample := by
  unfold forwardAt backwardAt FiniteEventStep.poisson
  exact integral_congr_ae (Filter.Eventually.of_forall fun n ↦ S.finite_history_duality n p sample)

theorem forwardAt_zero (S : EventSystem Site EventClass) (F : Frequency Site → ℝ)
    (p : Frequency Site) : S.forwardAt 0 F p = F p := by
  simp [forwardAt, FiniteEventStep.poisson_zero]

theorem backwardAt_zero (S : EventSystem Site EventClass) (F : List Site → ℝ)
    (sample : List Site) : S.backwardAt 0 F sample = F sample := by
  simp [backwardAt, FiniteEventStep.poisson_zero]

theorem forwardAt_add (S : EventSystem Site EventClass) (t s : ℝ≥0)
    (F : Frequency Site → ℝ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) (p : Frequency Site) :
    S.forwardAt (t + s) F p = S.forwardAt t (S.forwardAt s F) p := by
  simp only [forwardAt, mul_add]
  exact S.forwardStep.poisson_add _ _ F C hF p

theorem backwardAt_add (S : EventSystem Site EventClass) (t s : ℝ≥0)
    (F : List Site → ℝ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) (sample : List Site) :
    S.backwardAt (t + s) F sample = S.backwardAt t (S.backwardAt s F) sample := by
  simp only [backwardAt, mul_add]
  exact S.backwardStep.poisson_add _ _ F C hF sample

end EventSystem
end Rhone.Probability.SLFV
