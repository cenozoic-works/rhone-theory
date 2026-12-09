/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init.Data.Rat.Lemmas
import Init.Data.List.Lemmas

/-! # Finite record likelihood and observation -/
@[expose] public section

namespace Rhone.Probability.FiniteRecordLikelihood

structure Stage (Outcome : Type) where
  support : List Outcome
  mass : List Outcome → Outcome → Rat

def records {Outcome : Type} : List (Stage Outcome) → List (List Outcome)
  | [] => [[]]
  | stage :: rest => stage.support.flatMap fun x => (records rest).map (x :: ·)

def likelihood {Outcome : Type} (history : List Outcome) :
    List (Stage Outcome) → List Outcome → Rat
  | [], [] => 1
  | stage :: rest, x :: xs => stage.mass history x * likelihood (x :: history) rest xs
  | _, _ => 0

def Normalized {Outcome : Type} (stage : Stage Outcome) : Prop :=
  ∀ history, (stage.support.map (stage.mass history)).sum = 1

def Nonnegative {Outcome : Type} (stage : Stage Outcome) : Prop :=
  ∀ history x, 0 ≤ stage.mass history x

private theorem sum_map_scale {α : Type} (f : α → Rat) (c : Rat) (xs : List α) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero]
  | cons x xs ih => simp [ih, Rat.mul_add]

private theorem sum_map_flatMap {α β : Type} (g : α → List β) (f : β → Rat)
    (xs : List α) : ((xs.flatMap g).map f).sum =
      (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Source: grinstead_snell1997, sec. 4.1. -/
theorem sum_likelihood_eq_one {Outcome : Type} (stages : List (Stage Outcome))
    (h : ∀ stage ∈ stages, Normalized stage) (history : List Outcome) :
    ((records stages).map (likelihood history stages)).sum = 1 := by
  induction stages generalizing history with
  | nil => simp [records, likelihood, Rat.add_zero]
  | cons stage rest ih =>
    have hrest : ∀ s ∈ rest, Normalized s :=
      fun s hs => h s (List.mem_cons_of_mem _ hs)
    rw [records, sum_map_flatMap]
    simp only [List.map_map]
    have pointwise : (fun x =>
        ((records rest).map (likelihood history (stage :: rest) ∘ (x :: ·))).sum)
        = stage.mass history := by
      funext x
      change ((records rest).map fun xs =>
        stage.mass history x * likelihood (x :: history) rest xs).sum = stage.mass history x
      rw [sum_map_scale, ih hrest (x :: history), Rat.mul_one]
    rw [pointwise]
    exact h stage List.mem_cons_self history

theorem likelihood_nonnegative {Outcome : Type} (stages : List (Stage Outcome))
    (h : ∀ stage ∈ stages, Nonnegative stage) (history xs : List Outcome) :
    0 ≤ likelihood history stages xs := by
  induction stages generalizing history xs with
  | nil => cases xs <;> simp only [likelihood] <;> decide
  | cons stage rest ih =>
    cases xs with
    | nil =>
      simp only [likelihood]
      decide
    | cons x xs =>
      exact Rat.mul_nonneg (h stage List.mem_cons_self history x)
        (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) (x :: history) xs)

def normalizer {Outcome : Type} (reference : Stage Outcome)
    (weight : List Outcome → Outcome → Rat) (history : List Outcome) : Rat :=
  (reference.support.map fun x => reference.mass history x * weight history x).sum

def tilt {Outcome : Type} (reference : Stage Outcome)
    (weight : List Outcome → Outcome → Rat) : Stage Outcome where
  support := reference.support
  mass history x :=
    reference.mass history x * (weight history x / normalizer reference weight history)

theorem tilt_normalized {Outcome : Type} (reference : Stage Outcome)
    (weight : List Outcome → Outcome → Rat)
    (h : ∀ history, normalizer reference weight history ≠ 0) :
    Normalized (tilt reference weight) := by
  intro history
  change (reference.support.map fun x =>
    reference.mass history x * (weight history x / normalizer reference weight history)).sum = 1
  have pointwise : (fun x =>
      reference.mass history x * (weight history x / normalizer reference weight history))
      = (fun x => (normalizer reference weight history)⁻¹ *
        (reference.mass history x * weight history x)) := by
    funext x
    rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm]
  rw [pointwise, sum_map_scale, ← normalizer]
  exact Rat.inv_mul_cancel _ (h history)

theorem tilt_nonnegative {Outcome : Type} (reference : Stage Outcome)
    (weight : List Outcome → Outcome → Rat) (hRef : Nonnegative reference)
    (hWeight : ∀ history x, 0 ≤ weight history x)
    (hNormalizer : ∀ history, 0 < normalizer reference weight history) :
    Nonnegative (tilt reference weight) := by
  intro history x
  change 0 ≤ reference.mass history x * (weight history x / normalizer reference weight history)
  rw [Rat.div_def]
  exact Rat.mul_nonneg (hRef history x) (Rat.mul_nonneg (hWeight history x)
    (Rat.le_of_lt (Rat.inv_pos.mpr (hNormalizer history))))

def factorStage {Outcome : Type} (reference : Stage Outcome)
    (weight : List Outcome → Outcome → Rat) : Stage Outcome where
  support := reference.support
  mass history x := weight history x / normalizer reference weight history

theorem tilt_likelihood_factor {Outcome : Type}
    (steps : List (Stage Outcome × (List Outcome → Outcome → Rat)))
    (history xs : List Outcome) :
    likelihood history (steps.map fun p => tilt p.1 p.2) xs =
      likelihood history (steps.map Prod.fst) xs *
        likelihood history (steps.map fun p => factorStage p.1 p.2) xs := by
  induction steps generalizing history xs with
  | nil => cases xs <;> simp [likelihood, Rat.mul_one] <;> decide
  | cons step rest ih =>
    cases xs with
    | nil => simp [likelihood]
    | cons x xs =>
      rw [List.map_cons, List.map_cons, List.map_cons, likelihood, likelihood, likelihood, ih]
      have left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
        rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
      simp only [tilt, factorStage, Rat.mul_assoc, left_comm, Rat.mul_comm]

theorem likelihood_ratio_eq_factor {Outcome : Type}
    (steps : List (Stage Outcome × (List Outcome → Outcome → Rat)))
    (history xs : List Outcome)
    (h : likelihood history (steps.map Prod.fst) xs ≠ 0) :
    likelihood history (steps.map fun p => tilt p.1 p.2) xs /
      likelihood history (steps.map Prod.fst) xs =
        likelihood history (steps.map fun p => factorStage p.1 p.2) xs := by
  rw [tilt_likelihood_factor]
  rw [Rat.mul_comm (likelihood history (steps.map Prod.fst) xs)]
  exact Rat.mul_div_cancel h

private theorem tilt_records {Outcome : Type}
    (steps : List (Stage Outcome × (List Outcome → Outcome → Rat))) :
    records (steps.map fun p => tilt p.1 p.2) = records (steps.map Prod.fst) := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.map_cons, records]
    rw [ih]
    rfl

theorem reference_weighted_factor_eq_one {Outcome : Type}
    (steps : List (Stage Outcome × (List Outcome → Outcome → Rat)))
    (h : ∀ step ∈ steps, ∀ history, normalizer step.1 step.2 history ≠ 0)
    (history : List Outcome) :
    ((records (steps.map Prod.fst)).map fun xs =>
      likelihood history (steps.map Prod.fst) xs *
        likelihood history (steps.map fun p => factorStage p.1 p.2) xs).sum = 1 := by
  have hn : ∀ stage ∈ steps.map (fun p => tilt p.1 p.2), Normalized stage := by
    intro stage hstage
    obtain ⟨step, hs, rfl⟩ := List.mem_map.mp hstage
    exact tilt_normalized step.1 step.2 (h step hs)
  have total := sum_likelihood_eq_one _ hn history
  rw [tilt_records steps] at total
  have pointwise : likelihood history (steps.map fun p => tilt p.1 p.2) =
      (fun xs => likelihood history (steps.map Prod.fst) xs *
        likelihood history (steps.map fun p => factorStage p.1 p.2) xs) :=
    funext (tilt_likelihood_factor steps history)
  rw [pointwise] at total
  exact total

def eventMass {Input : Type} (inputs : List Input) (mass : Input → Rat)
    (event : Input → Bool) : Rat :=
  ((inputs.filter event).map mass).sum

def observedEventMass {Input Observed : Type} (inputs : List Input)
    (mass : Input → Rat) (observe : Input → Observed) (event : Observed → Bool) : Rat :=
  eventMass inputs mass (event ∘ observe)

def conditionedMass {Input : Type} (inputs : List Input) (reference : Input → Rat)
    (event : Input → Bool) (x : Input) : Rat :=
  if event x then reference x / eventMass inputs reference event else 0

/-- Source: grinstead_snell1997, sec. 4.1. -/
theorem conditioned_event_mass_eq_one {Input : Type} (inputs : List Input)
    (reference : Input → Rat) (event : Input → Bool)
    (h : eventMass inputs reference event ≠ 0) :
    eventMass inputs (conditionedMass inputs reference event) event = 1 := by
  unfold eventMass at ⊢
  rw [List.map_congr_left (g := fun x => (eventMass inputs reference event)⁻¹ * reference x)]
  · rw [sum_map_scale]
    exact Rat.inv_mul_cancel _ h
  · intro x hx
    rw [conditionedMass, ite_eq_left (List.mem_filter.mp hx).2, Rat.div_def, Rat.mul_comm]

theorem event_ratio_eq_weighted_average {Input : Type} (inputs : List Input)
    (reference alternative factor : Input → Rat)
    (h : ∀ x, alternative x = reference x * factor x) (event : Input → Bool) :
    eventMass inputs alternative event / eventMass inputs reference event =
      eventMass inputs (fun x => conditionedMass inputs reference event x * factor x) event := by
  have hm : ((inputs.filter event).map fun x =>
      conditionedMass inputs reference event x * factor x) =
      ((inputs.filter event).map fun x =>
        (eventMass inputs reference event)⁻¹ * alternative x) := by
    apply List.map_congr_left
    intro x hx
    rw [conditionedMass, ite_eq_left (List.mem_filter.mp hx).2, Rat.div_def,
      Rat.mul_comm (reference x), Rat.mul_assoc, h]
  change eventMass inputs alternative event / eventMass inputs reference event =
    ((inputs.filter event).map fun x => conditionedMass inputs reference event x * factor x).sum
  rw [hm, sum_map_scale, Rat.div_def, Rat.mul_comm]
  rfl

/-- Source: grinstead_snell1997, sec. 4.1. -/
theorem observed_likelihood_ratio_eq_weighted_average
    {Outcome Observed : Type} [DecidableEq Observed]
    (steps : List (Stage Outcome × (List Outcome → Outcome → Rat)))
    (history : List Outcome) (observe : List Outcome → Observed) (y : Observed) :
    let inputs := records (steps.map Prod.fst)
    let reference := likelihood history (steps.map Prod.fst)
    let alternative := likelihood history (steps.map fun p => tilt p.1 p.2)
    let factor := likelihood history (steps.map fun p => factorStage p.1 p.2)
    let fibre := (fun x => decide (x = y)) ∘ observe
    observedEventMass inputs alternative observe (fun x => decide (x = y)) /
        observedEventMass inputs reference observe (fun x => decide (x = y)) =
      eventMass inputs (fun xs => conditionedMass inputs reference fibre xs * factor xs) fibre :=
  event_ratio_eq_weighted_average _ _ _ _ (tilt_likelihood_factor steps history) _

def stochasticObservationMass {Input Observed : Type} (inputs : List Input)
    (mass : Input → Rat) (kernel : Input → Observed → Rat) (y : Observed) : Rat :=
  eventMass inputs (fun x => mass x * kernel x y) (fun _ => true)

def posteriorMass {Input Observed : Type} (inputs : List Input)
    (reference : Input → Rat) (kernel : Input → Observed → Rat)
    (y : Observed) (x : Input) : Rat :=
  conditionedMass inputs (fun z => reference z * kernel z y) (fun _ => true) x

private theorem eventMass_all {Input : Type} (inputs : List Input) (mass : Input → Rat) :
    eventMass inputs mass (fun _ => true) = (inputs.map mass).sum := by
  rw [eventMass, List.filter_eq_self.mpr (by intros; rfl)]

private theorem sum_map_add {α : Type} (f g : α → Rat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have left_comm (a b c : Rat) : a + (b + c) = b + (a + c) := by
      rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]
    simp only [Rat.add_assoc, left_comm]

private theorem sum_map_zero {α : Type} (xs : List α) :
    (xs.map fun _ => (0 : Rat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Rat.zero_add]

private theorem sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    (ys.map fun y => (xs.map fun x => f x y).sum).sum =
      (xs.map fun x => (ys.map (f x)).sum).sum := by
  induction xs with
  | nil => exact sum_map_zero ys
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add, ih]

theorem stochastic_observation_total {Input Observed : Type}
    (inputs : List Input) (outputs : List Observed)
    (mass : Input → Rat) (kernel : Input → Observed → Rat)
    (h : ∀ x ∈ inputs, (outputs.map (kernel x)).sum = 1) :
    (outputs.map (stochasticObservationMass inputs mass kernel)).sum = (inputs.map mass).sum := by
  have unfoldMass : stochasticObservationMass inputs mass kernel =
      (fun y => (inputs.map fun x => mass x * kernel x y).sum) :=
    funext (fun y => eventMass_all inputs _)
  rw [unfoldMass, sum_map_swap]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [sum_map_scale, h x hx, Rat.mul_one]

private theorem sum_map_nonnegative {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    exact Rat.add_nonneg (h x List.mem_cons_self) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem stochastic_observation_nonnegative {Input Observed : Type} (inputs : List Input)
    (mass : Input → Rat) (kernel : Input → Observed → Rat) (y : Observed)
    (h : ∀ x ∈ inputs, 0 ≤ mass x * kernel x y) :
    0 ≤ stochasticObservationMass inputs mass kernel y := by
  rw [stochasticObservationMass, eventMass_all]
  exact sum_map_nonnegative inputs _ h

theorem posterior_mass_nonnegative {Input Observed : Type} (inputs : List Input)
    (reference : Input → Rat) (kernel : Input → Observed → Rat) (y : Observed)
    (h : ∀ x ∈ inputs, 0 ≤ reference x * kernel x y)
    (hne : stochasticObservationMass inputs reference kernel y ≠ 0)
    (x : Input) (hx : x ∈ inputs) :
    0 ≤ posteriorMass inputs reference kernel y x := by
  have hp := Rat.lt_iff_le_and_ne.mpr
    ⟨stochastic_observation_nonnegative inputs reference kernel y h, Ne.symm hne⟩
  change 0 ≤ (reference x * kernel x y) / stochasticObservationMass inputs reference kernel y
  rw [Rat.div_def]
  exact Rat.mul_nonneg (h x hx) (Rat.le_of_lt (Rat.inv_pos.mpr hp))

private theorem mass_eq_zero_of_sum_eq_zero {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) (hz : (xs.map f).sum = 0) (x : α) (hx : x ∈ xs) :
    f x = 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have hn : ∀ z ∈ xs, 0 ≤ f z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have ha : 0 ≤ f a := h a List.mem_cons_self
    have hb := sum_map_nonnegative xs f hn
    have he : f a + (xs.map f).sum = 0 := hz
    have ha0 : f a = 0 := by
      apply Rat.le_antisymm _ ha
      have hle := (Rat.add_le_add_left (c := f a)).mpr hb
      rwa [Rat.add_zero, he] at hle
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha0
    · rw [ha0, Rat.zero_add] at he
      exact ih hn he hx

theorem stochastic_observation_zero {Input Observed : Type} (inputs : List Input)
    (reference alternative factor : Input → Rat) (kernel : Input → Observed → Rat)
    (y : Observed) (hf : ∀ x, alternative x = reference x * factor x)
    (hn : ∀ x ∈ inputs, 0 ≤ reference x * kernel x y)
    (hz : stochasticObservationMass inputs reference kernel y = 0) :
    stochasticObservationMass inputs alternative kernel y = 0 ∧
      ∀ x, posteriorMass inputs reference kernel y x = 0 := by
  have hsum : (inputs.map fun x => reference x * kernel x y).sum = 0 := by
    rw [stochasticObservationMass, eventMass_all] at hz
    exact hz
  constructor
  · rw [stochasticObservationMass, eventMass_all]
    have hm := List.map_congr_left (l := inputs) (g := fun _ => (0 : Rat)) (fun x hx => by
      change alternative x * kernel x y = 0
      rw [hf, Rat.mul_assoc, Rat.mul_comm (factor x), ← Rat.mul_assoc,
        mass_eq_zero_of_sum_eq_zero inputs _ hn hsum x hx, Rat.zero_mul])
    rw [hm]
    exact sum_map_zero inputs
  · intro x
    change (reference x * kernel x y) / stochasticObservationMass inputs reference kernel y = 0
    simp [hz, Rat.div_def, Rat.mul_zero]

/-- Source: grinstead_snell1997, sec. 4.1. -/
theorem stochastic_observation_ratio_eq_posterior_average {Input Observed : Type}
    (inputs : List Input) (reference alternative factor : Input → Rat)
    (kernel : Input → Observed → Rat) (y : Observed)
    (hf : ∀ x, alternative x = reference x * factor x)
    (h : stochasticObservationMass inputs reference kernel y ≠ 0) :
    (inputs.map (posteriorMass inputs reference kernel y)).sum = 1 ∧
      stochasticObservationMass inputs alternative kernel y /
          stochasticObservationMass inputs reference kernel y =
        (inputs.map fun x => posteriorMass inputs reference kernel y x * factor x).sum := by
  constructor
  · rw [← eventMass_all]
    exact conditioned_event_mass_eq_one inputs _ _ h
  · rw [← eventMass_all]
    apply event_ratio_eq_weighted_average
    intro x
    rw [hf, Rat.mul_assoc, Rat.mul_comm (factor x), ← Rat.mul_assoc]

theorem stochastic_record_ratio_eq_posterior_average {Outcome Observed : Type}
    (steps : List (Stage Outcome × (List Outcome → Outcome → Rat)))
    (history : List Outcome) (kernel : List Outcome → Observed → Rat) (y : Observed) :
    let inputs := records (steps.map Prod.fst)
    let reference := likelihood history (steps.map Prod.fst)
    let alternative := likelihood history (steps.map fun p => tilt p.1 p.2)
    let factor := likelihood history (steps.map fun p => factorStage p.1 p.2)
    stochasticObservationMass inputs reference kernel y ≠ 0 →
      (inputs.map (posteriorMass inputs reference kernel y)).sum = 1 ∧
        stochasticObservationMass inputs alternative kernel y /
            stochasticObservationMass inputs reference kernel y =
          (inputs.map fun xs => posteriorMass inputs reference kernel y xs * factor xs).sum :=
  stochastic_observation_ratio_eq_posterior_average _ _ _ _ _ _
    (tilt_likelihood_factor steps history)

end Rhone.Probability.FiniteRecordLikelihood
