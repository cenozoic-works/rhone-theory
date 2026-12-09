/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumCoupledSchedules
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of conditional discrepancy for spatial event schedules -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace Rhone.Probability.SpatialLambda

variable {X A : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace A]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

private theorem measurable_parameterized_update {p : A → X → ℝ}
    (hp : Measurable (Function.uncurry p)) {e : A → EventSpec X} (he : Measurable e) (b : Bool) :
    Measurable (fun ax : A × X ↦ update (p ax.1) (e ax.1) b ax.2) := by
  have hh := measurable_hit_comp (he.comp measurable_fst) measurable_snd
  exact ((measurable_const.sub hh).mul hp).add (hh.mul_const (if b then 1 else 0))

private theorem measurable_parameterized_scheduledLeftUpdate {p : A → X → ℝ}
    (hp : Measurable (Function.uncurry p)) {e : A → EventSpec X × Bool} (he : Measurable e)
    (b : Bool) :
    Measurable (fun ax : A × X ↦ scheduledLeftUpdate (e ax.1) (p ax.1) b ax.2) := by
  unfold scheduledLeftUpdate
  have hflag : MeasurableSet {ax : A × X | (e ax.1).2 = true} :=
    measurableSet_eq_fun (he.snd.comp measurable_fst) measurable_const
  have hfun : (fun ax : A × X ↦
      (if (e ax.1).2 then update (p ax.1) (e ax.1).1 b else p ax.1) ax.2) =
      fun ax ↦ if (e ax.1).2 then update (p ax.1) (e ax.1).1 b ax.2 else p ax.1 ax.2 := by
    funext ax
    split <;> rfl
  rw [hfun]
  exact Measurable.ite hflag (measurable_parameterized_update hp he.fst b) hp

theorem measurable_scheduledDiscrepancy (events : List (A → EventSpec X × Bool))
    (hevents : ∀ e ∈ events, Measurable e) {p q : A → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun a ↦ scheduledDiscrepancy μ (events.map (fun e ↦ e a)) (p a) (q a)) := by
  induction events generalizing p q with
  | nil =>
    have hd : Measurable (fun ax : A × X ↦ p ax.1 ax.2 - q ax.1 ax.2) := hp.sub hq
    have ha : Measurable (fun ax : A × X ↦ |p ax.1 ax.2 - q ax.1 ax.2|) := by
      simpa only [Real.norm_eq_abs] using hd.norm
    exact ha.stronglyMeasurable.integral_prod_right'.measurable
  | cons e events ih =>
    have he := hevents e List.mem_cons_self
    have htail : ∀ e ∈ events, Measurable e := fun e h ↦ hevents e (List.mem_cons_of_mem _ h)
    let F (i j : Bool) (a : A) : ℝ := scheduledDiscrepancy μ (events.map (fun e ↦ e a))
      (scheduledLeftUpdate (e a) (p a) i) (update (q a) (e a).1 j)
    have hF (i j : Bool) : Measurable (F i j) :=
      ih htail (measurable_parameterized_scheduledLeftUpdate hp he i)
        (measurable_parameterized_update hq he.fst j)
    have hA : Measurable (fun ax : A × X ↦
        coupledAlleleExpectation (p ax.1 ax.2) (q ax.1 ax.2) (fun i j ↦ F i j ax.1)) := by
      have h1 : Measurable (fun ax : A × X ↦ p ax.1 ax.2) := hp
      have h2 : Measurable (fun ax : A × X ↦ q ax.1 ax.2) := hq
      unfold coupledAlleleExpectation
      exact ((((h1.min h2).mul ((hF true true).comp measurable_fst)).add
        (((h1.sub h2).max measurable_const).mul ((hF true false).comp measurable_fst))).add
        (((h2.sub h1).max measurable_const).mul ((hF false true).comp measurable_fst))).add
        ((measurable_const.sub (h1.max h2)).mul ((hF false false).comp measurable_fst))
    let κ := (parentKernel μ).comap (fun a ↦ (e a).1) he.fst
    have hm := (hA.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    simpa only [List.map_cons, scheduledDiscrepancy, coupledScheduledEvent, Kernel.comap_apply,
      κ, F] using hm

omit [BorelSpace X] [IsOpenPosMeasure μ] in
theorem scheduledDiscrepancy_nonneg (events : List (EventSpec X × Bool)) (p q : X → ℝ)
    (h₁ : ∀ x, p x ∈ Set.Icc 0 1) (h₂ : ∀ x, q x ∈ Set.Icc 0 1) :
    0 ≤ scheduledDiscrepancy μ events p q := by
  induction events generalizing p q with
  | nil => exact integral_nonneg fun x ↦ abs_nonneg _
  | cons a events ih =>
    rw [scheduledDiscrepancy, coupledScheduledEvent]
    apply integral_nonneg
    intro z
    change (0 : ℝ) ≤ coupledAlleleExpectation (p z) (q z) (fun i j ↦
      scheduledDiscrepancy μ events (scheduledLeftUpdate a p i) (update q a.1 j))
    have h (i : Bool) : ∀ x, scheduledLeftUpdate a p i x ∈ Set.Icc 0 1 := by
      unfold scheduledLeftUpdate
      split
      · exact update_mem p h₁ a.1 i
      · exact h₁
    have hni (i j : Bool) :=
      ih _ _ (h i) (update_mem q h₂ a.1 j)
    simpa only [coupledAlleleExpectation, mul_zero, add_zero] using
      (coupledAlleleExpectation_le (p z) (q z) (h₁ z) (h₂ z)
        (f := fun _ _ ↦ 0) (g := fun i j ↦
          scheduledDiscrepancy μ events (scheduledLeftUpdate a p i) (update q a.1 j)) hni)

end Rhone.Probability.SpatialLambda
