/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.PoissonKernelPairLaw

/-! # Integer-time transitions against earlier events -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open Rhone.Probability
open scoped ENNReal NNReal

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

theorem DiscreteProcess.setIntegral_eval_add_past (P : DiscreteProcess S) (x : S)
    (n k : ℕ) {B : Set (ℕ → S)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] B) {g : S → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    (∫ ω in B, g (ω (n + k)) ∂P.pathLaw x) =
      ∫ ω in B, ∫ z, g z ∂(P.step ^ k) (ω n) ∂P.pathLaw x := by
  induction k generalizing g M with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    have hdir (y : S) : ∫ z, g z ∂((1 : Kernel S S) y) = g y := by
      change ∫ z, g z ∂Kernel.id y = _
      rw [Kernel.id_apply, integral_dirac' _ y hg.stronglyMeasurable]
    simp_rw [hdir]
  | succ k ih =>
    have hfilt : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) (n + k)]
        B := Filtration.piLE.mono (Nat.le_add_right _ _) B hB
    rw [Nat.add_succ, P.setIntegral_eval_succ x (n + k) hg hM hfilt]
    have hmeas : Measurable (fun y ↦ ∫ z, g z ∂P.step y) :=
      (hg.stronglyMeasurable.integral_kernel).measurable
    have hbound (y : S) : |∫ z, g z ∂P.step y| ≤ M := by
      simpa only [← Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := P.step y)
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs (g z)).trans_le (hM z)))
    rw [ih hmeas hbound]
    apply setIntegral_congr_fun (Filtration.piLE.le n B hB)
    intro ω _
    let y := ω n
    rw [pow_succ']
    have hint : Integrable g ((P.step ∘ₖ (P.step ^ k)) y) :=
      Integrable.of_bound hg.aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ (Real.norm_eq_abs (g z)).trans_le (hM z))
    exact (Kernel.integral_comp (η := P.step) (κ := P.step ^ k) (a := y) hint).symm

theorem DiscreteProcess.lintegral_eval_add_past (P : DiscreteProcess S) (x : S)
    (n k : ℕ) {B : Set (ℕ → S)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] B)
    {A : Set S} (hA : MeasurableSet A) :
    (P.pathLaw x) ((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' A ∩ B) =
      ∫⁻ ω in B, (P.step ^ k) (ω n) A ∂P.pathLaw x := by
  let g : S → ℝ := A.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hA
  have hM (y : S) : |g y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [g, hy]
  have hi := P.setIntegral_eval_add_past x n k hB hg hM
  have hpre : MeasurableSet ((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' A) :=
    (measurable_pi_apply (n + k)) hA
  have findicator : (fun ω : ℕ → S ↦ g (ω (n + k))) =
      ((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases h : ω (n + k) ∈ A <;> simp [Set.indicator, g, h]
  have hr (ω : ℕ → S) : (∫ z, g z ∂(P.step ^ k) (ω n)) =
      ((P.step ^ k) (ω n) A).toReal := by
    rw [integral_indicator hA, setIntegral_const]
    simp [measureReal_def]
  rw [findicator, integral_indicator hpre, setIntegral_const, measureReal_def,
    Measure.restrict_apply hpre, smul_eq_mul, mul_one] at hi
  simp_rw [hr] at hi
  have hmf : Measurable (fun ω : ℕ → S ↦ (P.step ^ k) (ω n) A) :=
    (Kernel.measurable_coe (P.step ^ k) hA).comp (measurable_pi_apply n)
  rw [integral_toReal hmf.aemeasurable
      (Eventually.of_forall fun ω ↦ measure_lt_top ((P.step ^ k) (ω n)) A)] at hi
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).mp hi
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂P.pathLaw x := lintegral_mono fun ω ↦ prob_le_one
    _ < ⊤ := by rw [lintegral_const, one_mul]; exact measure_lt_top _ _

end Rhone.MarkovChain
