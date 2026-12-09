/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.PoissonGeneratingFunction
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Comp
public import Rhone.MarkovChain.Process

/-! # Poissonization of a Markov kernel on a measurable state space -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

theorem DiscreteProcess.map_eval_eq_power (P : DiscreteProcess S) (x : S) (n : ℕ) :
    (P.pathLaw x).map (fun ω ↦ ω n) = (P.step ^ n) x := by
  induction n with
  | zero =>
    rw [P.map_eval_zero, pow_zero]
    rfl
  | succ n ih =>
    rw [P.map_eval_succ, ih, pow_succ']
    rfl

noncomputable def kernelPowerAt (K : Kernel S S) (x : S) : Kernel ℕ S :=
  ⟨fun n ↦ (K ^ n) x, Measurable.of_discrete⟩

noncomputable def poissonizedKernel (K : Kernel S S) (r : ℝ≥0) : Kernel S S where
  toFun x := kernelPowerAt K x ∘ₘ poissonMeasure r
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hmass : (fun x : S ↦ (kernelPowerAt K x ∘ₘ poissonMeasure r) A) =
        fun x : S ↦ ∫⁻ n, (K ^ n) x A ∂poissonMeasure r := by
      funext x
      rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
      rfl
    rw [hmass]
    have h : Measurable (fun q : S × ℕ ↦ (K ^ q.2) q.1 A) :=
      measurable_from_prod_countable_left (fun n ↦ (Kernel.measurable_coe (K ^ n) hA))
    exact h.lintegral_prod_right' (ν := poissonMeasure r)

theorem poissonizedKernel_apply (K : Kernel S S) (r : ℝ≥0) (x : S) :
    poissonizedKernel K r x = kernelPowerAt K x ∘ₘ poissonMeasure r := rfl

theorem poissonizedKernel_apply_set (K : Kernel S S) (r : ℝ≥0) (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    poissonizedKernel K r x A = ∫⁻ n, (K ^ n) x A ∂poissonMeasure r := by
  rw [poissonizedKernel_apply, Measure.bind_apply hA (Kernel.aemeasurable _)]
  rfl

instance kernelPower_isMarkov (K : Kernel S S) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (K ^ n) := by
  induction n with
  | zero =>
    change IsMarkovKernel (Kernel.id : Kernel S S)
    infer_instance
  | succ n ih =>
    let _ := ih
    rw [pow_succ]
    change IsMarkovKernel ((K ^ n) ∘ₖ K)
    infer_instance

instance poissonizedKernel_isMarkov (K : Kernel S S) [IsMarkovKernel K] (r : ℝ≥0) :
    IsMarkovKernel (poissonizedKernel K r) := by
  constructor
  intro x
  constructor
  rw [poissonizedKernel_apply_set _ _ _ MeasurableSet.univ]
  simp

@[simp] theorem poissonizedKernel_zero (K : Kernel S S) : poissonizedKernel K 0 = Kernel.id := by
  ext x A hA
  rw [poissonizedKernel_apply_set K _ _ hA, Rhone.Probability.poissonMeasure_zero_eq_dirac,
    lintegral_dirac' _ Measurable.of_discrete, pow_zero]
  rfl

theorem poissonizedKernel_add (K : Kernel S S) [IsMarkovKernel K] (r s : ℝ≥0) :
    poissonizedKernel K (r + s) = poissonizedKernel K s ∘ₖ poissonizedKernel K r := by
  ext x A hA
  rw [poissonizedKernel_apply_set K _ _ hA,
    Kernel.comp_apply' _ _ _ hA, poissonizedKernel_apply K r x]
  have hK : Measurable (fun q : S × ℕ ↦ (K ^ q.2) q.1 A) :=
    measurable_from_prod_countable_left (fun n ↦ (Kernel.measurable_coe (K ^ n) hA))
  have hM : Measurable (fun q : ℕ × ℕ ↦ (K ^ (q.1 + q.2)) x A) :=
    Measurable.of_discrete
  have hmap :
      (((poissonMeasure r).prod (poissonMeasure s)).map (fun q : ℕ × ℕ ↦ q.1 + q.2)) =
        poissonMeasure (r + s) :=
    poissonMeasure_conv_poissonMeasure r s
  rw [Measure.lintegral_bind (Kernel.aemeasurable _)
      (Kernel.measurable_coe (poissonizedKernel K s) hA).aemeasurable]
  simp_rw [poissonizedKernel_apply_set K s _ hA]
  change _ = ∫⁻ n, ∫⁻ y, ∫⁻ m, (K ^ m) y A ∂poissonMeasure s
    ∂((K ^ n) x) ∂poissonMeasure r
  rw [← hmap,
    lintegral_map (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (K ^ n) x A))
      (Measurable.of_discrete : Measurable (fun q : ℕ × ℕ ↦ q.1 + q.2)),
    lintegral_prod _ hM.aemeasurable]
  apply lintegral_congr
  intro n
  rw [lintegral_lintegral_swap hK.aemeasurable]
  exact lintegral_congr (fun m ↦ Kernel.pow_add_apply_eq_lintegral K n m x hA)

end Rhone.MarkovChain
