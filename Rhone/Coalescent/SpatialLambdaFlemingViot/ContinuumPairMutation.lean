/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumDuality
public import Rhone.MarkovChain.Process
public import Mathlib.Probability.ProductMeasure
public import Rhone.Coalescent.ContinuousTimeGenealogy.Marks

/-! # Finite-activity continuous-location pair coalescence and mutation -/
@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset
open Rhone.Coalescent.ContinuousTimeGenealogy
open scoped BigOperators ENNReal NNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def pairAncestorProcess : Rhone.MarkovChain.DiscreteProcess (AncestorState (Fin 2) X) where
  step := ancestorStep μ ν
  isMarkov := inferInstance

omit [BorelSpace X] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
private theorem pairStep_comp_after (n : ℕ) :
    ancestorStep (L := Fin 2) μ ν ∘ₖ ancestorAfter μ ν n =
      ancestorAfter μ ν n ∘ₖ ancestorStep μ ν := by
  induction n with
  | zero => simp [ancestorAfter]
  | succ n ih => rw [ancestorAfter, ← Kernel.comp_assoc, ih, Kernel.comp_assoc]

theorem pairAncestorProcess_map_eval (s : AncestorState (Fin 2) X) (n : ℕ) :
    ((pairAncestorProcess μ ν).pathLaw s).map (fun ω ↦ ω n) = ancestorAfter μ ν n s := by
  induction n with
  | zero => rw [Rhone.MarkovChain.DiscreteProcess.map_eval_zero, ancestorAfter, Kernel.id_apply]
  | succ n ih =>
    rw [Rhone.MarkovChain.DiscreteProcess.map_eval_succ, ih, ancestorAfter,
      ← pairStep_comp_after]
    rfl

theorem pairAncestorProcess_poisson_count (s : AncestorState (Fin 2) X) (rate t : ℝ≥0) :
    (⟨fun n ↦ ((pairAncestorProcess μ ν).pathLaw s).map (fun ω ↦ ω n),
        Measurable.of_discrete⟩ : Kernel ℕ (AncestorState (Fin 2) X)) ∘ₘ poissonMeasure (rate * t) =
      ancestryAt μ ν s rate t := by
  simp only [pairAncestorProcess_map_eval, ancestryAt]

abbrev PairTimedPath (X : Type*) := (ℕ → AncestorState (Fin 2) X) × (ℕ → ℝ)

noncomputable def pairTimedPathLaw (s : AncestorState (Fin 2) X) (rate : ℝ) :
    Measure (PairTimedPath X) :=
  ((pairAncestorProcess μ ν).pathLaw s).prod (Measure.infinitePi (fun _ : ℕ ↦ expMeasure rate))

theorem isProbabilityMeasure_pairTimedPathLaw (s : AncestorState (Fin 2) X) {rate : ℝ}
    (hrate : 0 < rate) : IsProbabilityMeasure (pairTimedPathLaw μ ν s rate) := by
  let _ : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  unfold pairTimedPathLaw
  infer_instance

noncomputable def pairCoalescenceTime (p : PairTimedPath X) : ℝ≥0∞ :=
  ⨅ n : ℕ, if (p.1 n).1.card ≤ 1 then ∑ k ∈ range n, ENNReal.ofReal (p.2 k) else ⊤

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_pairCoalescenceTime : Measurable (pairCoalescenceTime (X := X)) := by
  unfold pairCoalescenceTime
  apply Measurable.iInf
  intro n
  have hcard : Measurable (fun p : PairTimedPath X ↦ (p.1 n).1.card) :=
    (Measurable.of_discrete : Measurable (Finset.card : Finset (Fin 2) → ℕ)).comp
      (measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst))
  exact Measurable.ite (measurableSet_le hcard measurable_const)
    (Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp measurable_snd).ennreal_ofReal)
    measurable_const

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem pairCoalescenceTime_eq_first (p : PairTimedPath X) (n : ℕ)
    (hn : (p.1 n).1.card ≤ 1) (hfirst : ∀ k < n, 1 < (p.1 k).1.card) :
    pairCoalescenceTime p = ∑ k ∈ range n, ENNReal.ofReal (p.2 k) := by
  unfold pairCoalescenceTime
  apply le_antisymm
  · simpa only [ite_eq_left hn] using
      (iInf_le (fun j : ℕ ↦ if (p.1 j).1.card ≤ 1 then
        ∑ k ∈ range j, ENNReal.ofReal (p.2 k) else ⊤) n)
  · apply le_iInf
    intro j
    split_ifs with hj
    · have hnj : n ≤ j := le_of_not_gt fun hjn ↦ (not_le_of_gt (hfirst j hjn)) hj
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnj) fun _ _ _ ↦ bot_le
    · exact le_top

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem pairCoalescenceTime_eq_top_of_no_merge (p : PairTimedPath X)
    (h : ∀ k, 1 < (p.1 k).1.card) : pairCoalescenceTime p = ⊤ := by
  simp [pairCoalescenceTime, not_le_of_gt (h _)]

def pairMutationSurvives (t : ℝ≥0∞) : Set (PairTimedPath X × (ℝ × ℝ)) :=
  {p | (pairCoalescenceTime p.1 ≠ ⊤ ∧ pairCoalescenceTime p.1 ≤ t) ∧
    pairCoalescenceTime p.1 < ENNReal.ofReal p.2.1 ∧
    pairCoalescenceTime p.1 < ENNReal.ofReal p.2.2}

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurableSet_pairMutationSurvives (t : ℝ≥0∞) :
    MeasurableSet (pairMutationSurvives (X := X) t) :=
  ((measurableSet_eq_fun (measurable_pairCoalescenceTime.comp measurable_fst) measurable_const).compl.inter
    (measurableSet_le (measurable_pairCoalescenceTime.comp measurable_fst) measurable_const)).inter
    ((measurableSet_lt (measurable_pairCoalescenceTime.comp measurable_fst)
      (measurable_fst.comp measurable_snd).ennreal_ofReal).inter
      (measurableSet_lt (measurable_pairCoalescenceTime.comp measurable_fst)
        (measurable_snd.comp measurable_snd).ennreal_ofReal))

theorem pair_mutation_coalescence_identity (s : AncestorState (Fin 2) X)
    {rate m : ℝ} (hrate : 0 < rate) (hm : 0 < m) (t : ℝ≥0∞) :
    ((pairTimedPathLaw μ ν s rate).prod ((expMeasure m).prod (expMeasure m)))
        (pairMutationSurvives t) =
      ∫⁻ p, (if pairCoalescenceTime p ≠ ⊤ ∧ pairCoalescenceTime p ≤ t then
        ENNReal.ofReal (Real.exp (-(2 * m * (pairCoalescenceTime p).toReal))) else 0)
        ∂pairTimedPathLaw μ ν s rate := by
  let _ : IsProbabilityMeasure (expMeasure m) := isProbabilityMeasure_expMeasure hm
  let _ : IsProbabilityMeasure (pairTimedPathLaw μ ν s rate) :=
    isProbabilityMeasure_pairTimedPathLaw μ ν s hrate
  rw [Measure.prod_apply (measurableSet_pairMutationSurvives t)]
  apply lintegral_congr
  intro p
  by_cases hp : pairCoalescenceTime p ≠ ⊤ ∧ pairCoalescenceTime p ≤ t
  · have hof : ENNReal.ofReal (pairCoalescenceTime p).toReal = pairCoalescenceTime p :=
      ENNReal.ofReal_toReal hp.1
    have hlt (u : ℝ) :
        pairCoalescenceTime p < ENNReal.ofReal u ↔ (pairCoalescenceTime p).toReal < u := by
      calc
        _ ↔ ENNReal.ofReal (pairCoalescenceTime p).toReal < ENNReal.ofReal u := by rw [hof]
        _ ↔ _ := ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg
    have hfiber : (Prod.mk p) ⁻¹' pairMutationSurvives t =
        Set.Ioi (pairCoalescenceTime p).toReal ×ˢ Set.Ioi (pairCoalescenceTime p).toReal := by
      ext q
      change ((pairCoalescenceTime p ≠ ⊤ ∧ pairCoalescenceTime p ≤ t) ∧
        pairCoalescenceTime p < ENNReal.ofReal q.1 ∧
        pairCoalescenceTime p < ENNReal.ofReal q.2) ↔
        (pairCoalescenceTime p).toReal < q.1 ∧ (pairCoalescenceTime p).toReal < q.2
      exact ⟨fun h ↦ ⟨(hlt _).mp h.2.1, (hlt _).mp h.2.2⟩,
        fun h ↦ ⟨hp, (hlt _).mpr h.1, (hlt _).mpr h.2⟩⟩
    rw [ite_eq_left hp, hfiber, Measure.prod_prod, expMeasure_Ioi hm ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; ring
  · have hfiber : (Prod.mk p) ⁻¹' pairMutationSurvives t = ∅ := by
      ext q
      simp only [Set.mem_preimage, pairMutationSurvives, Set.mem_ofPred_eq, hp, false_and, Set.mem_empty_iff_false]
    rw [ite_eq_right hp, hfiber, measure_empty]

theorem pair_mutation_identity (s : AncestorState (Fin 2) X)
    {rate m : ℝ} (hrate : 0 < rate) (hm : 0 < m) :
    ((pairTimedPathLaw μ ν s rate).prod ((expMeasure m).prod (expMeasure m)))
        (pairMutationSurvives ⊤) =
      ∫⁻ p, (if pairCoalescenceTime p = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-(2 * m * (pairCoalescenceTime p).toReal))))
        ∂pairTimedPathLaw μ ν s rate := by
  rw [pair_mutation_coalescence_identity μ ν s hrate hm]
  apply lintegral_congr
  intro p
  by_cases hp : pairCoalescenceTime p = ⊤ <;> simp [hp]

end Rhone.Probability.SpatialLambda
