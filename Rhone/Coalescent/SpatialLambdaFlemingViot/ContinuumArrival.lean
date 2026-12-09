/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.ExponentialArrivalCount
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumPairMutation

/-! # Continuous-location pair ancestry at its own arrival clock -/
@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

theorem pairTimedPath_map_count (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) (t : ℝ≥0) :
    (pairTimedPathLaw μ ν s (r : ℝ)).map
        (Prod.map id (exponentialArrivalCount (t : ℝ))) =
      ((pairAncestorProcess μ ν).pathLaw s).prod (poissonMeasure (r * t)) := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  change (((pairAncestorProcess μ ν).pathLaw s).prod (exponentialClock r)).map
      (Prod.map id (exponentialArrivalCount (t : ℝ))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_exponentialArrivalCount _),
    Measure.map_id, map_exponentialArrivalCount hr]

noncomputable def pairAtArrivalTime (t : ℝ≥0) (p : PairTimedPath X) : AncestorState (Fin 2) X :=
  p.1 (exponentialArrivalCount (t : ℝ) p.2)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_pairAtArrivalTime (t : ℝ≥0) : Measurable (pairAtArrivalTime (X := X) t) := by
  have heval : Measurable (fun q : (ℕ → AncestorState (Fin 2) X) × ℕ ↦ q.1 q.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  exact heval.comp (measurable_fst.prodMk ((measurable_exponentialArrivalCount _).comp measurable_snd))

theorem pairTimedPath_map_atArrivalTime (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) (t : ℝ≥0) :
    (pairTimedPathLaw μ ν s (r : ℝ)).map (pairAtArrivalTime t) = ancestryAt μ ν s r t := by
  have heval : Measurable (fun q : (ℕ → AncestorState (Fin 2) X) × ℕ ↦ q.1 q.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  have hpair : Measurable (Prod.map (id : (ℕ → AncestorState (Fin 2) X) → _)
        (exponentialArrivalCount (t : ℝ))) :=
    measurable_id.prodMap (measurable_exponentialArrivalCount _)
  rw [show pairAtArrivalTime (X := X) t =
      (fun q : (ℕ → AncestorState (Fin 2) X) × ℕ ↦ q.1 q.2) ∘
        Prod.map id (exponentialArrivalCount (t : ℝ)) from rfl,
    ← Measure.map_map heval hpair, pairTimedPath_map_count μ ν s hr t,
    ← pairAncestorProcess_poisson_count μ ν s r t]
  ext A hA
  rw [Measure.map_apply heval hA, Measure.prod_apply_symm (heval hA), Measure.bind_apply hA (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro n
  exact (Measure.map_apply (measurable_pi_apply n) hA).symm

omit [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem pairCoalescenceTime_le_iff_arrival (p : PairTimedPath X) (t : ℝ≥0)
    (hw : ∀ k, 0 ≤ p.2 k)
    (hcount : p.2 ∈ exponentialCountEvent (t : ℝ) (exponentialArrivalCount (t : ℝ) p.2)) :
    pairCoalescenceTime p ≤ ENNReal.ofReal (t : ℝ) ↔
      ∃ n ≤ exponentialArrivalCount (t : ℝ) p.2, (p.1 n).1.card ≤ 1 := by
  have hmono : Monotone (exponentialArrival p.2) :=
    fun i j h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ ↦ hw k
  by_cases hex : ∃ n, (p.1 n).1.card ≤ 1
  · have hfirst : ∀ k < Nat.find hex, 1 < (p.1 k).1.card :=
      fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk)
    rw [pairCoalescenceTime_eq_first _ _ (Nat.find_spec hex) hfirst,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw k), ENNReal.ofReal_le_ofReal_iff t.coe_nonneg]
    change exponentialArrival p.2 (Nat.find hex) ≤ (t : ℝ) ↔ _
    refine ⟨fun h ↦ ⟨Nat.find hex, ?_, Nat.find_spec hex⟩, ?_⟩
    · by_contra! hlate
      exact (not_le_of_gt hcount.2) ((hmono (Nat.succ_le_of_lt hlate)).trans h)
    · rintro ⟨n, hn, hnmerge⟩
      exact (hmono ((Nat.find_min' hex hnmerge).trans hn)).trans hcount.1
  · have hnone : ∀ k, 1 < (p.1 k).1.card := fun k ↦ lt_of_not_ge fun h ↦ hex ⟨k, h⟩
    rw [pairCoalescenceTime_eq_top_of_no_merge p hnone]
    constructor
    · exact fun h ↦ (ENNReal.ofReal_ne_top (top_le_iff.mp h)).elim
    · rintro ⟨n, _, hn⟩
      exact (hex ⟨n, hn⟩).elim

theorem pairCoalescenceTime_ae_iff_arrival (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) :
    ∀ᵐ p ∂pairTimedPathLaw μ ν s (r : ℝ), ∀ t : ℝ≥0,
      pairCoalescenceTime p ≤ ENNReal.ofReal (t : ℝ) ↔
        ∃ n ≤ exponentialArrivalCount (t : ℝ) p.2, (p.1 n).1.card ≤ 1 := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  change ∀ᵐ p ∂(((pairAncestorProcess μ ν).pathLaw s).prod (exponentialClock r)), _
  filter_upwards [
    Measure.quasiMeasurePreserving_snd.ae (ae_exponentialClock_nonneg (r : ℝ)),
    Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_all_brackets hr)] with p hw hbracket
  exact fun t ↦ pairCoalescenceTime_le_iff_arrival p t hw (hbracket t)

theorem pair_same_clock_time_duality (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) (t : ℝ≥0) :
    (∫⁻ f : Fin 2 → ℝ, ENNReal.ofReal (∏ i ∈ s.1, f i) ∂forwardObservation μ ν p s.2 r t) =
      ∫⁻ path, ENNReal.ofReal (activeMoment p (pairAtArrivalTime t path))
        ∂pairTimedPathLaw μ ν s (r : ℝ) := by
  rw [poisson_time_duality μ ν p hp hp01 s r t, ← pairTimedPath_map_atArrivalTime μ ν s hr t,
    lintegral_map (measurable_activeMoment p hp).ennreal_ofReal (measurable_pairAtArrivalTime t)]

end Rhone.Probability.SpatialLambda
