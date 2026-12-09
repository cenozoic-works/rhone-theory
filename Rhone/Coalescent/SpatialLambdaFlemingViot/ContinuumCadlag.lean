/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumArrival
public import Rhone.MarkovChain.PathConvergence.HalfLineCadlagLaws

/-! # A càdlàg law for the finite-activity continuum pair ancestry -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open Rhone.MarkovChain
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

def pairClockGood (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∀ k : ℕ, w ∈ exponentialCountEvent (k : ℝ)
    (exponentialArrivalCount (k : ℝ) w)

theorem measurableSet_pairClockGood : MeasurableSet {w | pairClockGood w} := by
  rw [show {w | pairClockGood w} =
    (⋂ k : ℕ, {w : ℕ → ℝ | 0 ≤ w k}) ∩
      ⋂ k : ℕ, ⋃ n : ℕ, exponentialArrivalCount (k : ℝ) ⁻¹' {n} ∩
        exponentialCountEvent (k : ℝ) n by
      ext w; simp [pairClockGood]]
  exact (MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦
      (((measurable_exponentialArrivalCount (k : ℝ)) (measurableSet_singleton n))).inter
        (measurableSet_exponentialCountEvent (k : ℝ) n))

theorem exponentialClock_ae_pairClockGood {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ w ∂exponentialClock r, pairClockGood w := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  filter_upwards [ae_exponentialClock_nonneg (r : ℝ), exponentialArrivalCount_ae_all_brackets hr]
    with w hw hbracket
  exact ⟨hw, fun k ↦ hbracket (k : ℝ≥0)⟩

private theorem arrivalCount_eq_of_bracket {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {t : ℝ} {n : ℕ} (hn : w ∈ exponentialCountEvent t n) :
    exponentialArrivalCount t w = n := by
  unfold exponentialArrivalCount
  rcases Nat.find_spec (exists_countIndexPredicate t w) with h | h
  · have hmono : Monotone (exponentialArrival w) :=
      fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ ↦ hw k
    apply le_antisymm
    · by_contra! hh
      exact (not_le_of_gt hn.2) ((hmono (Nat.succ_le_of_lt hh)).trans h.1)
    · by_contra! hh
      exact (not_le_of_gt h.2) ((hmono (Nat.succ_le_of_lt hh)).trans hn.1)
  · exact (h.2 n hn).elim

private theorem le_arrivalCount_iff_of_bracket {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {t : ℝ} (ht : w ∈ exponentialCountEvent t (exponentialArrivalCount t w)) (n : ℕ) :
    n ≤ exponentialArrivalCount t w ↔ exponentialArrival w n ≤ t := by
  have hmono : Monotone (exponentialArrival w) :=
    fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ ↦ hw k
  refine ⟨fun h ↦ (hmono h).trans ht.1, ?_⟩
  intro hn
  by_contra! h
  exact (not_le_of_gt ht.2) ((hmono (Nat.succ_le_of_lt h)).trans hn)

private theorem pairClockGood_bracket {w : ℕ → ℝ} (hw : pairClockGood w) (t : ℝ≥0) :
    w ∈ exponentialCountEvent (t : ℝ) (exponentialArrivalCount (t : ℝ) w) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (t : ℝ)
  have hafter : ∃ n, (t : ℝ) < exponentialArrival w (n + 1) :=
    ⟨exponentialArrivalCount (k : ℝ) w, hk.trans (hw.2 k).2⟩
  have hn : w ∈ exponentialCountEvent (t : ℝ) (Nat.find hafter) := by
    refine ⟨?_, Nat.find_spec hafter⟩
    cases hfind : Nat.find hafter with
    | zero => simpa only [exponentialArrival, Finset.range_zero, Finset.sum_empty] using t.coe_nonneg
    | succ n =>
      apply le_of_not_gt
      apply Nat.find_min hafter
      omega
  rwa [arrivalCount_eq_of_bracket hw.1 hn]

private theorem pairClockGood_countMono {w : ℕ → ℝ} (hw : pairClockGood w) :
    Monotone (fun t : ℝ≥0 ↦ exponentialArrivalCount (t : ℝ) w) := by
  intro s t hst
  exact (le_arrivalCount_iff_of_bracket hw.1 (pairClockGood_bracket hw t) _).mpr
    ((pairClockGood_bracket hw s).1.trans hst)

theorem clockedEventPath_isCadlag {E : Type*} [TopologicalSpace E] (ω : ℕ → E)
    (w : ℕ → ℝ) (hw : pairClockGood w) :
    IsCadlag (fun t : ℝ≥0 ↦ ω (exponentialArrivalCount (t : ℝ) w)) := by
  constructor
  · intro t
    let n := exponentialArrivalCount (t : ℝ) w
    have hbr := pairClockGood_bracket hw t
    obtain ⟨u, htu, hun⟩ := exists_between hbr.2
    let b : ℝ≥0 := ⟨u, t.coe_nonneg.trans htu.le⟩
    have htb : t < b := htu
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb),
      self_mem_nhdsWithin (s := Ioi t) (a := t)] with v hv htv
    have hvbr : w ∈ exponentialCountEvent (v : ℝ) n :=
      ⟨hbr.1.trans htv.le, (show (v : ℝ) < u from hv).trans hun⟩
    exact (congrArg ω (arrivalCount_eq_of_bracket hw.1 hvbr)).symm
  · intro t
    by_cases ht : 0 < t
    · let B : Set ℕ := {n | ∃ u : ℝ≥0, u < t ∧ exponentialArrivalCount (u : ℝ) w = n}
      have hne : B.Nonempty := ⟨_, 0, ht, rfl⟩
      have hb : BddAbove B := ⟨exponentialArrivalCount (t : ℝ) w, by
        rintro _ ⟨u, hu, rfl⟩
        exact pairClockGood_countMono hw hu.le⟩
      obtain ⟨l, hl, he⟩ := Nat.sSup_mem hne hb
      refine ⟨ω (sSup B), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hl),
        self_mem_nhdsWithin (s := Iio t) (a := t)] with v hv hvt
      have hval : exponentialArrivalCount (v : ℝ) w = sSup B :=
        le_antisymm (le_csSup hb ⟨v, hvt, rfl⟩) (he ▸ pairClockGood_countMono hw hv.le)
      exact (congrArg ω hval).symm
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
      subst t
      refine ⟨ω (exponentialArrivalCount 0 w), ?_⟩
      simp

variable {X : Type*} [MeasurableSpace X]
  [TopologicalSpace (AncestorState (Fin 2) X)]

omit [MeasurableSpace X] in
theorem pairAtArrivalTime_isCadlag (p : PairTimedPath X) (hp : pairClockGood p.2) :
    IsCadlag (fun t : ℝ≥0 ↦ pairAtArrivalTime t p) :=
  clockedEventPath_isCadlag p.1 p.2 hp

noncomputable def pairCadlagPath (p : PairTimedPath X) : HalfLineCadlag (AncestorState (Fin 2) X) := by
  classical
  exact if h : pairClockGood p.2 then ⟨fun t ↦ pairAtArrivalTime t p, pairAtArrivalTime_isCadlag p h⟩
  else ⟨fun _ ↦ p.1 0, IsCadlag.const⟩

theorem measurable_pairCadlagPath : Measurable (pairCadlagPath (X := X)) := by
  classical
  apply HalfLineCadlag.measurable_iff_eval.mpr
  intro t
  have hm := measurableSet_pairClockGood.preimage
    (measurable_snd : Measurable (Prod.snd : PairTimedPath X → (ℕ → ℝ)))
  have he : (fun p : PairTimedPath X ↦ (pairCadlagPath p).eval t) =
      fun p ↦ if pairClockGood p.2 then pairAtArrivalTime t p else p.1 0 := by
    funext p
    by_cases h : pairClockGood p.2 <;> simp [pairCadlagPath, HalfLineCadlag.eval, h]
  rw [he]
  exact Measurable.ite hm (measurable_pairAtArrivalTime t)
    ((measurable_pi_apply 0).comp measurable_fst)

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def pairCadlagLaw (s : AncestorState (Fin 2) X) (r : ℝ≥0) :
    Measure (HalfLineCadlag (AncestorState (Fin 2) X)) :=
  (pairTimedPathLaw μ ν s (r : ℝ)).map pairCadlagPath

theorem isProbabilityMeasure_pairCadlagLaw (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) : IsProbabilityMeasure (pairCadlagLaw μ ν s r) := by
  let _ := isProbabilityMeasure_pairTimedPathLaw μ ν s (NNReal.coe_pos.mpr hr)
  exact (Measure.isProbabilityMeasure_map_iff measurable_pairCadlagPath.aemeasurable).mpr inferInstance

theorem pairCadlagLaw_map_eval (s : AncestorState (Fin 2) X) {r : ℝ≥0}
    (hr : 0 < r) (t : ℝ≥0) :
    (pairCadlagLaw μ ν s r).map (HalfLineCadlag.eval t) = ancestryAt μ ν s r t := by
  rw [pairCadlagLaw, Measure.map_map (HalfLineCadlag.measurable_eval t) measurable_pairCadlagPath,
    ← pairTimedPath_map_atArrivalTime μ ν s hr t]
  apply Measure.map_congr
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hp : ∀ᵐ p ∂pairTimedPathLaw μ ν s (r : ℝ), pairClockGood p.2 := by
    change ∀ᵐ p ∂(((pairAncestorProcess μ ν).pathLaw s).prod (exponentialClock r)), _
    exact Measure.quasiMeasurePreserving_snd.ae (exponentialClock_ae_pairClockGood hr)
  filter_upwards [hp] with p h
  simp [pairCadlagPath, HalfLineCadlag.eval, h]

end Rhone.Probability.SpatialLambda
