/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldFDD
public import Rhone.Probability.Skorokhod.Evaluation

/-! # Finite chains have no fixed positive jump time -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Topology
open External.RandomTrees.Skorokhod

private theorem ae_holdArrival_ne_fin {n : ℕ} (R : RateChain (Fin (n + 1)))
    (x : Fin (n + 1)) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ j, R.holdArrival p j ≠ (t : WithTop ℝ) := by
  let f (w : (ℕ → ℝ) × (ℕ → ℝ)) := (R.jumpChain.categoricalPath w.1 x, w.2)
  have hf : Measurable f :=
    ((measurable_cdfSkeleton _ x).comp measurable_fst).prodMk measurable_snd
  have hm : MeasurableSet {p | ∀ j, R.holdArrival p j ≠ (t : WithTop ℝ)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      ((R.measurable_holdArrival j) (measurableSet_singleton _)).compl
  rw [← R.map_jumpClockMeasure_jumpHoldLaw x, ae_map_iff hf.aemeasurable hm]
  exact R.ae_jumpClockMeasure_arrival_ne x ht

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.ae_jumpHoldLaw_holdArrival_ne {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (R : RateChain A) (x : A)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ j, R.holdArrival p j ≠ (t : WithTop ℝ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  let e : Fin (n + 1) ≃ A := (Fintype.equivFinOfCardEq hn).symm
  let Q := R.relabel e
  let f : ((ℕ → Fin (n + 1)) × (ℕ → ℝ)) → ((ℕ → A) × (ℕ → ℝ)) :=
    Prod.map (fun p j => e (p j)) id
  have hf : Measurable f :=
    (Measurable.of_eval fun j => (Measurable.of_discrete (f := (e : Fin (n + 1) → A))).comp
      (measurable_pi_apply j)).prodMap measurable_id
  have hMap : (Q.jumpHoldLaw (e.symm x)).map f = R.jumpHoldLaw x := by
    simpa only [Equiv.apply_symm_apply] using R.map_relabel_jumpHoldLaw e (e.symm x)
  have hm : MeasurableSet {p | ∀ j, R.holdArrival p j ≠ (t : WithTop ℝ)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      ((R.measurable_holdArrival j) (measurableSet_singleton _)).compl
  rw [← hMap, ae_map_iff hf.aemeasurable hm]
  exact ae_holdArrival_ne_fin Q (e.symm x) ht

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
abbrev RationalPastCut (U : ℝ) (t : Set.Icc (0 : ℝ) U) :=
  {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (t : ℝ)}

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def rationalPastCutTime {U : ℝ} {t : Set.Icc (0 : ℝ) U}
    (q : RationalPastCut U t) : Set.Icc (0 : ℝ) U :=
  ⟨q.val, q.property.1, q.property.2.le.trans t.property.2⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def SkorokhodPastMatch {U : ℝ} {S : Type*} [TopologicalSpace S]
    (t : Set.Icc (0 : ℝ) U) (p : D U S) : Prop :=
  ∃ q : RationalPastCut U t, p (rationalPastCutTime q) = p t

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurableSet_skorokhodPastMatch {U : ℝ} {S : Type*} [MetricSpace S]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace (D U S)] [OpensMeasurableSpace (D U S)] (t : Set.Icc (0 : ℝ) U) :
    MeasurableSet {p : D U S | SkorokhodPastMatch t p} := by
  unfold SkorokhodPastMatch
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_eq_fun (measurable_skorokhod_eval_finite (rationalPastCutTime q))
      (measurable_skorokhod_eval_finite t)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.ae_uncappedJumpHoldPath_pastMatch {A S : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [TopologicalSpace S]
    (R : RateChain A) (x : A) (label : A → S)
    {U : ℝ} (hU : 0 < U) (t : Set.Icc (0 : ℝ) U) (ht : 0 < (t : ℝ)) :
    ∀ᵐ p ∂R.jumpHoldLaw x, SkorokhodPastMatch t (R.uncappedJumpHoldPath hU label p) := by
  filter_upwards [R.ae_uncappedJumpHoldPath_observation x hU label,
    R.ae_jumpHoldLaw_holdArrival_ne x ht] with p hp hne
  obtain ⟨y, ⟨j, hlo, hhi, hy⟩, htEval⟩ := hp t
  have hlo' : R.holdArrival p j < ((t : ℝ) : WithTop ℝ) := lt_of_le_of_ne hlo (hne j)
  have hOpen : IsOpen {v : ℝ | R.holdArrival p j < (v : WithTop ℝ)} :=
    isOpen_lt continuous_const WithTop.continuous_coe
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.mem_nhds_iff.mp (hOpen.mem_nhds hlo')
  obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (max_lt ht (sub_lt_self _ hδ) :
    max 0 ((t : ℝ) - δ) < (t : ℝ))
  let q' : RationalPastCut U t := ⟨q, (le_max_left _ _).trans hq.le, hqt⟩
  have hdist : dist (q : ℝ) (t : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqt)]
    linarith [lt_of_le_of_lt (le_max_right 0 ((t : ℝ) - δ)) hq]
  have hlowq : R.holdArrival p j ≤ ((q : ℝ) : WithTop ℝ) :=
    (show R.holdArrival p j < ((q : ℝ) : WithTop ℝ) from hBall hdist).le
  have hObs : R.holdObservation p (q : ℝ) y :=
    ⟨j, hlowq, (WithTop.coe_lt_coe.mpr hqt).trans hhi, hy⟩
  obtain ⟨_, _, hqEval⟩ := hp (rationalPastCutTime q')
  exact ⟨q', (hqEval y hObs).trans (htEval y ⟨j, hlo, hhi, hy⟩).symm⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuousAt_of_monotone_skorokhodPastMatch {U : ℝ} {S : Type*}
    [MetricSpace S] [PartialOrder S] (p : D U S) (hp : Monotone p)
    {t : Set.Icc (0 : ℝ) U} (ht : SkorokhodPastMatch t p) :
    ContinuousAt (fun u : Set.Icc (0 : ℝ) U => p u) t := by
  apply continuousAt_iff_continuous_left'_right'.2
  refine ⟨?_, (External.RandomTrees.Skorokhod.isCadlag p).isRightContinuous t⟩
  obtain ⟨q, hq⟩ := ht
  have hqt : rationalPastCutTime q < t := q.property.2
  have he : ∀ᶠ u in 𝓝 t, rationalPastCutTime q < u := isOpen_Ioi.mem_nhds hqt
  have hqNear : ∀ᶠ u in 𝓝[<] t, rationalPastCutTime q < u := he.filter_mono nhdsWithin_le_nhds
  have htNear : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  apply (tendsto_const_nhds (x := p t)).congr'
  filter_upwards [hqNear, htNear] with u hqu hut
  exact le_antisymm (hq ▸ hp hqu.le) (hp hut.le)

theorem RateChain.ae_continuousAt_uncappedJumpHoldPath
    {A S : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [TopologicalSpace S]
    (R : RateChain A) (x : A) (label : A → S) {U : ℝ} (hU : 0 < U)
    (t : Set.Icc (0 : ℝ) U) (ht : 0 < (t : ℝ)) :
    ∀ᵐ p ∂R.jumpHoldLaw x,
      ContinuousAt (fun s : Set.Icc (0 : ℝ) U => R.uncappedJumpHoldPath hU label p s) t := by
  filter_upwards [R.ae_uncappedJumpHoldPath_observation x hU label,
    R.ae_jumpHoldLaw_holdArrival_ne x ht] with p hp hne
  obtain ⟨y, ⟨j, hlow, hhigh, hy⟩, heq⟩ := hp t
  let f (s : Set.Icc (0 : ℝ) U) : WithTop ℝ := (s.val : ℝ)
  have hf : Continuous f := WithTop.continuous_coe.comp continuous_subtype_val
  have hOpen : IsOpen {s | R.holdArrival p j < f s ∧ f s < R.holdArrival p (j + 1)} :=
    (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hMem : t ∈ {s | R.holdArrival p j < f s ∧ f s < R.holdArrival p (j + 1)} :=
    ⟨lt_of_le_of_ne hlow (hne j), hhigh⟩
  change Tendsto (fun s : Set.Icc (0 : ℝ) U => R.uncappedJumpHoldPath hU label p s)
    (𝓝 t) (𝓝 (R.uncappedJumpHoldPath hU label p t))
  rw [heq y ⟨j, hlow, hhigh, hy⟩]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hOpen.mem_nhds hMem] with s hs
  exact ((Exists.choose_spec (hp s)).2 y ⟨j, hs.1.le, hs.2, hy⟩).symm

end Rhone.MarkovChain
