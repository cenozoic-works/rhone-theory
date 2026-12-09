/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineCadlagLaws
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity

/-! # Continuous-time finite-chain laws on càdlàg half-line paths -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Topology
open External.RandomTrees.Skorokhod
open scoped NNReal

def windowEnd (j : ℕ) : ℝ := (j : ℝ) + 1

theorem windowEnd_pos (j : ℕ) : 0 < windowEnd j := by unfold windowEnd; positivity

abbrev IntegerWindowFamily (E : Type*) [TopologicalSpace E] :=
  (j : ℕ) → D (windowEnd j) E

def CoherentIntegerWindows {E : Type*} [TopologicalSpace E] (p : IntegerWindowFamily E) : Prop :=
  ∀ (h j : ℕ) (t : ℝ≥0) (hh : (t : ℝ) ≤ windowEnd h) (hj : (t : ℝ) ≤ windowEnd j),
    p h ⟨t, t.property, hh⟩ = p j ⟨t, t.property, hj⟩

noncomputable def timeHorizon (t : ℝ≥0) : ℕ := ⌈(t : ℝ)⌉₊

theorem time_lt_timeHorizon (t : ℝ≥0) : (t : ℝ) < windowEnd (timeHorizon t) :=
  (Nat.le_ceil (t : ℝ)).trans_lt (by
    unfold windowEnd timeHorizon
    linarith)

@[instance_reducible]
noncomputable def gluedWindowPath {E : Type*} [TopologicalSpace E] (p : IntegerWindowFamily E) (t : ℝ≥0) : E :=
  p (timeHorizon t) ⟨t, t.property, (time_lt_timeHorizon t).le⟩

private theorem gluedWindowPath_eq {E : Type*} [TopologicalSpace E] {p : IntegerWindowFamily E}
    (hp : CoherentIntegerWindows p) (h : ℕ) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ windowEnd h) :
    gluedWindowPath p t = p h ⟨t, t.property, ht⟩ :=
  hp _ _ t (time_lt_timeHorizon t).le ht

private noncomputable def clipPartitionTime (h : ℕ) (t : ℝ≥0) :
    Set.Icc (0 : ℝ) (windowEnd h) :=
  ⟨min (t : ℝ) (windowEnd h), le_min t.property (windowEnd_pos h).le,
    min_le_right _ _⟩

private theorem continuous_clipPartitionTime (h : ℕ) : Continuous (clipPartitionTime h) :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

private theorem clipPartitionTime_of_le {h : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ windowEnd h) :
    clipPartitionTime h t = ⟨t, t.property, ht⟩ := Subtype.ext (min_eq_left ht)

theorem gluedWindowPath_cadlag {E : Type*} [TopologicalSpace E] {p : IntegerWindowFamily E}
    (hp : CoherentIntegerWindows p) : IsCadlag (gluedWindowPath p) := by
  constructor
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < windowEnd h := time_lt_timeHorizon t
    have hn : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < windowEnd h :=
      (NNReal.continuous_coe.continuousAt.tendsto.eventually_lt_const ht).filter_mono
        nhdsWithin_le_nhds
    have hs : Tendsto (clipPartitionTime h) (𝓝[>] t) (𝓝[>] clipPartitionTime h t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clipPartitionTime h).continuousWithinAt, ?_⟩
      filter_upwards [hn, (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)] with s hs hst
      rw [clipPartitionTime_of_le hs.le, clipPartitionTime_of_le ht.le]
      exact hst
    have hright : Tendsto (fun s => p h s) (𝓝[>] clipPartitionTime h t)
        (𝓝 (p h (clipPartitionTime h t))) :=
      (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag (p h)).isRightContinuous _
    have hlim := hright.comp hs
    rw [clipPartitionTime_of_le ht.le, ← gluedWindowPath_eq hp h t ht.le] at hlim
    apply hlim.congr'
    filter_upwards [hn] with s hst
    rw [Function.comp_apply, clipPartitionTime_of_le hst.le]
    exact (gluedWindowPath_eq hp h s hst.le).symm
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < windowEnd h := time_lt_timeHorizon t
    have hs : Tendsto (clipPartitionTime h) (𝓝[<] t) (𝓝[<] clipPartitionTime h t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clipPartitionTime h).continuousWithinAt, ?_⟩
      filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hst
      have hst' : (s : ℝ) < t := hst
      rw [clipPartitionTime_of_le (hst'.trans ht).le, clipPartitionTime_of_le ht.le]
      exact hst
    obtain ⟨x, hx⟩ := (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag
      (p h)).tendsto_nhdsLT (clipPartitionTime h t)
    refine ⟨x, (hx.comp hs).congr' ?_⟩
    filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hst
    have hst' : (s : ℝ) ≤ windowEnd h := (show (s : ℝ) < t from hst).le.trans ht.le
    rw [Function.comp_apply, clipPartitionTime_of_le hst', gluedWindowPath_eq hp h s hst']

noncomputable def HalfLineCadlag.ofCoherentWindows {E : Type*} [TopologicalSpace E]
    (p : IntegerWindowFamily E) (hp : CoherentIntegerWindows p) : HalfLineCadlag E :=
  ⟨gluedWindowPath p, gluedWindowPath_cadlag hp⟩

theorem HalfLineCadlag.eval_ofCoherentWindows {E : Type*} [TopologicalSpace E]
    (p : IntegerWindowFamily E) (hp : CoherentIntegerWindows p)
    (h : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ windowEnd h) :
    (HalfLineCadlag.ofCoherentWindows p hp).eval t = p h ⟨t, t.property, ht⟩ :=
  gluedWindowPath_eq hp h t ht

namespace RateChain

variable {A : Type*} [Fintype A] [DecidableEq A] [MetricSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]

abbrev HoldInput (A : Type*) := (ℕ → A) × (ℕ → ℝ)

noncomputable def halfLineWindows (R : RateChain A) (p : HoldInput A) : IntegerWindowFamily A :=
  fun j => R.uncappedJumpHoldPath (windowEnd_pos j) id p

def goodHalfLineHoldInput (R : RateChain A) (p : HoldInput A) : Prop :=
  (∀ i, 0 < p.2 i) ∧ ∀ j, ∃ k : ℕ, ((windowEnd j : ℝ) : WithTop ℝ) < R.holdArrival p (k + 1)

omit [DecidableEq A] [MetricSpace A] in
theorem measurableSet_goodHalfLineHoldInput (R : RateChain A) :
    MeasurableSet {p | R.goodHalfLineHoldInput p} := by
  have ha : MeasurableSet (⋂ i : ℕ, {p : HoldInput A | 0 < p.2 i}) :=
    MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply (X := fun _ : ℕ => ℝ) i).comp
        (measurable_snd : Measurable (fun p : HoldInput A => p.2)))
  have hb : MeasurableSet (⋂ j : ℕ, ⋃ k : ℕ,
      {p : HoldInput A | ((windowEnd j : ℝ) : WithTop ℝ) < R.holdArrival p (k + 1)}) :=
    MeasurableSet.iInter fun j => MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const (R.measurable_holdArrival (k + 1))
  convert ha.inter hb using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
    goodHalfLineHoldInput]

omit [MetricSpace A] in
theorem ae_goodHalfLineHoldInput (R : RateChain A) (x : A) :
    ∀ᵐ p ∂R.jumpHoldLaw x, R.goodHalfLineHoldInput p := by
  have hp : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  exact hp.and (ae_all_iff.mpr fun j => R.ae_jumpHoldLaw_exists_past_horizon x (windowEnd j))

omit [DecidableEq A] [MetricSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
private theorem halfLine_holdArrival_exists_interval (R : RateChain A) {p : HoldInput A} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hcap : (t : WithTop ℝ) < R.holdArrival p (k + 1)) :
    ∃ j ≤ k, R.holdArrival p j ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) < R.holdArrival p (j + 1) := by
  classical
  let P (j : ℕ) := (t : WithTop ℝ) < R.holdArrival p (j + 1)
  have hP : ∃ j, P j := ⟨k, hcap⟩
  use Nat.find hP, Nat.find_min' hP hcap
  refine ⟨?_, Nat.find_spec hP⟩
  cases h : Nat.find hP with
  | zero => exact WithTop.coe_le_coe.mpr ht
  | succ j =>
    have hbefore := Nat.find_min hP (show j < Nat.find hP by rw [h]; exact Nat.lt_succ_self _)
    exact le_of_not_gt (show ¬ (t : WithTop ℝ) < R.holdArrival p (j + 1) from hbefore)

omit [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
theorem halfLineWindows_observation (R : RateChain A) (p : HoldInput A)
    (hp : R.goodHalfLineHoldInput p) (j : ℕ) (t : Set.Icc (0 : ℝ) (windowEnd j)) :
    ∃ a : A, R.holdObservation p (t : ℝ) a ∧
      ∀ b : A, R.holdObservation p (t : ℝ) b → R.halfLineWindows p j t = b := by
  have ht : ((t : ℝ) : WithTop ℝ) < R.holdArrival p (R.horizonJumpCap (windowEnd j) p + 1) :=
    (WithTop.coe_le_coe.mpr t.property.2).trans_lt (R.horizonJumpCap_past _ p (hp.2 j))
  obtain ⟨k, hk, hlo, hhi⟩ := R.halfLine_holdArrival_exists_interval t.property.1 ht
  have hObs : R.holdObservation p (t : ℝ) (p.1 k) := ⟨k, hlo, hhi, rfl⟩
  refine ⟨p.1 k, hObs, fun b hb => ?_⟩
  exact (R.finiteJumpHoldPath_apply_of_holdArrival (windowEnd_pos j) id p hp.1 t
    k hk hlo hhi).trans (R.holdObservation_unique p hp.1 hObs hb)

omit [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
theorem coherent_halfLineWindows (R : RateChain A) (p : HoldInput A)
    (hp : R.goodHalfLineHoldInput p) : CoherentIntegerWindows (R.halfLineWindows p) := by
  intro j k t hj hk
  obtain ⟨a, ha, hleft⟩ := R.halfLineWindows_observation p hp j ⟨t, t.property, hj⟩
  obtain ⟨_, _, hright⟩ := R.halfLineWindows_observation p hp k ⟨t, t.property, hk⟩
  exact (hleft a ha).trans (hright a ha).symm

open Classical in
noncomputable def halfLineHoldPath (R : RateChain A) (x : A) (p : HoldInput A) : HalfLineCadlag A :=
  if hp : R.goodHalfLineHoldInput p then
    HalfLineCadlag.ofCoherentWindows (R.halfLineWindows p) (R.coherent_halfLineWindows p hp)
  else ⟨fun _ => x, continuous_const.isCadlag⟩

omit [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
theorem halfLineHoldPath_eval_eq (R : RateChain A) (x : A) (p : HoldInput A)
    (hp : R.goodHalfLineHoldInput p) (j : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ windowEnd j) :
    (R.halfLineHoldPath x p).eval t = R.halfLineWindows p j ⟨t, t.property, ht⟩ := by
  rw [halfLineHoldPath, dite_eq_left hp]
  exact HalfLineCadlag.eval_ofCoherentWindows _ _ j t ht

theorem ae_halfLineHoldPath_restrict (R : RateChain A) (x : A) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ j, (R.halfLineHoldPath x p).restrict (windowEnd j) =
      R.halfLineWindows p j := by
  filter_upwards [R.ae_goodHalfLineHoldInput x] with p hp j
  ext t
  rw [HalfLineCadlag.restrict_apply]
  exact R.halfLineHoldPath_eval_eq x p hp j ⟨t, t.property.1⟩ t.property.2

omit [DecidableEq A] in
theorem measurable_halfLineHoldPath (R : RateChain A) (x : A) :
    Measurable (R.halfLineHoldPath x) := by
  classical
  apply HalfLineCadlag.measurable_iff_eval.mpr
  intro t
  let j := timeHorizon t
  have ht := (time_lt_timeHorizon t).le
  let D' := D (windowEnd j) A
  let : MeasurableSpace D' := borel D'
  let : BorelSpace D' := ⟨rfl⟩
  have hEval : Measurable (fun p => R.halfLineWindows p j ⟨t, t.property, ht⟩) :=
    (measurable_skorokhod_eval_finite _).comp (R.measurable_uncappedJumpHoldPath (windowEnd_pos j) id)
  have hEq : (fun p => (R.halfLineHoldPath x p).eval t) =
      Set.piecewise {p | R.goodHalfLineHoldInput p}
        (fun p => R.halfLineWindows p j ⟨t, t.property, ht⟩) (fun _ => x) := by
    classical
    funext p
    by_cases hp : R.goodHalfLineHoldInput p
    · rw [Set.piecewise_eq_of_mem _ _ _ (show p ∈ {p | R.goodHalfLineHoldInput p} from hp)]
      exact R.halfLineHoldPath_eval_eq x p hp j t ht
    · simp [halfLineHoldPath, hp, HalfLineCadlag.eval, Set.piecewise]
  rw [hEq]
  exact hEval.piecewise (R.measurableSet_goodHalfLineHoldInput) measurable_const

noncomputable def halfLinePathLaw (R : RateChain A) (x : A) : Measure (HalfLineCadlag A) :=
  (R.jumpHoldLaw x).map (R.halfLineHoldPath x)

instance (R : RateChain A) (x : A) : IsProbabilityMeasure (R.halfLinePathLaw x) :=
  (Measure.isProbabilityMeasure_map_iff (R.measurable_halfLineHoldPath x).aemeasurable).2 inferInstance

theorem halfLinePathLaw_eval_fdd (R : RateChain A) (x : A) {n : ℕ}
    (t : Fin n → ℝ≥0) (ht : Monotone t) :
    (R.halfLinePathLaw x).map (fun p i => p.eval (t i)) = R.fdd x (fun i => (t i : ℝ)) := by
  classical
  let total : ℝ≥0 := ∑ i, t i
  let j := timeHorizon total
  have hbound (i : Fin n) : (t i : ℝ) ≤ windowEnd j :=
    (show (t i : ℝ) ≤ (total : ℝ) from by
      exact_mod_cast (Finset.single_le_sum (f := t) (fun _ _ => zero_le) (Finset.mem_univ i))).trans
      (time_lt_timeHorizon total).le
  let v (i : Fin n) : Set.Icc (0 : ℝ) (windowEnd j) := ⟨t i, (t i).property, hbound i⟩
  let D' := D (windowEnd j) A
  let : MeasurableSpace D' := borel D'
  let : BorelSpace D' := ⟨rfl⟩
  rw [halfLinePathLaw, Measure.map_map (Measurable.of_eval fun i =>
    HalfLineCadlag.measurable_eval (t i)) (R.measurable_halfLineHoldPath x)]
  have hEq : (fun p i => (R.halfLineHoldPath x p).eval (t i)) =ᵐ[R.jumpHoldLaw x]
      (fun p i => R.uncappedJumpHoldPath (windowEnd_pos j) id p (v i)) := by
    filter_upwards [R.ae_goodHalfLineHoldInput x] with p hp
    funext i
    exact R.halfLineHoldPath_eval_eq x p hp j (t i) (hbound i)
  rw [Function.comp_def, Measure.map_congr hEq]
  exact R.map_uncappedJumpHoldPath_eval_eq_fdd x (windowEnd_pos j) v (fun _ _ h => ht h)

end RateChain
end Rhone.MarkovChain
