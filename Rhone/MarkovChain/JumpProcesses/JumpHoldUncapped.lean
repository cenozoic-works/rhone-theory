/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpHoldObservations

/-! # A measurable uncapped finite-horizon path for a finite rate chain -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Topology
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] (R : RateChain A)

local notation "Ω" => (ℕ → A) × (ℕ → ℝ)

private theorem holdArrival_exists_interval {p : Ω} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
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

theorem finiteJumpHoldPath_eq_of_past_horizon {S : Type*} [TopologicalSpace S]
    {T : ℝ} (hT : 0 < T) (label : A → S) (p : Ω) (he : ∀ i, 0 < p.2 i)
    {k l : ℕ} (hkl : k ≤ l) (hcap : (T : WithTop ℝ) < R.holdArrival p (k + 1)) :
    R.finiteJumpHoldPath (k := l) hT label p = R.finiteJumpHoldPath (k := k) hT label p := by
  apply External.RandomTrees.Skorokhod.ext
  intro t
  have ht : ((t : ℝ) : WithTop ℝ) < R.holdArrival p (k + 1) :=
    (WithTop.coe_le_coe.mpr t.property.2).trans_lt hcap
  obtain ⟨j, hj, hbefore, hafter⟩ := R.holdArrival_exists_interval t.property.1 ht
  rw [R.finiteJumpHoldPath_apply_of_holdArrival hT label p he t j (hj.trans hkl) hbefore hafter,
    R.finiteJumpHoldPath_apply_of_holdArrival hT label p he t j hj hbefore hafter]

private theorem measurableSet_exists_holdArrival_past [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (T : ℝ) :
    MeasurableSet {p : Ω | ∃ k : ℕ, (T : WithTop ℝ) < R.holdArrival p (k + 1)} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_lt measurable_const (R.measurable_holdArrival _)

variable [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

private theorem ae_jumpHoldLaw_exists_past_horizon_fin {n : ℕ}
    (Q : RateChain (Fin (n + 1))) (x : Fin (n + 1)) (T : ℝ) :
    ∀ᵐ p ∂Q.jumpHoldLaw x, ∃ k : ℕ, (T : WithTop ℝ) < Q.holdArrival p (k + 1) := by
  let f (w : (ℕ → ℝ) × (ℕ → ℝ)) := (Q.jumpChain.categoricalPath w.1 x, w.2)
  have hPath : Measurable (fun u : ℕ → ℝ => Q.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun a => cumulativeMass (Q.jumpChain.P a)) x
  have hf : Measurable f := (hPath.comp measurable_fst).prodMk measurable_snd
  have hMap : jumpClockMeasure.map f = Q.jumpHoldLaw x := Q.map_jumpClockMeasure_jumpHoldLaw x
  rw [← hMap, ae_map_iff hf.aemeasurable (Q.measurableSet_exists_holdArrival_past T)]
  filter_upwards [Q.ae_jumpClockMeasure_tendsto_clockArrival x] with w hw
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).mp hw T)
  exact ⟨k, hk (k + 1) (Nat.le_succ k)⟩

theorem ae_jumpHoldLaw_exists_past_horizon (x : A) (T : ℝ) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∃ k : ℕ, (T : WithTop ℝ) < R.holdArrival p (k + 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  let e : Fin (n + 1) ≃ A := (Fintype.equivFinOfCardEq hn).symm
  let Q := R.relabel e
  let f : ((ℕ → Fin (n + 1)) × (ℕ → ℝ)) → Ω := Prod.map (fun p j => e (p j)) id
  have hf : Measurable f :=
    (Measurable.of_eval fun j => (Measurable.of_discrete (f := (e : Fin (n + 1) → A))).comp
      (measurable_pi_apply j)).prodMap measurable_id
  have hMap : (Q.jumpHoldLaw (e.symm x)).map f = R.jumpHoldLaw x := by
    simpa only [Equiv.apply_symm_apply] using R.map_relabel_jumpHoldLaw e (e.symm x)
  rw [← hMap, ae_map_iff hf.aemeasurable (R.measurableSet_exists_holdArrival_past T)]
  exact ae_jumpHoldLaw_exists_past_horizon_fin Q (e.symm x) T

theorem ae_jumpHoldLaw_tendsto_holdArrival (x : A) :
    ∀ᵐ p ∂R.jumpHoldLaw x, Tendsto (R.holdArrival p) atTop (𝓝 ⊤) := by
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have h : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ m : ℕ, ∃ k : ℕ,
      ((m : ℝ) : WithTop ℝ) < R.holdArrival p (k + 1) :=
    ae_all_iff.mpr fun m => R.ae_jumpHoldLaw_exists_past_horizon x m
  filter_upwards [h, hpos] with p hp he
  rw [WithTop.tendsto_nhds_top_iff]
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := hp m
  filter_upwards [eventually_ge_atTop (k + 1)] with j hj
  exact (WithTop.coe_lt_coe.mpr hm).trans_le (hk.le.trans (R.monotone_holdArrival p he hj))

omit [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
theorem exists_horizonCap_guard (T : ℝ) (p : Ω) :
    ∃ k : ℕ, (T : WithTop ℝ) < R.holdArrival p (k + 1) ∨
      (k = 0 ∧ ¬ ∃ j : ℕ, (T : WithTop ℝ) < R.holdArrival p (j + 1)) := by
  by_cases h : ∃ j : ℕ, (T : WithTop ℝ) < R.holdArrival p (j + 1)
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

open Classical in
def horizonJumpCap (T : ℝ) (p : Ω) : ℕ :=
  Nat.find (R.exists_horizonCap_guard T p)

omit [DecidableEq A] in
open Classical in
theorem measurable_horizonJumpCap (T : ℝ) : Measurable (R.horizonJumpCap T) := by
  apply measurable_find (R.exists_horizonCap_guard T)
  intro k
  let A := {p : Ω | ∃ j : ℕ, (T : WithTop ℝ) < R.holdArrival p (j + 1)}
  have hA : MeasurableSet A := R.measurableSet_exists_holdArrival_past T
  have h₁ : MeasurableSet {p : Ω | (T : WithTop ℝ) < R.holdArrival p (k + 1)} :=
    measurableSet_lt measurable_const (R.measurable_holdArrival (k + 1))
  by_cases h : k = 0
  · subst k
    simp only [true_and, Set.ofPred_or]
    exact h₁.union hA.compl
  · simpa only [h, false_and, or_false] using h₁

omit [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
open Classical in
theorem horizonJumpCap_past (T : ℝ) (p : Ω)
    (h : ∃ j : ℕ, (T : WithTop ℝ) < R.holdArrival p (j + 1)) :
    (T : WithTop ℝ) < R.holdArrival p (R.horizonJumpCap T p + 1) :=
  ((Nat.find_spec (R.exists_horizonCap_guard T p))).resolve_right (fun hn => hn.2 h)

def uncappedJumpHoldPath {S : Type*} [TopologicalSpace S] {T : ℝ} (hT : 0 < T) (label : A → S)
    (p : Ω) : D T S :=
  R.finiteJumpHoldPath (k := R.horizonJumpCap T p) hT label p

omit [DecidableEq A] in
theorem measurable_uncappedJumpHoldPath {S : Type*}
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 < T) (label : A → S) :
    Measurable (R.uncappedJumpHoldPath hT label) := by
  have hM : Measurable (fun p : ℕ × Ω =>
      R.finiteJumpHoldPath (k := p.1) hT label p.2) :=
    measurable_from_prod_countable_right fun _ => R.measurable_finiteJumpHoldPath hT label
  exact hM.comp ((R.measurable_horizonJumpCap T).prodMk measurable_id)

theorem ae_finiteJumpHoldPath_eq_uncapped {S : Type*} [TopologicalSpace S] (x : A)
    {T : ℝ} (hT : 0 < T) (label : A → S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k : ℕ, R.horizonJumpCap T p ≤ k →
      R.finiteJumpHoldPath (k := k) hT label p = R.uncappedJumpHoldPath hT label p := by
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [R.ae_jumpHoldLaw_exists_past_horizon x T, hpos] with p hp he k hk
  exact R.finiteJumpHoldPath_eq_of_past_horizon hT label p he hk (R.horizonJumpCap_past T p hp)

theorem ae_uncappedJumpHoldPath_observation {S : Type*} [TopologicalSpace S] (x : A)
    {T : ℝ} (hT : 0 < T) (label : A → S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ t : Set.Icc (0 : ℝ) T, ∃ a : A,
      R.holdObservation p (t : ℝ) a ∧
        ∀ b : A, R.holdObservation p (t : ℝ) b →
          R.uncappedJumpHoldPath hT label p t = label b := by
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [R.ae_jumpHoldLaw_exists_past_horizon x T, hpos] with p hp he t
  have ht : ((t : ℝ) : WithTop ℝ) < R.holdArrival p (R.horizonJumpCap T p + 1) :=
    (WithTop.coe_le_coe.mpr t.property.2).trans_lt (R.horizonJumpCap_past T p hp)
  obtain ⟨j, hj, h₁, h₂⟩ := R.holdArrival_exists_interval t.property.1 ht
  have hObs : R.holdObservation p (t : ℝ) (p.1 j) := ⟨j, h₁, h₂, rfl⟩
  refine ⟨p.1 j, hObs, fun b hb => ?_⟩
  exact (R.finiteJumpHoldPath_apply_of_holdArrival hT label p he t j hj h₁ h₂).trans
    (congrArg label (R.holdObservation_unique p he hObs hb))

end Rhone.MarkovChain.RateChain
