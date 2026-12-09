/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockFiniteDimensional
public import Rhone.MarkovChain.RateLumpingLaw
public import Rhone.MarkovChain.JumpProcesses.RelabelPathLaw

/-! # Matrix exponential cylinder probabilities on the jump and hold law -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {A : Type*} [Fintype A] (R : RateChain A)

def holdArrival (p : (ℕ → A) × (ℕ → ℝ)) (j : ℕ) : WithTop ℝ :=
  clockArrival (fun i => exponentialHold (R.rate (p.1 i)) (p.2 i)) j

def holdObservation (p : (ℕ → A) × (ℕ → ℝ)) (t : ℝ) (y : A) : Prop :=
  ∃ j : ℕ, R.holdArrival p j ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < R.holdArrival p (j + 1) ∧ p.1 j = y

variable [MeasurableSpace A] [DiscreteMeasurableSpace A]

theorem measurable_holdArrival (j : ℕ) :
    Measurable (fun p : (ℕ → A) × (ℕ → ℝ) => R.holdArrival p j) := by
  apply measurable_clockArrival
  intro i
  have h : Measurable (fun q : A × ℝ => exponentialHold (R.rate q.1) q.2) :=
    measurable_from_prod_countable_right fun a => measurable_exponentialHold (R.rate a)
  have hPair : Measurable (fun p : (ℕ → A) × (ℕ → ℝ) => (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact h.comp hPair

theorem measurableSet_holdObservation (t : ℝ) (y : A) :
    MeasurableSet {p | R.holdObservation p t y} := by
  simp only [holdObservation, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  exact (measurableSet_le (R.measurable_holdArrival j) measurable_const).inter
    ((measurableSet_lt measurable_const (R.measurable_holdArrival (j + 1))).inter
      (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) measurable_const))

variable [DecidableEq A]

theorem jumpHoldLaw_real_holdObservation_cylinder_fin {n m : ℕ} (Q : RateChain (Fin (n + 1)))
    (v : Fin (m + 1) → ℝ) (hv₀ : 0 ≤ v 0) (hv : Monotone v)
    (z : Fin (m + 1) → Fin (n + 1)) (x : Fin (n + 1)) :
    (Q.jumpHoldLaw x).real {p | ∀ i, Q.holdObservation p (v i) (z i)} =
      Q.semigroup (v 0) x (z 0) *
        ∏ j : Fin m, Q.semigroup (v j.succ - v j.castSucc) (z j.castSucc) (z j.succ) := by
  let f (w : (ℕ → ℝ) × (ℕ → ℝ)) := (Q.jumpChain.categoricalPath w.1 x, w.2)
  have hPath : Measurable (fun u : ℕ → ℝ => Q.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun a => cumulativeMass (Q.jumpChain.P a)) x
  have hf : Measurable f := (hPath.comp measurable_fst).prodMk measurable_snd
  have hSet : MeasurableSet {p | ∀ i, Q.holdObservation p (v i) (z i)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => Q.measurableSet_holdObservation (v i) (z i)
  have hMap : jumpClockMeasure.map f = Q.jumpHoldLaw x := Q.map_jumpClockMeasure_jumpHoldLaw x
  rw [← hMap, Measure.real, Measure.map_apply hf hSet]
  exact Q.jumpClockMeasure_real_arrival_cylinder v hv₀ hv z x

theorem jumpHoldLaw_real_holdObservation_cylinder {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv₀ : 0 ≤ v 0) (hv : Monotone v) (z : Fin (m + 1) → A) (x : A) :
    (R.jumpHoldLaw x).real {p | ∀ i, R.holdObservation p (v i) (z i)} =
      R.semigroup (v 0) x (z 0) *
        ∏ j : Fin m, R.semigroup (v j.succ - v j.castSucc) (z j.castSucc) (z j.succ) := by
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
  have hSet : MeasurableSet {p | ∀ i, R.holdObservation p (v i) (z i)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => R.measurableSet_holdObservation (v i) (z i)
  have hpre :
      f ⁻¹' {p | ∀ i, R.holdObservation p (v i) (z i)} =
        {p | ∀ i, Q.holdObservation p (v i) (e.symm (z i))} := by
    ext p
    change (∀ i, R.holdObservation (f p) (v i) (z i)) ↔
      ∀ i, Q.holdObservation p (v i) (e.symm (z i))
    apply forall_congr'
    intro i
    have hArr (j : ℕ) : R.holdArrival (f p) j = Q.holdArrival p j := rfl
    simp only [holdObservation, hArr]
    apply exists_congr
    intro j
    change (_ ∧ _ ∧ e (p.1 j) = z i) ↔ (_ ∧ _ ∧ p.1 j = e.symm (z i))
    rw [← e.eq_symm_apply]
  have hSemi (t : ℝ) (i j : Fin (n + 1)) :
      Q.semigroup t i j = R.semigroup t (e i) (e j) :=
    (R.relabel_lumps e).semigroup_apply_of_injective e.injective t i j
  rw [← hMap, Measure.real, Measure.map_apply hf hSet, hpre]
  change (Q.jumpHoldLaw (e.symm x)).real
    {p | ∀ i, Q.holdObservation p (v i) (e.symm (z i))} = _
  simpa only [hSemi, Equiv.apply_symm_apply] using
    jumpHoldLaw_real_holdObservation_cylinder_fin Q v hv₀ hv (fun i => e.symm (z i)) (e.symm x)

end Rhone.MarkovChain.RateChain
