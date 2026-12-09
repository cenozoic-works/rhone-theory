/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpHoldCylinder
public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalEvaluation
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldCap

/-! # Observations of the finite-horizon coarsening path -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset Filter Topology
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] (R : RateChain A)

theorem monotone_holdArrival (p : (ℕ → A) × (ℕ → ℝ)) (he : ∀ j, 0 < p.2 j) :
    Monotone (R.holdArrival p) :=
  clockArrival_mono fun i => (exponentialHold_pos (R.rate_nonneg _) (he i)).le

theorem holdObservation_unique (p : (ℕ → A) × (ℕ → ℝ)) (he : ∀ j, 0 < p.2 j)
    {t : ℝ} {a b : A} (ha : R.holdObservation p t a) (hb : R.holdObservation p t b) :
    a = b := by
  obtain ⟨i, hi, hi', hai⟩ := ha
  obtain ⟨j, hj, hj', hbj⟩ := hb
  have hMono := R.monotone_holdArrival p he
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exfalso
      exact (not_lt_of_ge ((hMono (Nat.succ_le_of_lt hij)).trans hj)) hi'
    · exact hij
    · exfalso
      exact (not_lt_of_ge ((hMono (Nat.succ_le_of_lt hij)).trans hi)) hj'
  exact hai.symm.trans (hij ▸ hbj)

theorem finiteJumpHoldPath_apply_of_holdArrival {S : Type*} [TopologicalSpace S] {k : ℕ}
    {T : ℝ} (hT : 0 < T) (label : A → S) (p : (ℕ → A) × (ℕ → ℝ))
    (he : ∀ j, 0 < p.2 j) (t : Set.Icc (0 : ℝ) T)
    (j : ℕ) (hj : j ≤ k) (h₁ : R.holdArrival p j ≤ ((t : ℝ) : WithTop ℝ))
    (h₂ : ((t : ℝ) : WithTop ℝ) < R.holdArrival p (j + 1)) :
    R.finiteJumpHoldPath (k := k) hT label p t = label (p.1 j) := by
  have hpos (i : ℕ) : 0 < exponentialHold (R.rate (p.1 i)) (p.2 i) :=
    exponentialHold_pos (R.rate_nonneg _) (he i)
  have hm := R.monotone_holdArrival p he
  apply (finiteArrivalPath_apply_of_latest hT _ (fun _ _ hij => hm (Nat.succ_le_succ hij))
    (fun i => clockArrival_succ_pos hpos i.val)
    (fun _ _ hij htop => clockArrival_strict_before_top hpos (Nat.succ_lt_succ hij) htop)
    t ⟨j, Nat.lt_succ_of_le hj⟩)
  intro i
  change R.holdArrival p (i.val + 1) ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < j
  constructor
  · intro hi
    by_contra! hb
    exact (not_lt_of_ge ((hm (Nat.succ_le_succ hb)).trans hi)) h₂
  · intro hi
    exact (hm (Nat.succ_le_of_lt hi)).trans h₁

variable [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

theorem ae_finiteJumpHoldPath_observation {B S : Type*} [PartialOrder B] [TopologicalSpace S]
    (rank : A → B) (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (x : A) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : Fintype.card A ≤ k + 1) (label : A → S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ t : Set.Icc (0 : ℝ) T, ∃ a : A,
      R.holdObservation p (t : ℝ) a ∧
        ∀ b : A, R.holdObservation p (t : ℝ) b →
          R.finiteJumpHoldPath (k := k) hT label p t = label b := by
  classical
  have he : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [he, R.ae_jumpHoldLaw_arrival_top_of_card rank hQ x] with p hp hTop t
  let t' := ((t : ℝ) : WithTop ℝ)
  let Q (j : ℕ) := t' < R.holdArrival p (j + 1)
  have hQk : Q k := by
    have h := hTop (k + 1) hk
    change t' < R.holdArrival p (k + 1)
    rw [show R.holdArrival p (k + 1) = ⊤ from h]
    exact WithTop.coe_lt_top _
  have hex : ∃ j, Q j := ⟨k, hQk⟩
  let j := Nat.find hex
  have hj : j ≤ k := Nat.find_min' hex hQk
  have hAfter : t' < R.holdArrival p (j + 1) := Nat.find_spec hex
  have hBefore : R.holdArrival p j ≤ t' := by
    cases hj' : j with
    | zero => exact WithTop.coe_le_coe.mpr t.property.1
    | succ l =>
      exact le_of_not_gt (show ¬ Q l from
        Nat.find_min hex (show l < j from hj' ▸ Nat.lt_succ_self l))
  have hObs : R.holdObservation p (t : ℝ) (p.1 j) := ⟨j, hBefore, hAfter, rfl⟩
  refine ⟨p.1 j, hObs, fun b hb => ?_⟩
  rw [R.finiteJumpHoldPath_apply_of_holdArrival hT label p hp t j hj hBefore hAfter,
    R.holdObservation_unique p hp hObs hb]

end Rhone.MarkovChain.RateChain
