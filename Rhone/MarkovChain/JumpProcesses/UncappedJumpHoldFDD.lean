/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpHoldUncapped
public import Rhone.MarkovChain.JumpProcesses.RateLumpingCylinder

/-! # Cylinder laws of uncapped finite-horizon trajectories -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A] (R : RateChain A)

omit [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
open Classical in
theorem horizonJumpCap_le_of_past {T : ℝ} (p : (ℕ → A) × (ℕ → ℝ)) {k : ℕ}
    (h : (T : WithTop ℝ) < R.holdArrival p (k + 1)) :
    R.horizonJumpCap T p ≤ k :=
  Nat.find_min' (R.exists_horizonCap_guard T p) (Or.inl h)

theorem ae_uncappedJumpHoldPath_eq_finite_of_rank {B S : Type*}
    [PartialOrder B] [TopologicalSpace S] (rank : A → B)
    (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b) (x : A)
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : Fintype.card A ≤ k + 1) (label : A → S) :
    R.uncappedJumpHoldPath hT label =ᵐ[R.jumpHoldLaw x] R.finiteJumpHoldPath (k := k) hT label := by
  filter_upwards [R.ae_finiteJumpHoldPath_eq_uncapped x hT label,
    R.ae_jumpHoldLaw_arrival_top_of_card rank hQ x] with p hp hTop
  have hPast : (T : WithTop ℝ) < R.holdArrival p (k + 1) := by
    rw [show R.holdArrival p (k + 1) = ⊤ from hTop (k + 1) hk]
    exact WithTop.coe_lt_top T
  exact (hp k (R.horizonJumpCap_le_of_past p hPast)).symm

theorem jumpHoldLaw_real_uncappedJumpHoldPath_cylinder_fddMass [TopologicalSpace A]
    (x : A) {T : ℝ} (hT : 0 < T) {m : ℕ} (v : Fin (m + 1) → Set.Icc (0 : ℝ) T)
    (hv : Monotone v) (z : Fin (m + 1) → A) :
    (R.jumpHoldLaw x).real {p | ∀ i, R.uncappedJumpHoldPath hT id p (v i) = z i} =
      R.fddMass x (fun i => (v i : ℝ)) z := by
  have he : {p | ∀ i, R.uncappedJumpHoldPath hT id p (v i) = z i} =ᵐ[R.jumpHoldLaw x]
      {p | ∀ i, R.holdObservation p (v i : ℝ) (z i)} := by
    filter_upwards [R.ae_uncappedJumpHoldPath_observation x hT id] with p hp
    apply propext
    constructor
    · intro h i
      obtain ⟨a, ha, hEval⟩ := hp (v i)
      rw [← h i, hEval a ha]
      exact ha
    · intro h i
      obtain ⟨_, _, hEval⟩ := hp (v i)
      exact hEval _ (h i)
  exact (measureReal_congr he).trans
    ((R.jumpHoldLaw_real_holdObservation_cylinder (fun i => (v i : ℝ)) (v 0).property.1
      (fun _ _ hij => hv hij) z x).trans
      (R.fddMass_eq_initial_mul_lags x (fun i => (v i : ℝ)) z).symm)

end Rhone.MarkovChain.RateChain
