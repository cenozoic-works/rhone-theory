/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HorizonPathConsistency
public import Rhone.MarkovChain.JumpProcesses.JumpHoldUncapped

/-! # Exact overlap consistency of uncapped paths -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod Filter MeasureTheory Topology

namespace RateChain

variable {A S : Type*} [Fintype A] [TopologicalSpace S] (R : RateChain A)

theorem uncappedJumpHoldPath_apply_eq_on_overlap {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (label : A → S) (p : (ℕ → A) × (ℕ → ℝ)) (he : ∀ i, 0 < p.2 i)
    (hPast : Tendsto (R.holdArrival p) atTop (𝓝 ⊤))
    (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U) (htu : (t : ℝ) = (u : ℝ)) :
    R.uncappedJumpHoldPath hT label p t = R.uncappedJumpHoldPath hU label p u := by
  have hExist (V : ℝ) : ∃ j : ℕ, (V : WithTop ℝ) < R.holdArrival p (j + 1) := by
    obtain ⟨j, hj⟩ := eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).mp hPast V)
    exact ⟨j, hj (j + 1) (Nat.le_succ j)⟩
  let k := max (R.horizonJumpCap T p) (R.horizonJumpCap U p)
  have hEq (V : ℝ) (hV : 0 < V) (hk : R.horizonJumpCap V p ≤ k) :
      R.finiteJumpHoldPath (k := k) hV label p = R.uncappedJumpHoldPath hV label p :=
    R.finiteJumpHoldPath_eq_of_past_horizon hV label p he hk (R.horizonJumpCap_past V p (hExist V))
  rw [← hEq T hT (le_max_left _ _), ← hEq U hU (le_max_right _ _)]
  exact R.finiteJumpHoldPath_apply_eq_on_overlap hT hU label p he t u htu

theorem uncappedJumpHoldPath_apply_at_arrival {T : ℝ} (hT : 0 < T)
    (label : A → S) (p : (ℕ → A) × (ℕ → ℝ)) (he : ∀ i, 0 < p.2 i)
    (hPast : ∃ j : ℕ, (T : WithTop ℝ) < R.holdArrival p (j + 1))
    (t : Set.Icc (0 : ℝ) T) (j : ℕ) (hj : R.holdArrival p j = ((t : ℝ) : WithTop ℝ)) :
    R.uncappedJumpHoldPath hT label p t = label (p.1 j) := by
  have hMono := R.monotone_holdArrival p he
  have hCap : j ≤ R.horizonJumpCap T p := by
    by_contra! h
    have h := (R.horizonJumpCap_past T p hPast).trans_le (hMono (Nat.succ_le_of_lt h))
    rw [hj] at h
    exact not_lt_of_ge (WithTop.coe_le_coe.mpr t.property.2) h
  have hUpper : ((t : ℝ) : WithTop ℝ) < R.holdArrival p (j + 1) := by
    by_cases htop : R.holdArrival p (j + 1) = ⊤
    · rw [htop]
      exact WithTop.coe_lt_top _
    · rw [← hj]
      exact clockArrival_strict_before_top
        (fun i => exponentialHold_pos (R.rate_nonneg _) (he i)) (Nat.lt_succ_self j) htop
  rw [uncappedJumpHoldPath]
  exact R.finiteJumpHoldPath_apply_of_holdArrival hT label p he t j hCap hj.le hUpper

theorem ae_uncappedJumpHoldPath_apply_eq_on_overlap [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (x : A) (label : A → S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
      (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U), (t : ℝ) = (u : ℝ) →
        R.uncappedJumpHoldPath hT label p t = R.uncappedJumpHoldPath hU label p u := by
  have hPos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [hPos, R.ae_jumpHoldLaw_tendsto_holdArrival x] with p hp hd T U hT hU t u htu
  exact R.uncappedJumpHoldPath_apply_eq_on_overlap hT hU label p hp hd t u htu

end RateChain

end Rhone.MarkovChain
