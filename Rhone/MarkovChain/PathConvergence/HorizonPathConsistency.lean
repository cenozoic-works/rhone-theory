/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldCap
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath

/-! # Restriction consistency of compact ancestral paths -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod Filter MeasureTheory

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem integerGridPath_apply_eq_on_overlap {T U c : ℝ} {S : Type*} [TopologicalSpace S]
    (hc : 0 < c) (hT : 0 < T) (hU : 0 < U) (w : ℕ → S)
    (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U) (heq : (t : ℝ) = (u : ℝ)) :
    integerGridPath c hT w t = integerGridPath c hU w u := by
  rw [integerGridPath_apply hc, integerGridPath_apply hc, heq]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteArrivalPath_apply_eq_on_overlap {T U : ℝ} {S : Type*} [TopologicalSpace S]
    {k : ℕ} (hT : 0 < T) (hU : 0 < U) {a : Fin k → WithTop ℝ} (z : Fin (k + 1) → S)
    (ha : Monotone a) (h0 : ∀ i, 0 < a i)
    (hs : ∀ i j, i < j → a j ≠ ⊤ → a i < a j) (t : Set.Icc (0 : ℝ) T)
    (u : Set.Icc (0 : ℝ) U) (heq : (t : ℝ) = (u : ℝ)) :
    finiteArrivalPath hT a z t = finiteArrivalPath hU a z u := by
  let b (i : Fin k) : ℕ := if a i ≤ ((t : ℝ) : WithTop ℝ) then 0 else 1
  have hb : Monotone b := by
    intro i j hij
    by_cases hj : a j ≤ ((t : ℝ) : WithTop ℝ)
    · simp [b, hj, (ha hij).trans hj]
    · by_cases hi : a i ≤ ((t : ℝ) : WithTop ℝ) <;> simp [b, hi, hj]
  obtain ⟨r, hr, h⟩ := exists_arrival_prefix (T := 1) hb
  let p : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have ht (i : Fin k) : a i ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < p.val := by
    have hi : b i < 1 ↔ a i ≤ ((t : ℝ) : WithTop ℝ) := by
      by_cases hi : a i ≤ ((t : ℝ) : WithTop ℝ) <;> simp [b, hi]
    exact hi.symm.trans (h i)
  have hu (i : Fin k) : a i ≤ ((u : ℝ) : WithTop ℝ) ↔ i.val < p.val := by rw [← heq, ht]
  rw [finiteArrivalPath_apply_of_latest hT z ha h0 hs t p ht,
    finiteArrivalPath_apply_of_latest hU z ha h0 hs u p hu]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.finiteJumpHoldPath_apply_eq_on_overlap {T U : ℝ} {A S : Type*}
    [Fintype A] [TopologicalSpace S] {k : ℕ} (R : RateChain A) (hT : 0 < T) (hU : 0 < U)
    (label : A → S) (p : (ℕ → A) × (ℕ → ℝ)) (he : ∀ i, 0 < p.2 i)
    (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U) (heq : (t : ℝ) = (u : ℝ)) :
    R.finiteJumpHoldPath (k := k) hT label p t = R.finiteJumpHoldPath (k := k) hU label p u := by
  let hold (j : ℕ) := exponentialHold (R.rate (p.1 j)) (p.2 j)
  have hpos (j : ℕ) : 0 < hold j := exponentialHold_pos (R.rate_nonneg _) (he j)
  exact finiteArrivalPath_apply_eq_on_overlap hT hU _
    (fun _ _ h => clockArrival_mono (fun j => (hpos j).le) (Nat.succ_le_succ h))
    (fun i => clockArrival_succ_pos hpos i.val)
    (fun _ _ h htop => clockArrival_strict_before_top hpos (Nat.succ_lt_succ h) htop)
    t u heq

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.ae_finiteJumpHoldPath_apply_eq_on_overlap {A S : Type*}
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [TopologicalSpace S]
    (R : RateChain A) (x : A) (label : A → S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ (k : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
      (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U), (t : ℝ) = (u : ℝ) →
        R.finiteJumpHoldPath (k := k) hT label p t =
          R.finiteJumpHoldPath (k := k) hU label p u := by
  unfold RateChain.jumpHoldLaw
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos]
    with p hp k T U hT hU t u heq
  exact R.finiteJumpHoldPath_apply_eq_on_overlap hT hU label p hp t u heq

end Rhone.MarkovChain
