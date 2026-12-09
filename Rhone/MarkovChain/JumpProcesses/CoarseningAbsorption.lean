/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedHorizonConsistency
public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound

/-! # Almost-sure terminal absorption for finite coarsening chains -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Filter MeasureTheory External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A] [PartialOrder A] [OrderTop A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [TopologicalSpace A]

theorem ae_eventually_uncappedJumpHoldPath_eq_top (R : RateChain A) (x : A)
    (hQ : ∀ a b, ¬ a ≤ b → R.Q a b = 0)
    (hzero : ∀ a, R.rate a = 0 → a = ⊤) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∃ B : ℝ, ∀ {T : ℝ} (hT : 0 < T)
      (t : Set.Icc (0 : ℝ) T), B ≤ (t : ℝ) → R.uncappedJumpHoldPath hT id p t = ⊤ := by
  classical
  have he : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hs : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, R.jumpChain.P (p.1 i) (p.1 (i + 1)) ≠ 0 := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae (R.jumpChain.ae_pathLaw_step_ne_zero x)
  filter_upwards [he, hs] with p hp hstep
  obtain ⟨j, _, hj⟩ := R.exists_zero_rate_of_coarsening_jumps
    (fun a b _ h => not_not.mp (fun hn => h (hQ a b hn))) p.1 hstep
  have hex : ∃ k, R.rate (p.1 k) = 0 := ⟨j, hj⟩
  let k := Nat.find hex
  have hz : R.rate (p.1 k) = 0 := Nat.find_spec hex
  have hkfinite : ∀ i ≤ k, ∃ a : ℝ, R.holdArrival p i = (a : WithTop ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨0, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hi)
      have hn : R.rate (p.1 i) ≠ 0 := Nat.find_min hex hi
      refine ⟨a + p.2 i / R.rate (p.1 i), ?_⟩
      change R.holdArrival p i + exponentialHold (R.rate (p.1 i)) (p.2 i) = _
      rw [ha]
      simp [exponentialHold, hn]
  obtain ⟨a, ha⟩ := hkfinite k le_rfl
  have ht : R.holdArrival p (k + 1) = ⊤ := by
    change R.holdArrival p k + exponentialHold (R.rate (p.1 k)) (p.2 k) = _
    simp [exponentialHold, hz]
  refine ⟨a, fun {T} hT t hat => ?_⟩
  have hcap : k ≤ R.horizonJumpCap T p := by
    by_contra! h
    have hlt := R.horizonJumpCap_past T p ⟨k, ht.symm ▸ WithTop.coe_lt_top _⟩
    have hle := R.monotone_holdArrival p hp (Nat.succ_le_of_lt h)
    rw [ha] at hle
    exact (not_lt_of_ge (WithTop.coe_le_coe.mpr (hat.trans t.property.2))) (hlt.trans_le hle)
  rw [uncappedJumpHoldPath, R.finiteJumpHoldPath_apply_of_holdArrival hT id p hp t k hcap
    (ha.symm ▸ WithTop.coe_le_coe.mpr hat) (ht.symm ▸ WithTop.coe_lt_top _)]
  exact hzero _ hz

end Rhone.MarkovChain.RateChain
