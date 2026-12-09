module

public import Rhone.MarkovChain.AgeStructure.DiploidAgePhases

/-! # Annual inbreeding recursion for a finite diploid life table -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset

variable {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)

def founderIdentity (f : Phase L → ℝ) : Option (Phase L) → ℝ
  | none => 1
  | some x => f x

/-- Source: felsenstein1971, pp. 582–585, 595–596. -/
theorem diploid_annual_identity (f : Phase L → ℝ) (x : Phase L) :
    (diploidLifeTable p hp hs N hN hSurvival).expect (founderIdentity f) (some x) =
      deathProb p (diploidCollision N) x +
        ∑ y, killedStep p (diploidCollision N) x y * f y := by
  rw [FinChain.expect_apply, Fintype.sum_option]
  simp [diploidLifeTable, pairChain, founderIdentity]

theorem diploid_identity_at_horizon (f : Phase L → ℝ) (F : ℕ → Phase L → ℝ)
    (hzero : F 0 = f)
    (hstep : ∀ t x, F (t + 1) x = deathProb p (diploidCollision N) x +
      ∑ y, killedStep p (diploidCollision N) x y * F t y) (t : ℕ) :
    (diploidLifeTable p hp hs N hN hSurvival).expectN t (founderIdentity f) =
      founderIdentity (F t) := by
  induction t with
  | zero => simp [hzero]
  | succ t ih =>
    rw [FinChain.expectN_succ, ih]
    funext s
    cases s with
    | none =>
      rw [FinChain.expect_apply, Fintype.sum_option]
      simp [diploidLifeTable, pairChain, founderIdentity]
    | some x =>
      exact (diploid_annual_identity p hp hs N hN hSurvival (F t) x).trans (hstep t x).symm

end Rhone.MarkovChain.DiploidAgePhases
