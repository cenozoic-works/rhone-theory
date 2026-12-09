module

public import Rhone.MarkovChain.AgeStructure.DiploidAgePhases
public import Rhone.MarkovChain.AgeStructure.DiploidAgeRenewalPhases
public import Rhone.MarkovChain.AgeStructure.DiploidAgeRenewalLimit
public import Rhone.MarkovChain.AgeStructure.DiploidAgeEffectiveLimit
public import Rhone.MarkovChain.AgeStructure.DiploidLifeTableInbreeding
public import Rhone.MarkovChain.AgeStructure.DiploidLifeTableInbreedingEffective
public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Palomar.DiploidAgeEffectiveSize

open Finset Matrix Rhone.MarkovChain Rhone.MarkovChain.DiploidAgePhases

def pairRow {L : ℕ} (p q : Age L → ℝ) :
    Matrix (Option (Phase L)) (Option (Phase L)) ℝ
  | none, none => 1
  | none, some _ => 0
  | some x, none => deathProb p q x
  | some x, some y => killedStep p q x y

private theorem finChain_eq_of_P {S : Type*} [Fintype S] {C₁ C₂ : FinChain S}
    (h : C₁.P = C₂.P) : C₁ = C₂ := by
  cases C₁
  cases C₂
  cases h
  rfl

private theorem pairChain_P_eq_pairRow {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ j, p j = 1) (q : Age L → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) :
    (pairChain p hp hs q hq hq').P = pairRow p q := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem diploidLifeTable_P_eq_pairRow {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ j, p j = 1) (N : Age L → ℕ) (hN : ∀ j, 0 < N j) (hSurvival : Antitone N) :
    (diploidLifeTable p hp hs N hN hSurvival).P = pairRow p (diploidCollision N) := by
  funext i j
  cases i <;> cases j <;> rfl

section Bridge

/-- Source: felsenstein1971, pp. 582–585, 595–596. -/
theorem diploid_annual_identity {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)
    (C : FinChain (Option (Phase L))) (hC : C.P = pairRow p (diploidCollision N))
    (f : Phase L → ℝ) (x : Phase L) :
    C.expect (founderIdentity f) (some x) =
      deathProb p (diploidCollision N) x +
        ∑ y, killedStep p (diploidCollision N) x y * f y := by
  rw [finChain_eq_of_P (hC.trans (diploidLifeTable_P_eq_pairRow p hp hs N hN hSurvival).symm)]
  exact DiploidAgePhases.diploid_annual_identity p hp hs N hN hSurvival f x

/-- Source: felsenstein1971, pp. 582–586, 595–596. -/
theorem periodic_phase_obstruction {L d : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)
    (C : FinChain (Option (Phase L))) (hC : C.P = pairRow p (diploidCollision N))
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) (t : ℕ) (x : Phase L)
    (hx : ¬ Nat.ModEq d x.1.val x.2.val) :
    C.expectN t pairAlive (some x) = 1 := by
  rw [finChain_eq_of_P (hC.trans (diploidLifeTable_P_eq_pairRow p hp hs N hN hSurvival).symm)]
  exact DiploidAgePhases.periodic_phase_obstruction p hp hs N hN hSurvival hd t x hx

end Bridge

end Rhone.Palomar.DiploidAgeEffectiveSize
