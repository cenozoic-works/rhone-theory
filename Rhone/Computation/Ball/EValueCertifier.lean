/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic
public import Rhone.Computation.Ball.Sqrt
public import Rhone.Computation.Ball.Pow

/-! # Executable dyadic-ball e-value certifier -/

@[expose] public section
namespace Rhone.Computation.Ball.EValueCertifier

def evalBettingStepBall (lam : Rat) (z : Ball.Dyadic) (e : Int) : Ball.Dyadic :=
  Ball.add BallPow.oneBall (Ball.mul (Ball.roundBounds lam lam e) z e) e

def evalBettingWealthBall (steps : Array (Rat × Ball.Dyadic)) (e : Int) : Ball.Dyadic :=
  steps.foldl (fun acc p => Ball.mul acc (evalBettingStepBall p.1 p.2 e) e) BallPow.oneBall

def evalBettingWealthBallSafe (steps : Array (Rat × Ball.Dyadic)) (e : Int) :
    Option Ball.Dyadic :=
  if BallPow.checkExponentBound e then some (evalBettingWealthBall steps e) else none

def evalScoreBettingBall (lam : Rat) (scores : Array Rat) (e : Int) : Ball.Dyadic :=
  scores.foldl
    (fun acc z => Ball.mul acc (Ball.roundBounds (1 + lam * z) (1 + lam * z) e) e)
    BallPow.oneBall

def decideConfidenceSetRejectionBall (α δ : Rat) (b : Ball.Dyadic) : Bool :=
  decide (δ < α ∧ 1 / (α - δ) ≤ b.lower)

def decideConfidenceSetMembershipBall (α δ : Rat) (b : Ball.Dyadic) : Bool :=
  !decideConfidenceSetRejectionBall α δ b

def decideConfidenceSetInnerWitnessBall (α δ : Rat) (b : Ball.Dyadic) : Bool :=
  decide (δ < α ∧ b.upper < 1 / (α - δ))

def filterPossibilityGridBall {Θ : Type} (grid : Array Θ) (B : Θ → Ball.Dyadic)
    (α δ : Rat) : Array Θ :=
  grid.filter fun θ => decideConfidenceSetMembershipBall α δ (B θ)

def ebhCountLeBall (α : Rat) (bs : Array Ball.Dyadic) (k : Nat) : Nat :=
  (bs.filter fun b => decide ((bs.size : Rat) ≤ α * (k : Rat) * b.lower)).size

def ebhCountBallAux (α : Rat) (bs : Array Ball.Dyadic) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if k + 1 ≤ ebhCountLeBall α bs (k + 1) then k + 1
    else ebhCountBallAux α bs k

def ebhCountBall (α : Rat) (bs : Array Ball.Dyadic) : Nat :=
  ebhCountBallAux α bs bs.size

def ebhRejectBall (α : Rat) (bs : Array Ball.Dyadic) : Array Bool :=
  let k := ebhCountBall α bs
  if k = 0 then Array.replicate bs.size false
  else bs.map fun b => decide ((bs.size : Rat) ≤ α * (k : Rat) * b.lower)

inductive AbbaPattern where
  | bbaa
  | abba
  | baba
  | other
  deriving BEq, DecidableEq, Inhabited

def twoTimeWfScoreBall (n1 n2 k1 k2 : Nat) : Rat :=
  (k2 : Rat) / (n2 : Rat) - (k1 : Rat) / (n1 : Rat)

def treeBalanceScoreBall (b : Bool) : Rat :=
  if b then 2 / 3 else -(1 / 3)

def noisyStrataScoreBall (wb : Bool × Bool) : Rat :=
  (if wb.1 then 1 else 0) - (if wb.2 then 1 else 0)

def pattersonF4ScoreBall (nA nB nC nD kA kB kC kD : Nat) : Rat :=
  ((kA : Rat) / (nA : Rat) - (kB : Rat) / (nB : Rat)) *
    ((kC : Rat) / (nC : Rat) - (kD : Rat) / (nD : Rat))

def abbaScoreBall : AbbaPattern → Rat
  | .abba => 1
  | .baba => -1
  | _ => 0

def kingScoreBall (φ0 : Rat) (g1 g2 : Nat) : Rat :=
  ((if g1 = 1 ∧ g2 = 1 then (1 : Rat) else 0) -
    2 * (if (g1 = 0 ∧ g2 = 2) ∨ (g1 = 2 ∧ g2 = 0) then (1 : Rat) else 0) -
    φ0 * ((if g1 = 1 then (1 : Rat) else 0) + (if g2 = 1 then (1 : Rat) else 0))) / 2

def ldscScoreBall (B χHi χLo : Rat) : Rat :=
  (χHi - χLo) / B

inductive EValueCertRequest where
  | twoTimeWf (lam α δ : Rat) (e : Int) (n1 n2 : Nat) (obs : Array (Nat × Nat))
  | treeBalance (lam α δ : Rat) (e : Int) (obs : Array Bool)
  | noisyStrata (lam α δ : Rat) (e : Int) (obs : Array (Bool × Bool))
  | pattersonF4 (lam α δ : Rat) (e : Int) (nA nB nC nD : Nat)
      (obs : Array (Nat × Nat × Nat × Nat))
  | abbaBaba (lam α δ : Rat) (e : Int) (obs : Array AbbaPattern)
  | kingKinship (φ0 lam α δ : Rat) (e : Int) (obs : Array (Nat × Nat))
  | ldsc (B lam α δ : Rat) (e : Int) (obs : Array (Rat × Rat))
  | ebh (α : Rat) (minRejections : Nat) (balls : Array Ball.Dyadic)

def requestScores : EValueCertRequest → Array Rat
  | .twoTimeWf _ _ _ _ n1 n2 obs => obs.map fun p => twoTimeWfScoreBall n1 n2 p.1 p.2
  | .treeBalance _ _ _ _ obs => obs.map treeBalanceScoreBall
  | .noisyStrata _ _ _ _ obs => obs.map noisyStrataScoreBall
  | .pattersonF4 _ _ _ _ nA nB nC nD obs =>
    obs.map fun p => pattersonF4ScoreBall nA nB nC nD p.1 p.2.1 p.2.2.1 p.2.2.2
  | .abbaBaba _ _ _ _ obs => obs.map abbaScoreBall
  | .kingKinship φ0 _ _ _ _ obs => obs.map fun p => kingScoreBall φ0 p.1 p.2
  | .ldsc B _ _ _ _ obs => obs.map fun p => ldscScoreBall B p.1 p.2
  | .ebh _ _ _ => #[]

def evalEValueCertBall (req : EValueCertRequest) : Option Ball.Dyadic :=
  match req with
  | .twoTimeWf lam _ _ e _ _ _
  | .treeBalance lam _ _ e _
  | .noisyStrata lam _ _ e _
  | .pattersonF4 lam _ _ e _ _ _ _ _
  | .abbaBaba lam _ _ e _
  | .kingKinship _ lam _ _ e _
  | .ldsc _ lam _ _ e _ =>
    if BallPow.checkExponentBound e then
      some (evalScoreBettingBall lam (requestScores req) e)
    else none
  | .ebh _ _ _ => none

def evalEValueCert (req : EValueCertRequest) : Bool :=
  match req with
  | .twoTimeWf lam α δ e _ _ _
  | .treeBalance lam α δ e _
  | .noisyStrata lam α δ e _
  | .pattersonF4 lam α δ e _ _ _ _ _
  | .abbaBaba lam α δ e _
  | .kingKinship _ lam α δ e _
  | .ldsc _ lam α δ e _ =>
    BallPow.checkExponentBound e &&
      decideConfidenceSetRejectionBall α δ (evalScoreBettingBall lam (requestScores req) e)
  | .ebh α minRej balls =>
    decide (0 < α ∧ minRej ≤ ebhCountBall α balls)

end Rhone.Computation.Ball.EValueCertifier
