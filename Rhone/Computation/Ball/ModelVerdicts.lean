/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic
public import Rhone.Computation.Ball.Sqrt
public import Rhone.Computation.Ball.Pow
public import Rhone.Computation.Ball.Exp
public import Rhone.Computation.Ball.Log
public import Rhone.Computation.Ball.EValueCertifier

/-! # Pure dyadic-ball certifier kernel for model verdicts -/

@[expose] public section
namespace Rhone.Computation.Ball.ModelVerdicts

def absRat (q : Rat) : Rat :=
  if q < 0 then -q else q

def piBall (e : Int) : Ball.Dyadic :=
  Ball.roundBounds (3141592 / 1000000) (3141593 / 1000000) e

inductive EcoEvoVerdict where
  | PERSISTENT
  | EXTINCTION_RISK
  | UNCERTAIN
  deriving BEq, DecidableEq, Inhabited

inductive ThresholdVerdict where
  | ABOVE_THRESHOLD
  | BELOW_THRESHOLD
  | UNCERTAIN
  deriving BEq, DecidableEq, Inhabited

inductive BettingVerdict where
  | REJECT
  | SAFE_CONTINUE
  | UNINFORMATIVE
  deriving BEq, DecidableEq, Inhabited

def argBetaAlgebraicBall (C ρ Δx : Rat) (m : Nat) (e : Int) : Option Ball.Dyadic :=
  if BallPow.checkExponentBound e && decide (0 ≤ C ∧ 0 < ρ ∧ 0 < Δx) then
    let den := 1 + ρ * (m : Rat) * Δx
    if 0 < den then some (Ball.roundBounds (C / den) (C / den) e) else none
  else none

def argDeltaMixingBall (C ρ Δx : Rat) (m K_eff : Nat) (e : Int) : Option Ball.Dyadic :=
  if BallPow.checkExponentBound e && decide (0 ≤ C ∧ 0 < ρ ∧ 0 < Δx) then
    let den := 1 + ρ * (m : Rat) * Δx
    if 0 < den then
      let val := ((K_eff - 1 : Nat) : Rat) * C / den
      some (Ball.roundBounds val val e)
    else none
  else none

def argStrideCertifiedBall (C ρ Δx εTarget : Rat) (m K_eff : Nat) (e : Int) : Bool :=
  match argDeltaMixingBall C ρ Δx m K_eff e with
  | some b => decide (0 < εTarget ∧ b.upper ≤ εTarget)
  | none => false

def kCritBall (rMax VG VS : Rat) (e : Int) : Option Ball.Dyadic :=
  if BallPow.checkExponentBound e && decide (0 < rMax ∧ 0 < VG ∧ 0 < VS) then
    (BallSqrt.sqrtPoint (2 * rMax / VS) e).map fun s =>
      Ball.mul (Ball.roundBounds VG VG e) s e
  else none

def certifyEcoEvoVerdict (rMax VG VS k : Rat) (e : Int) : EcoEvoVerdict :=
  let ak := absRat k
  match kCritBall rMax VG VS e with
  | none => .UNCERTAIN
  | some kc =>
    if ak < kc.lower then .PERSISTENT
    else if kc.upper < ak then .EXTINCTION_RISK
    else .UNCERTAIN

def certifyEcoEvoPersistence (rMax VG VS k : Rat) (e : Int) : Bool :=
  certifyEcoEvoVerdict rMax VG VS k e == .PERSISTENT

def certifyEcoEvoExtinction (rMax VG VS k : Rat) (e : Int) : Bool :=
  certifyEcoEvoVerdict rMax VG VS k e == .EXTINCTION_RISK

def rescueSupplyRat (N0 d Ub pest f0 : Rat) : Rat :=
  N0 * (f0 * pest + Ub * pest / d)

def rescueProbBall (N0 d Ub pest f0 : Rat) (n : Nat) (e : Int)
    (steps : List Int) : Option Ball.Dyadic :=
  if BallPow.checkExponentBound e && steps.all BallPow.checkExponentBound &&
      decide (0 ≤ N0 ∧ 0 < d ∧ 0 ≤ Ub ∧ 0 ≤ pest ∧ 0 ≤ f0) then
    (BallExp.enclosePoint (-(rescueSupplyRat N0 d Ub pest f0)) n e steps).map fun ex =>
      Ball.sub BallPow.oneBall ex e
  else none

def certifyRescueThreshold (N0 d Ub pest f0 target : Rat) (n : Nat) (e : Int)
    (steps : List Int) : ThresholdVerdict :=
  match rescueProbBall N0 d Ub pest f0 n e steps with
  | none => .UNCERTAIN
  | some b =>
    if target ≤ b.lower then .ABOVE_THRESHOLD
    else if b.upper < target then .BELOW_THRESHOLD
    else .UNCERTAIN

def mmqWaveSpeedBall (D s eps : Rat) (kLog : Int) (nLog : Nat)
    (e : Int) : Option Ball.Dyadic :=
  if BallPow.checkExponentBound e && BallPow.checkExponentBound kLog &&
      decide (0 < D ∧ 0 < s ∧ 0 < eps ∧ eps < 1) then
    (BallSqrt.sqrtPoint (D * s) e).bind fun sq =>
      (BallLog.enclosePoint (1 / eps) kLog nLog e).bind fun logInv =>
        let twoSq := Ball.mul ⟨2, 0, 0⟩ sq e
        let piSq := BallPow.powNat (piBall e) 2 e
        let num := Ball.mul piSq sq e
        let logSq := BallPow.powNat logInv 2 e
        (Ball.div num logSq e).map fun corr => Ball.sub twoSq corr e
  else none

def certifyMmqSpeedBounds (D s eps lo hi : Rat) (kLog : Int) (nLog : Nat)
    (e : Int) : Bool :=
  match mmqWaveSpeedBall D s eps kLog nLog e with
  | some b => decide (lo ≤ b.lower ∧ b.upper ≤ hi)
  | none => false

def compositeBudget (Δ_arg Δ_ped ε_cal : Rat) : Rat :=
  Δ_arg + Δ_ped + ε_cal

def decideCompositeBettingVerdict (α Δ_arg Δ_ped ε_cal : Rat)
    (b : Ball.Dyadic) : BettingVerdict :=
  let Δ := compositeBudget Δ_arg Δ_ped ε_cal
  if 0 ≤ Δ_arg ∧ 0 ≤ Δ_ped ∧ 0 ≤ ε_cal ∧ Δ < α then
    let thresh := 1 / (α - Δ)
    if thresh < b.lower then .REJECT
    else if b.upper ≤ thresh then .SAFE_CONTINUE
    else .UNINFORMATIVE
  else .UNINFORMATIVE

def anytimeBettingCertifyBall (α Δ_arg Δ_ped ε_cal : Rat) (e : Int)
    (steps : Array (Rat × Ball.Dyadic)) : BettingVerdict :=
  if !BallPow.checkExponentBound e then .UNINFORMATIVE
  else decideCompositeBettingVerdict α Δ_arg Δ_ped ε_cal
    (Rhone.Computation.Ball.EValueCertifier.evalBettingWealthBall steps e)

def anytimeBettingCertify (α Δ_arg Δ_ped ε_cal lam : Rat) (e : Int)
    (scores : Array Rat) : BettingVerdict :=
  if !(BallPow.checkExponentBound e &&
      scores.toList.all (fun z => decide (0 ≤ 1 + lam * z))) then
    .UNINFORMATIVE
  else decideCompositeBettingVerdict α Δ_arg Δ_ped ε_cal
    (Rhone.Computation.Ball.EValueCertifier.evalScoreBettingBall lam scores e)

def evalBettingRunningMaxBall (lam : Rat) (scores : Array Rat) (e : Int) : Ball.Dyadic :=
  (scores.foldl (fun st z =>
    let step := Ball.roundBounds (1 + lam * z) (1 + lam * z) e
    let w := Ball.mul st.1 step e
    let mx := Ball.roundBounds (max st.2.lower w.lower) (max st.2.upper w.upper) e
    (w, mx)) (BallPow.oneBall, BallPow.oneBall)).2

def anytimeRunningMaxCertify (α Δ_arg Δ_ped ε_cal lam : Rat) (e : Int)
    (scores : Array Rat) : BettingVerdict :=
  if !(BallPow.checkExponentBound e &&
      scores.toList.all (fun z => decide (0 ≤ 1 + lam * z))) then
    .UNINFORMATIVE
  else decideCompositeBettingVerdict α Δ_arg Δ_ped ε_cal
    (evalBettingRunningMaxBall lam scores e)

theorem witness_arg_stride_certified :
    argStrideCertifiedBall 1 1 (1 / 10) (1 / 100) 10000 10 (-16) = true ∧
    argStrideCertifiedBall 1 1 (1 / 10) (1 / 100) 100 10 (-16) = false := by
  decide +kernel

theorem witness_eco_evo_persistence_extinction :
    certifyEcoEvoPersistence 1 (1 / 10) 1 (1 / 10) (-12) = true ∧
    certifyEcoEvoExtinction 1 (1 / 10) 1 (1 / 5) (-12) = true ∧
    certifyEcoEvoVerdict 1 (1 / 10) 1 (1414 / 10000) (-8) = .UNCERTAIN := by
  decide +kernel

theorem witness_rescue_prob_threshold :
    certifyRescueThreshold 100 (1 / 10) (1 / 1000) (1 / 10) (1 / 100)
      (1 / 10) 6 (-12) [] = .ABOVE_THRESHOLD ∧
    certifyRescueThreshold 100 (1 / 10) (1 / 1000) (1 / 10) (1 / 100)
      (1 / 4) 6 (-12) [] = .BELOW_THRESHOLD ∧
    certifyRescueThreshold 1000 (1 / 10) (1 / 1000) (1 / 10) (1 / 100)
      (4 / 5) 8 (-12) [-12, -12] = .ABOVE_THRESHOLD := by
  decide +kernel

theorem witness_mmq_wave_speed :
    certifyMmqSpeedBounds 1 1 (1 / 1024) (17 / 10) (19 / 10) 10 6 (-12) = true ∧
    certifyMmqSpeedBounds 2 1 (1 / 1024) (25 / 10) (26 / 10) 10 6 (-12) = true := by
  decide +kernel

theorem witness_anytime_betting_verdicts :
    anytimeBettingCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-12)
      (Array.replicate 6 (4 / 5)) = .REJECT ∧
    anytimeBettingCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-12)
      #[1 / 2, 1 / 2] = .SAFE_CONTINUE ∧
    anytimeBettingCertify (1 / 20) (3 / 100) (2 / 100) (1 / 100) 1 (-12)
      (Array.replicate 6 (4 / 5)) = .UNINFORMATIVE ∧
    anytimeBettingCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-20000)
      (Array.replicate 6 (4 / 5)) = .UNINFORMATIVE ∧
    anytimeBettingCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-12)
      #[4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, -(1 / 2), -(1 / 2)] = .SAFE_CONTINUE ∧
    anytimeRunningMaxCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-12)
      #[4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, -(1 / 2), -(1 / 2)] = .REJECT := by
  decide +kernel

theorem witness_dos_and_nonneg_guards :
    anytimeBettingCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-12)
      #[4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, -2] = .UNINFORMATIVE ∧
    anytimeRunningMaxCertify (1 / 20) (1 / 200) (1 / 200) 0 1 (-12)
      #[4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, 4 / 5, -2] = .UNINFORMATIVE ∧
    rescueProbBall 100 (1 / 10) (1 / 1000) (1 / 10) (1 / 100) 6 (-12) [-20000] = none ∧
    certifyRescueThreshold 100 (1 / 10) (1 / 1000) (1 / 10) (1 / 100)
      (1 / 10) 6 (-12) [-20000] = .UNCERTAIN ∧
    mmqWaveSpeedBall 1 1 (1 / 1024) 20000 6 (-12) = none ∧
    certifyMmqSpeedBounds 1 1 (1 / 1024) (17 / 10) (19 / 10) 20000 6 (-12) = false := by
  decide +kernel

end Rhone.Computation.Ball.ModelVerdicts
