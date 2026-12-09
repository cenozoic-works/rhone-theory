/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init
/-! # Exact finite betting transcript arithmetic -/

@[expose] public section
namespace Rhone.Computation.BettingTranscript

inductive Decision where
  | continue | accept | reject | contradictory
  deriving DecidableEq, Repr, Inhabited

structure Parameters where
  alpha : Rat
  target : Rat
  margin : Rat
  stakes : List Rat
  deriving Repr

structure Probe where
  mean : Rat
  plus : List Rat
  minus : List Rat
  deriving Repr

structure State where
  frames : Nat
  probes : List Probe
  firstDecision : Option (Nat × Decision)
  anyRejection : Bool
  deriving Repr

def validParameters (p : Parameters) : Bool :=
  decide (0 < p.alpha ∧ p.alpha < 1 ∧ 0 ≤ p.target ∧ p.target ≤ 1 ∧
    0 < p.margin ∧ p.margin ≤ 1) &&
  !p.stakes.isEmpty && decide (p.stakes.length ≤ 16) &&
  p.stakes.all (fun s => decide (0 < s ∧ s ≤ 1)) &&
  decide (p.stakes.Pairwise (fun a b => a ≠ b))

def validObservations (xs : List Rat) : Bool :=
  !xs.isEmpty && decide (xs.length ≤ 8192) && xs.all (fun x => decide (0 ≤ x ∧ x ≤ 1))

def initial (p : Parameters) : State :=
  let ones := List.replicate p.stakes.length (1 : Rat)
  { frames := 0
    probes := [max 0 (p.target - p.margin), p.target, min 1 (p.target + p.margin)].map
      (fun m => {mean := m, plus := ones, minus := ones})
    firstDecision := none, anyRejection := false }

def updateComponents (stakes wealth : List Rat) (mean sample direction : Rat) : List Rat :=
  List.zipWith (fun stake value => value * (1 + direction * stake * (sample - mean))) stakes wealth

def updateProbe (stakes : List Rat) (sample : Rat) (probe : Probe) : Probe :=
  { probe with plus := updateComponents stakes probe.plus probe.mean sample 1
               minus := updateComponents stakes probe.minus probe.mean sample (-1) }

def average (xs : List Rat) : Rat := xs.sum / xs.length

def crossed (p : Parameters) (s : State) (mean direction : Rat) : Bool :=
  s.probes.any fun probe => probe.mean == mean &&
    decide (2 / p.alpha ≤ average (if direction = 1 then probe.plus else probe.minus))

def accepts (p : Parameters) (s : State) : Bool :=
  (decide (p.target - p.margin ≤ 0) || crossed p s (p.target - p.margin) 1) &&
    (decide (1 ≤ p.target + p.margin) || crossed p s (p.target + p.margin) (-1))

def rejects (p : Parameters) (s : State) : Bool :=
  (decide (p.target + p.margin < 1) && crossed p s (p.target + p.margin) 1) ||
    (decide (0 < p.target - p.margin) && crossed p s (p.target - p.margin) (-1))

def decision (p : Parameters) (s : State) : Decision :=
  if accepts p s && rejects p s then .contradictory
  else if rejects p s then .reject
  else if accepts p s then .accept
  else .continue

def update (p : Parameters) (s : State) (sample : Rat) : State :=
  let next :=
    { s with frames := s.frames + 1, probes := s.probes.map (updateProbe p.stakes sample) }
  let d := decision p next
  { next with
    firstDecision := (match s.firstDecision with
      | some previous => some previous
      | none => if decide (d = .continue) then none else some (next.frames, d))
    anyRejection := s.anyRejection || decide (d = .reject) || decide (d = .contradictory) }

def evaluate (p : Parameters) (samples : List Rat) : Option State :=
  if validParameters p && validObservations samples then
    some (samples.foldl (update p) (initial p))
  else none

end Rhone.Computation.BettingTranscript
