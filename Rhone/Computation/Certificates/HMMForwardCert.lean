/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.LinearCert

/-! # Exact rational arithmetic certificates for an unnormalized HMM forward step -/

@[expose] public section
namespace Rhone.Computation.HMMForwardCert
open Rhone.Computation.LinearCert

def forward {n : Nat} (transition : Mat n n) (emission state : Vector n) : Vector n :=
  fun j => emission j * dot (fun i => transition i j) state

def requiredRadius {n : Nat} (transition : Mat n n)
    (emission state radius output : Vector n) : Vector n :=
  fun j => (output j - forward transition emission state j).abs +
    emission j * dot (fun i => transition i j) radius

def check {n : Nat} (transition : Mat n n)
    (emission state radius output outputRadius : Vector n) : Bool :=
  allFin (fun i => allFin (fun j => decide (0 ≤ transition i j))) &&
    allFin (fun j => decide (0 ≤ emission j)) &&
    allFin (fun i => decide (0 ≤ radius i)) &&
    allFin (fun j => decide (requiredRadius transition emission state radius output j ≤
      outputRadius j))

end Rhone.Computation.HMMForwardCert
