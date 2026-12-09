/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init

/-! # Exact rational linear-system certificate checks -/

@[expose] public section
namespace Rhone.Computation.LinearCert

abbrev Vector (n : Nat) := Fin n → Rat
abbrev Mat (m n : Nat) := Fin m → Fin n → Rat

def matrixFromArray (m n : Nat) (data : Array Rat) : Option (Mat m n) :=
  if data.size = m * n then some (fun i j => data.getD (i.val * n + j.val) 0)
  else none

def vectorFromArray (n : Nat) (data : Array Rat) : Option (Vector n) :=
  if data.size = n then some (fun i => data.getD i.val 0) else none

def allFin {n : Nat} (p : Fin n → Bool) : Bool := (List.ofFn p).all id

def dot {n : Nat} (a b : Vector n) : Rat :=
  (List.ofFn fun i => a i * b i).sum

def mulVec {m n : Nat} (A : Mat m n) (x : Vector n) : Vector m :=
  fun i => dot (A i) x

def mul {m n k : Nat} (A : Mat m n) (B : Mat n k) : Mat m k :=
  fun i j => dot (A i) (fun t => B t j)

def checkIdentity {n : Nat} (A : Mat n n) : Bool :=
  allFin fun i => allFin fun j => decide (A i j = if i = j then 1 else 0)

def checkLeftInverse {n : Nat} (A B : Mat n n) : Bool := checkIdentity (mul B A)

def checkResidual {n : Nat} (A : Mat n n) (b x : Vector n) : Bool :=
  allFin fun i => decide (mulVec A x i = b i)

def checkExact {n : Nat} (A B : Mat n n) (b x : Vector n) : Bool :=
  checkLeftInverse A B && checkResidual A b x

def checkMMatrix {n : Nat} (A B : Mat n n) : Bool :=
  checkLeftInverse A B &&
    allFin (fun i => allFin fun j => decide (0 ≤ B i j)) &&
    allFin (fun i => allFin fun j => decide (i ≠ j → A i j ≤ 0))

def checkSupersolution {n : Nat} (A B : Mat n n) (b x u : Vector n) : Bool :=
  checkMMatrix A B && allFin (fun i => decide (0 ≤ u i)) &&
    allFin (fun i => decide ((b i - mulVec A x i).abs ≤ mulVec A u i))

def checkScaledMMatrix {n : Nat} (A : Mat n n) (w : Vector n) : Bool :=
  allFin (fun i => decide (0 < w i)) &&
    allFin (fun i => decide (0 < mulVec A w i)) &&
    allFin (fun i => allFin fun j => decide (i ≠ j → A i j ≤ 0))

def checkScaledExact {n : Nat} (A : Mat n n) (w b x : Vector n) : Bool :=
  checkScaledMMatrix A w && checkResidual A b x

def checkScaledSupersolution {n : Nat} (A : Mat n n) (w b x u : Vector n) : Bool :=
  checkScaledMMatrix A w && allFin (fun i => decide (0 ≤ u i)) &&
    allFin (fun i => decide ((b i - mulVec A x i).abs ≤ mulVec A u i))

def checkGramLower {m n : Nat} (A : Mat n n) (C : Mat m n) (lambda : Rat) : Bool :=
  decide (0 < lambda) && allFin (fun i => allFin fun j =>
    decide (A i j = (if i = j then lambda else 0) +
      dot (fun k => C k i) (fun k => C k j)))

def checkSPDResidual {m n : Nat} (A : Mat n n) (C : Mat m n)
    (lambda : Rat) (b x : Vector n) (radius : Rat) : Bool :=
  checkGramLower A C lambda && decide (0 ≤ radius) &&
    decide (dot (fun i => b i - mulVec A x i) (fun i => b i - mulVec A x i) ≤
      lambda * lambda * radius * radius)

end Rhone.Computation.LinearCert
