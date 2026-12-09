/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init

/-! # Two-locus sample configurations and their string keys -/

@[expose] public section

namespace Rhone.Computation

structure Config where
  a : Array Nat
  b : Array Nat
  c : Array Nat
  deriving BEq, Inhabited

def Config.block (c : Config) : Nat × Nat :=
  let t := c.c.foldl (· + ·) 0
  (c.a.foldl (· + ·) t, c.b.foldl (· + ·) t)

def formatCounts (xs : Array Nat) : String :=
  "(" ++ String.intercalate "," (xs.toList.map toString) ++ ")"

def Config.key (c : Config) : String :=
  let rows := (List.range c.a.size).map fun i =>
    formatCounts ((List.range c.b.size).toArray.map fun j => c.c.getD (i*c.b.size+j) 0)
  s!"a={formatCounts c.a};b={formatCounts c.b};c=({String.intercalate "," rows})"

def decimalCount (digits : List Char) : Nat :=
  digits.foldl (fun n ch => min 65536 (10*n + (ch.toNat - '0'.toNat))) 0

def keyCounts (input : String) : List Nat :=
  (input.toList.splitOnP fun ch => !ch.isDigit).filterMap fun digits =>
    if digits = [] then none else some (decimalCount digits)

end Rhone.Computation
