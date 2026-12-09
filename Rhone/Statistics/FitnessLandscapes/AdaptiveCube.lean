/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Data.List.Sort

/-! # Finite strong-selection adaptive walks on the three-cube -/

@[expose] public section

namespace Rhone.Statistics.AdaptiveCube

abbrev Vertex := Fin 8
abbrev Landscape := Vertex → Fin 8

def neighbors (v : Vertex) : List Vertex :=
  [1, 2, 4].map fun mask => Fin.ofNat 8 (Nat.xor v.val mask)

def gain (f : Landscape) (v u : Vertex) : Nat :=
  (f u).val - (f v).val

def uphill (f : Landscape) (v : Vertex) : List Vertex :=
  (neighbors v).filter fun u => decide ((f v).val < (f u).val)

def exitRate (f : Landscape) (v : Vertex) : Nat :=
  ((uphill f v).map (gain f v)).sum

theorem uphill_strict {f : Landscape} {v u : Vertex} (h : u ∈ uphill f v) :
    (f v).val < (f u).val :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem exitRate_pos {f : Landscape} {v : Vertex} (h : uphill f v ≠ []) :
    0 < exitRate f v := by
  unfold exitRate
  apply List.sum_pos
  · intro rate hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    exact Nat.sub_pos_of_lt (uphill_strict hu)
  · simpa using h

private theorem uphill_eq_nil_of_top {f : Landscape} {v : Vertex} (h : 7 ≤ (f v).val) :
    uphill f v = [] := by
  cases hu : uphill f v with
  | nil => rfl
  | cons u rest =>
    have hm : u ∈ uphill f v := by rw [hu]; simp
    have hstrict := uphill_strict hm
    have hbound := (f u).isLt
    omega

def bellman (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat)
    (next : Vertex → Rat) (v : Vertex) : Rat :=
  if (uphill f v).isEmpty then terminal v
  else
    hold (exitRate f v) +
      ((uphill f v).map (fun u => (gain f v u : Rat) * next u)).sum / (exitRate f v : Rat)

private theorem bellman_congr (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat)
    (next₁ next₂ : Vertex → Rat) (v : Vertex)
    (h : ∀ u ∈ uphill f v, next₁ u = next₂ u) :
    bellman f terminal hold next₁ v = bellman f terminal hold next₂ v := by
  have hmap : (uphill f v).map (fun u => (gain f v u : Rat) * next₁ u) =
      (uphill f v).map (fun u => (gain f v u : Rat) * next₂ u) :=
    List.map_congr_left (fun u hu => by rw [h u hu])
  simp only [bellman, hmap]

def solve (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat) :
    Nat → Vertex → Rat
  | 0, v => if (uphill f v).isEmpty then terminal v else 0
  | n + 1, v => bellman f terminal hold (solve f terminal hold n) v

theorem solve_stabilizes (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat)
    (n : Nat) (v : Vertex) (h : 7 ≤ (f v).val + n) :
    solve f terminal hold (n + 1) v = solve f terminal hold n v := by
  induction n generalizing v with
  | zero =>
    have hu : uphill f v = [] := uphill_eq_nil_of_top (by omega)
    simp [solve, bellman, hu]
  | succ n ih =>
    change bellman f terminal hold (solve f terminal hold (n + 1)) v =
      bellman f terminal hold (solve f terminal hold n) v
    apply bellman_congr
    intro u hu
    have hstrict := uphill_strict hu
    exact ih u (by omega)

def solveToPeak (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat)
    (v : Vertex) : Rat :=
  solve f terminal hold 7 v

theorem solveToPeak_bellman (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat)
    (v : Vertex) :
    solveToPeak f terminal hold v = bellman f terminal hold (solveToPeak f terminal hold) v := by
  exact (solve_stabilizes f terminal hold 7 v (by omega)).symm

theorem solveToPeak_unique (f : Landscape) (terminal : Vertex → Rat) (hold : Nat → Rat)
    (value : Vertex → Rat) (hv : ∀ v, value v = bellman f terminal hold value v) :
    value = solveToPeak f terminal hold := by
  funext v
  suffices h : ∀ n (u : Vertex), 7 - (f u).val = n →
      value u = solveToPeak f terminal hold u from h _ v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    calc
      value u = bellman f terminal hold value u := hv u
      _ = bellman f terminal hold (solveToPeak f terminal hold) u := by
        apply bellman_congr
        intro w hw
        have hw' := uphill_strict hw
        exact ih (7 - (f w).val) (by omega) w rfl
      _ = solveToPeak f terminal hold u := (solveToPeak_bellman f terminal hold u).symm

def peakProbability (f : Landscape) (height : Fin 8) (start : Vertex) : Rat :=
  solveToPeak f (fun v => if f v = height then 1 else 0) (fun _ => 0) start

def meanPeakTime (f : Landscape) (start : Vertex) : Rat :=
  solveToPeak f (fun _ => 0) (fun rate => 1 / (rate : Rat)) start

def peakLaw (f : Landscape) (start : Vertex) : List Rat :=
  List.ofFn fun height => peakProbability f height start

def interactionOrder (mask : Vertex) : Nat :=
  ([0, 1, 2].filter fun j => mask.val.testBit j).length

def walshCoefficient (f : Landscape) (mask : Vertex) : Int :=
  (List.ofFn fun v : Vertex =>
    let shared := Fin.ofNat 8 (Nat.land v.val mask.val)
    if interactionOrder shared % 2 = 0 then Int.ofNat (f v).val
    else -(Int.ofNat (f v).val)).sum

structure Summaries where
  fitnessHistogram : List Nat
  edgeEffectMagnitudes : List Nat
  initialUphillEffects : List Nat
  absoluteWalshByOrder : List (List Nat)
  deriving DecidableEq

def summaries (f : Landscape) (start : Vertex) : Summaries where
  fitnessHistogram := List.insertionSort (· ≤ ·) (List.ofFn fun v : Vertex => (f v).val)
  edgeEffectMagnitudes :=
    List.insertionSort (· ≤ ·) ((List.ofFn fun v : Vertex =>
      ((neighbors v).filter fun u => decide (v.val < u.val)).map fun u =>
        gain f v u + gain f u v).flatten)
  initialUphillEffects := List.insertionSort (· ≤ ·) ((uphill f start).map (gain f start))
  absoluteWalshByOrder := (List.range 4).map fun order =>
    List.insertionSort (· ≤ ·) (((List.ofFn fun mask : Vertex => mask).filter fun mask =>
      decide (interactionOrder mask = order)).map fun mask =>
        (walshCoefficient f mask).natAbs)

def landscapeF : Landscape :=
  fun v => (#[0, 1, 3, 4, 5, 6, 2, 7] : Array (Fin 8))[v.val]

def landscapeG : Landscape :=
  fun v => (#[0, 1, 3, 6, 5, 2, 4, 7] : Array (Fin 8))[v.val]

theorem summaries_F :
    summaries landscapeF 0 =
      ⟨[0, 1, 2, 3, 4, 5, 6, 7],
       [1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 5], [1, 3, 5],
       [[28], [4, 8, 12], [4, 4, 8], [4]]⟩ := by
  decide +kernel

theorem summaries_F_eq_G : summaries landscapeF 0 = summaries landscapeG 0 := by
  decide +kernel

theorem peakLaw_F : peakLaw landscapeF 0 = [0, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

theorem peakLaw_G : peakLaw landscapeG 0 = [0, 0, 0, 0, 0, 7/12, 0, 5/12] := by
  decide +kernel

theorem meanPeakTime_F : meanPeakTime landscapeF 0 = 127/72 := by
  decide +kernel

theorem meanPeakTime_G : meanPeakTime landscapeG 0 = 125/216 := by
  decide +kernel

theorem summaries_insufficient :
    ∃ f g : Landscape, summaries f 0 = summaries g 0 ∧
      peakLaw f 0 ≠ peakLaw g 0 ∧ meanPeakTime f 0 ≠ meanPeakTime g 0 := by
  refine ⟨landscapeF, landscapeG, summaries_F_eq_G, ?_, ?_⟩
  · rw [peakLaw_F, peakLaw_G]
    decide +kernel
  · rw [meanPeakTime_F, meanPeakTime_G]
    decide +kernel

end Rhone.Statistics.AdaptiveCube
