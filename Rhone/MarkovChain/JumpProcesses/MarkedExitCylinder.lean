/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.LumpingTrajectory

/-! # The finite prefix law of a prescribed word after the first exit -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Finset MeasureTheory

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
def delayedExitWord (x : S) (word : ℕ → S) (delay time : ℕ) : S :=
  if time ≤ delay then x else word (time - delay)

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem delayedExitWord_add {x : S} {word : ℕ → S} (hstart : word 0 = x)
    (delay time : ℕ) : delayedExitWord x word delay (delay + time) = word time := by
  cases time with
  | zero => simp [delayedExitWord, hstart]
  | succ time =>
    have hlt : ¬ delay + (time + 1) ≤ delay := by omega
    simp [delayedExitWord, hlt]

theorem pathLaw_real_delayedExitWord_cylinder (C : FinChain S) (x : S) (word : ℕ → S)
    (hstart : word 0 = x) (delay length : ℕ) :
    (C.pathLaw x).real {ω | ∀ t ≤ delay + length, ω t = delayedExitWord x word delay t} =
      C.P x x ^ delay * ∏ t ∈ range length, C.P (word t) (word (t + 1)) := by
  classical
  rw [C.pathLaw_real_cylinder, show delayedExitWord x word delay 0 = x by simp [delayedExitWord],
    ite_eq_left rfl, one_mul, prod_range_add]
  have hfront : (∏ t ∈ range delay,
      C.P (delayedExitWord x word delay t) (delayedExitWord x word delay (t + 1))) =
      C.P x x ^ delay := by
    calc
      _ = ∏ _ ∈ range delay, C.P x x := by
        refine prod_congr rfl fun t ht => ?_
        have h := mem_range.mp ht
        simp [delayedExitWord, h.le, Nat.succ_le_of_lt h]
      _ = _ := by rw [prod_const, card_range]
  rw [hfront]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  rw [delayedExitWord_add hstart, Nat.add_assoc, delayedExitWord_add hstart]

theorem pathLaw_real_iUnion_delayedExitWord_cylinder (C : FinChain S) (x : S) (word : ℕ → S)
    (hstart : word 0 = x) (hexit : word 1 ≠ x) {length : ℕ} (hlen : 0 < length) (m : ℕ) :
    (C.pathLaw x).real
      (⋃ j : Fin m, {ω | ∀ t ≤ j.val + length, ω t = delayedExitWord x word j.val t}) =
      ∑ j ∈ range m, C.P x x ^ j * ∏ t ∈ range length, C.P (word t) (word (t + 1)) := by
  classical
  let E (j : Fin m) : Set (ℕ → S) :=
    {ω | ∀ t ≤ j.val + length, ω t = delayedExitWord x word j.val t}
  have hm (j : Fin m) : MeasurableSet (E j) := by
    rw [show E j = ⋂ t : ℕ, ⋂ (_ : t ≤ j.val + length),
      (fun ω : ℕ → S => ω t) ⁻¹' {delayedExitWord x word j.val t} by ext ω; simp [E]]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      measurable_pi_apply t (measurableSet_singleton _)
  have hseparate (a b : Fin m) (hab : a.val < b.val) : Disjoint (E a) (E b) := by
    refine Set.disjoint_left.2 fun ω ha hb => ?_
    have ha' := ha (a.val + 1) (by omega)
    have hb' := hb (a.val + 1) (by omega)
    rw [delayedExitWord_add hstart] at ha'
    rw [delayedExitWord, ite_eq_left (by omega : a.val + 1 ≤ b.val)] at hb'
    exact hexit (ha'.symm.trans hb')
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact hseparate a b h
    · exact (hseparate b a h).symm
  change (C.pathLaw x).real (⋃ j, E j) = _
  rw [measureReal_iUnion_fintype hd hm, ← Fin.sum_univ_eq_sum_range
    (fun j : ℕ => C.P x x ^ j * ∏ t ∈ range length, C.P (word t) (word (t + 1)))]
  exact sum_congr rfl fun j _ => C.pathLaw_real_delayedExitWord_cylinder x word hstart j.val length

end Rhone.MarkovChain.FinChain
