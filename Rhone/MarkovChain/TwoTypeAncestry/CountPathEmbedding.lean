/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.ExcursionLaw
public import Rhone.MarkovChain.LumpingTrajectory

/-! # Compatible trajectory laws for finite states and the common count space -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Finset

theorem twoTypeCountProcess_pathLaw_eq_map (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (x : Fin (N + 1)) :
    ((twoTypeCountChain N w ρ ε hw hρ hε).pathLaw x).map
      (fun ω (i : ℕ) => (ω i).val) = (twoTypeCountProcess N w ρ ε hw hρ hε).pathLaw x := by
  let C := twoTypeCountChain N w ρ ε hw hρ hε
  let P := twoTypeCountProcess N w ρ ε hw hρ hε
  let f (ω : ℕ → Fin (N + 1)) (i : ℕ) := (ω i).val
  have hf : Measurable f := measurable_pi_iff.2 fun i =>
    (measurable_of_countable (fun y : Fin (N + 1) => y.val)).comp (measurable_pi_apply i)
  change (C.pathLaw x).map f = P.pathLaw x
  have : IsProbabilityMeasure ((C.pathLaw x).map f) := inferInstance
  apply measure_ext_of_cylinder
  intro m z
  let A : Set (ℕ → ℕ) := {ω | ∀ i ≤ m, ω i = z i}
  have hA : MeasurableSet A := by
    have he : A = ⋂ i : ℕ, ⋂ (_ : i ≤ m), (fun ω => ω i) ⁻¹' {z i} := by
      ext ω
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurable_pi_apply i (measurableSet_singleton _)
  change ((C.pathLaw x).map f) A = (P.pathLaw x) A
  rw [Measure.map_apply hf hA]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  change (C.pathLaw x).real (f ⁻¹' A) = (P.pathLaw x).real A
  change _ = (P.pathLaw x).real {ω | ∀ i ≤ m, ω i = z i}
  rw [P.pathLaw_real_cylinder]
  by_cases hz : ∀ i ≤ m, z i ≤ N
  · let u (i : ℕ) : Fin (N + 1) := ⟨min (z i) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hu (i : ℕ) (hi : i ≤ m) : (u i).val = z i := min_eq_left (hz i hi)
    have he : f ⁻¹' A = {ω | ∀ i ≤ m, ω i = u i} := by
      ext ω
      constructor
      · intro h i hi
        exact Fin.ext ((show (ω i).val = z i from h i hi).trans (hu i hi).symm)
      · intro h i hi
        exact (congrArg Fin.val (h i hi)).trans (hu i hi)
    have hx : (x = u 0) ↔ (x : ℕ) = z 0 := by
      rw [← hu 0 (Nat.zero_le _)]
      exact Fin.ext_iff
    rw [he, C.pathLaw_real_cylinder, if_congr hx rfl rfl]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [← hu i hi'.le, ← hu (i + 1) hi']
    dsimp [P]
    rw [twoTypeCountProcess_step_real, min_eq_left (Nat.lt_succ_iff.mp (u i).isLt)]
    rfl
  · have hbad : ∃ i, i ≤ m ∧ N < z i := by push Not at hz; exact hz
    obtain ⟨i, hi, hz'⟩ := hbad
    have he : f ⁻¹' A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hh : (ω i).val = z i := hω i hi
      exact hz'.not_ge (hh ▸ Nat.lt_succ_iff.mp (ω i).isLt)
    rw [he, measureReal_empty]
    cases i with
    | zero =>
      have hneq : (x : ℕ) ≠ z 0 := fun h => hz'.not_ge (h ▸ Nat.lt_succ_iff.mp x.isLt)
      simp [hneq]
    | succ i =>
      have hzero : (P.step (z i)).real {z (i + 1)} = 0 := by
        dsimp [P]
        rw [twoTypeCountProcess_step_real, binomRow, Nat.choose_eq_zero_of_lt hz']
        simp
      rw [prod_eq_zero (mem_range.2 hi) hzero, mul_zero]

end Rhone.MarkovChain
