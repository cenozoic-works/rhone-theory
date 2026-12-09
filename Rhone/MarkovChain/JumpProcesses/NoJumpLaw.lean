/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FirstJumpLaw

/-! # Measuring no departure on compact finite-chain paths -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Finset External.RandomTrees.Skorokhod

theorem disjoint_firstDestinationEvent {S : Type*} [TopologicalSpace S] {T : ℝ}
    (hT : 0 < T) {x y z : S} (hy : y ≠ x) (hz : z ≠ x) (hyz : y ≠ z) :
    Disjoint (firstDestinationEvent hT x y) (firstDestinationEvent hT x z) := by
  apply Set.disjoint_left.2
  intro p hp hq
  obtain ⟨i, hi, hbefore⟩ := hp
  obtain ⟨j, hj, hbefore'⟩ := hq
  rcases lt_trichotomy (firstJumpProbe hT i) (firstJumpProbe hT j) with hlt | he | hgt
  · obtain h | h := hbefore' i hlt
    · exact hy (hi.symm.trans h)
    · exact hyz (hi.symm.trans h)
  · exact hyz (hi.symm.trans ((congrArg (fun t => p t) he).trans hj))
  · obtain h | h := hbefore j hgt
    · exact hz (hj.symm.trans h)
    · exact hyz (h.symm.trans hj)

def noDepartureEvent {S : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace S]
    {T : ℝ} (hT : 0 < T) (x : S) : Set (D T S) :=
  (⋃ y ∈ (univ : Finset S).erase x, firstDestinationEvent hT x y)ᶜ

theorem measurableSet_noDepartureEvent {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {T : ℝ}
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 < T) (x : S) :
    MeasurableSet (noDepartureEvent hT x) :=
  (MeasurableSet.biUnion (univ.erase x).finite_toSet.countable
    (fun y _ => measurableSet_firstDestinationEvent hT x y)).compl

theorem mul_integral_exp_neg_rate (r T : ℝ) :
    r * (∫ u in (0 : ℝ)..T, Real.exp (-(r * u))) = 1 - Real.exp (-(r * T)) := by
  let f (u : ℝ) := -Real.exp (-(r * u))
  have hf (u : ℝ) : HasDerivAt f (r * Real.exp (-(r * u))) u := by
    have h := (((hasDerivAt_id u).const_mul r).neg.exp).neg
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one, Pi.neg_apply]
      ring
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u)
    ((by fun_prop : Continuous (fun u : ℝ => r * Real.exp (-(r * u)))).intervalIntegrable _ _)]
  simp [f, sub_eq_add_neg, add_comm]

theorem RateChain.pathProbabilityMeasure_real_noDeparture {S : Type*}
    [Fintype S] [DecidableEq S] [MetricSpace S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (R : RateChain S) (x : S) (hT : 0 < T) :
    (R.pathProbabilityMeasure x hT : Measure (D T S)).real (noDepartureEvent hT x) =
      Real.exp (-(R.rate x * T)) := by
  let M : Measure (D T S) := R.pathProbabilityMeasure x hT
  let D := univ.erase x
  let E := ⋃ y ∈ D, firstDestinationEvent hT x y
  have hE : MeasurableSet E := MeasurableSet.biUnion D.finite_toSet.countable
    (fun y _ => measurableSet_firstDestinationEvent hT x y)
  have hD : Set.PairwiseDisjoint (D : Set S) (firstDestinationEvent hT x) := by
    intro y hy z hz hyz
    exact disjoint_firstDestinationEvent hT (ne_of_mem_erase hy) (ne_of_mem_erase hz) hyz
  change M.real Eᶜ = _
  rw [measureReal_compl hE, probReal_univ]
  have hsum : M.real E = ∑ y ∈ D, R.Q x y *
      ∫ u in (0 : ℝ)..T, Real.exp (-(R.rate x * u)) := by
    rw [measureReal_biUnion_finset hD (fun y _ => measurableSet_firstDestinationEvent hT x y)]
    apply sum_congr rfl
    intro y hy
    exact R.pathProbabilityMeasure_real_firstDestination x y (ne_of_mem_erase hy).symm hT
  rw [hsum, ← sum_mul, ← R.rate_eq_sum, mul_integral_exp_neg_rate]
  ring

end Rhone.MarkovChain
