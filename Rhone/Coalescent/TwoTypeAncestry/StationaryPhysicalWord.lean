/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.PhysicalBackwardChain

/-! # Stationary Bayes identity for physical parent maps -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {N : ℕ} (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)

theorem rosterPairArray_real_eq_childProb_mul_cond (r c : Fin N → Bool)
    (A : Set ((Fin N → Fin N) × (Fin N → Bool))) (hA : A ⊆ Prod.snd ⁻¹' {c}) :
    (rosterPairArray hN w hw ρ ε r).real A =
      (twoTypeRosterChain N w hw ρ ε).P r c *
        (conditionalPhysicalParentArrays hN w hw ρ ε r c).real A := by
  let μ := rosterPairArray hN w hw ρ ε r
  let B : Set ((Fin N → Fin N) × (Fin N → Bool)) := Prod.snd ⁻¹' {c}
  have hB : μ.real B = (twoTypeRosterChain N w hw ρ ε).P r c := by
    rw [measureReal_def, rosterPairArray_child_event]
    rfl
  rw [← hB]
  by_cases hz : μ B = 0
  · have hAz : μ A = 0 := by
      apply nonpos_iff_eq_zero.mp
      exact (measure_mono hA).trans_eq hz
    change (μ A).toReal = (μ B).toReal * _
    rw [hAz, hz, ENNReal.toReal_zero, zero_mul]
  · unfold conditionalPhysicalParentArrays
    rw [ite_eq_right hz]
    change (μ A).toReal = (μ B).toReal * ((ProbabilityTheory.cond μ B) A).toReal
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, Set.inter_eq_right.mpr hA,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top _ _⟩), one_mul]

theorem stationary_physicalParentArrays_balance (π : Fin (N + 1) → ℝ)
    (hπ₀ : ∀ j, 0 ≤ π j) (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw ρ.property ε.property).P = π)
    (r c : Fin N → Bool) (A : Set ((Fin N → Fin N) × (Fin N → Bool)))
    (hA : A ⊆ Prod.snd ⁻¹' {c}) :
    let p := twoTypeStationaryRosterWeight N π
    let R := (twoTypeRosterChain N w hw ρ ε).stationaryReverse p
      (twoTypeStationaryRosterWeight_nonneg N π hπ₀)
      (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ)
    p r * (rosterPairArray hN w hw ρ ε r).real A =
      p c * (R.P c r * (conditionalPhysicalParentArrays hN w hw ρ ε r c).real A) := by
  dsimp
  rw [rosterPairArray_real_eq_childProb_mul_cond hN w hw ρ ε r c A hA, ← mul_assoc, ← mul_assoc,
    FinChain.mul_stationaryReverse]

theorem stationary_physicalParentArrays_word_balance (π : Fin (N + 1) → ℝ)
    (hπ₀ : ∀ j, 0 ≤ π j) (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw ρ.property ε.property).P = π)
    (r : ℕ → Fin N → Bool) (A : ℕ → Set ((Fin N → Fin N) × (Fin N → Bool)))
    (hA : ∀ t, A t ⊆ Prod.snd ⁻¹' {r (t + 1)}) (m : ℕ) :
    let p := twoTypeStationaryRosterWeight N π
    let R := (twoTypeRosterChain N w hw ρ ε).stationaryReverse p
      (twoTypeStationaryRosterWeight_nonneg N π hπ₀)
      (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ)
    p (r 0) * (∏ t ∈ range m, (rosterPairArray hN w hw ρ ε (r t)).real (A t)) =
      p (r m) * (∏ t ∈ range m, R.P (r (t + 1)) (r t) *
        (conditionalPhysicalParentArrays hN w hw ρ ε (r t) (r (t + 1))).real (A t)) := by
  dsimp
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih]
    have hm := stationary_physicalParentArrays_balance hN w hw ρ ε π hπ₀ hπ
      (r m) (r (m + 1)) (A m) (hA m)
    dsimp at hm
    rw [mul_right_comm, hm]
    ring

end Rhone.MarkovChain.TwoTypeAugmented
