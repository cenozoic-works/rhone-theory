/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockArrivalEndpoint

/-! # Measurable occupation indicators of the marked jump clock -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Filter Topology

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

open Classical in
def clockOccupation (t : ℝ) (w : Ω) (x y : Fin (n + 1)) : ℝ :=
  if ∃ j : ℕ, clockArrival (R.jumpHold w.1 w.2 x) j ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (j + 1) ∧
    R.jumpChain.categoricalPath w.1 x j = y then 1 else 0

theorem norm_clockOccupation_le_one (t : ℝ) (w : Ω) (x y : Fin (n + 1)) :
    ‖R.clockOccupation t w x y‖ ≤ 1 := by
  unfold clockOccupation
  split_ifs <;> norm_num

theorem measurable_clockOccupation (x y : Fin (n + 1)) :
    Measurable (fun p : ℝ × Ω => R.clockOccupation p.1 p.2 x y) := by
  have ht : Measurable (fun p : ℝ × Ω => (p.1 : WithTop ℝ)) :=
    WithTop.measurable_coe.comp measurable_fst
  have hArr (j : ℕ) : Measurable (fun p : ℝ × Ω => clockArrival (R.jumpHold p.2.1 p.2.2 x) j) :=
    (measurable_clockArrival _ (R.measurable_jumpHold x) j).comp measurable_snd
  have hSk : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun z => cumulativeMass (R.jumpChain.P z)) x
  have hMark (j : ℕ) :
      Measurable (fun p : ℝ × Ω => R.jumpChain.categoricalPath p.2.1 x j) :=
    ((measurable_pi_apply j).comp hSk).comp measurable_snd.fst
  unfold clockOccupation
  apply measurable_const.ite _ measurable_const
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  exact (measurableSet_le (hArr j) ht).inter
    ((measurableSet_lt ht (hArr (j + 1))).inter (measurableSet_eq_fun (hMark j) measurable_const))

theorem integral_clockOccupation {t : ℝ} (ht : 0 ≤ t) (x y : Fin (n + 1)) :
    (∫ w, R.clockOccupation t w x y ∂jumpClockMeasure) = R.semigroup t x y := by
  classical
  let A := {w : Ω | ∃ j : ℕ,
    clockArrival (R.jumpHold w.1 w.2 x) j ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (j + 1) ∧
      R.jumpChain.categoricalPath w.1 x j = y}
  have hAm : MeasurableSet A := by
    have hset : A = (fun w : Ω => R.clockOccupation t w x y) ⁻¹' {1} := by
      ext w
      change (w ∈ A) ↔ R.clockOccupation t w x y = 1
      by_cases h : w ∈ A <;> simp [clockOccupation, A] at h ⊢
    rw [hset]
    exact ((R.measurable_clockOccupation x y).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton _)
  have heq : (fun w : Ω => R.clockOccupation t w x y) = A.indicator (fun _ => (1 : ℝ)) := by
    funext w
    by_cases h : w ∈ A
    · rw [Set.indicator_of_mem h]
      exact ite_eq_left h
    · rw [Set.indicator_of_notMem h]
      exact ite_eq_right h
  rw [heq, integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
  exact R.jumpClockMeasure_real_arrival_endpoint ht x y

theorem eventually_clockEndpointWeight_eq_clockOccupation {t : ℝ} (ht : 0 ≤ t)
    (w : Ω) (he : ∀ j, 0 < w.2 j) (x y : Fin (n + 1)) :
    ∀ᶠ k in atTop, R.clockEndpointWeight k t w x y = R.clockOccupation t w x y := by
  classical
  let A (j : ℕ) :=
    clockArrival (R.jumpHold w.1 w.2 x) j ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (j + 1) ∧
      R.jumpChain.categoricalPath w.1 x j = y
  by_cases h : ∃ j, A j
  · obtain ⟨j, hj⟩ := h
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [R.clockEndpointWeight_eq_arrival_indicator k ht w he x y,
      ite_eq_left (show ∃ l ≤ k, A l from ⟨j, hk, hj⟩)]
    exact (ite_eq_left (show ∃ j, A j from ⟨j, hj⟩)).symm
  · filter_upwards with k
    rw [R.clockEndpointWeight_eq_arrival_indicator k ht w he x y,
      ite_eq_right (show ¬∃ l ≤ k, A l from fun ⟨j, _, hj⟩ => h ⟨j, hj⟩)]
    exact (ite_eq_right h).symm

theorem clockOccupation_firstStep {t : ℝ} (ht : 0 ≤ t) (w : Ω)
    (he : ∀ j, 0 < w.2 j) (x y : Fin (n + 1)) :
    R.clockOccupation t w x y =
      if (t : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) then
        if x = y then 1 else 0
      else R.clockOccupation (t - w.2 0 / R.rate x)
        (fun j => w.1 (j + 1), fun j => w.2 (j + 1))
        (R.jumpChain.categoricalPath w.1 x 1) y := by
  have hStart := R.eventually_clockEndpointWeight_eq_clockOccupation ht w he x y
  obtain ⟨K, hK⟩ := eventually_atTop.1 hStart
  by_cases hs : (t : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0)
  · rw [ite_eq_left hs, ← hK (K + 1) (Nat.le_succ K), clockEndpointWeight, ite_eq_left hs]
  · rw [ite_eq_right hs]
    have hle := le_of_not_gt hs
    have hr : R.rate x ≠ 0 := by
      intro hr
      simp [exponentialHold, hr] at hle
    rw [exponentialHold, ite_eq_right hr, WithTop.coe_le_coe] at hle
    have hEnd := R.eventually_clockEndpointWeight_eq_clockOccupation (sub_nonneg.mpr hle)
      ((fun j => w.1 (j + 1)), (fun j => w.2 (j + 1)))
      (fun j => he (j + 1)) (R.jumpChain.categoricalPath w.1 x 1) y
    obtain ⟨L, hL⟩ := eventually_atTop.1 hEnd
    let k := max K L
    rw [← hK (k + 1) ((le_max_left _ _).trans (Nat.le_succ _)), clockEndpointWeight,
      ite_eq_right hs, hL k (le_max_right _ _)]

end Rhone.MarkovChain.RateChain
