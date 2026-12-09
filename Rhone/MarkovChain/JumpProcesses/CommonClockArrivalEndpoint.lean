/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockEndpoint

/-! # Matrix exponential endpoint law of the common marked jump arrivals -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset Filter Topology

private theorem clockArrival_succ_shift (h : ℕ → WithTop ℝ) (j : ℕ) :
    clockArrival h (j + 1) = h 0 + clockArrival (fun k => h (k + 1)) j := by
  induction j with
  | zero => simp [clockArrival]
  | succ j ih =>
    change clockArrival h (j + 1) + h (j + 1) =
      h 0 + (clockArrival (fun k => h (k + 1)) j + h (j + 1))
    rw [ih, add_assoc]

private theorem categoricalPath_succ_shift {n : ℕ} (C : FinChain (Fin (n + 1)))
    (u : ℕ → ℝ) (x : Fin (n + 1)) (j : ℕ) :
    C.categoricalPath u x (j + 1) =
      C.categoricalPath (fun k => u (k + 1)) (C.categoricalPath u x 1) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [FinChain.categoricalPath, cdfSkeleton] at ih ⊢
    rw [ih]

private theorem withTop_le_sub_iff (a : WithTop ℝ) (h t : ℝ) :
    a ≤ ((t - h : ℝ) : WithTop ℝ) ↔ (h : WithTop ℝ) + a ≤ (t : WithTop ℝ) := by
  by_cases ha : a = ⊤
  · simp [ha]
  · lift a to ℝ using ha
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact ⟨fun e => by linarith, fun e => by linarith⟩

namespace RateChain

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

theorem clockEndpointWeight_eq_arrival_indicator (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (w : Ω) (he : ∀ j, 0 < w.2 j) (x y : Fin (n + 1)) :
    R.clockEndpointWeight k t w x y =
      if ∃ j ≤ k, clockArrival (R.jumpHold w.1 w.2 x) j ≤ (t : WithTop ℝ) ∧
          (t : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (j + 1) ∧
          R.jumpChain.categoricalPath w.1 x j = y
      then 1 else 0 := by
  induction k generalizing t w x
  all_goals
    let h := R.jumpHold w.1 w.2 x
    let z := R.jumpChain.categoricalPath w.1 x
    have hfirst : h 0 = exponentialHold (R.rate x) (w.2 0) := rfl
    have hz : z 0 = x := rfl
    have h0 : clockArrival h 0 ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.mpr ht
    have h1 : clockArrival h 1 = h 0 := by simp [clockArrival]
  case zero =>
    change (if (t : WithTop ℝ) < h 0 then if x = y then 1 else 0 else 0) = _
    have hEv : (∃ j ≤ 0, clockArrival (R.jumpHold w.1 w.2 x) j ≤ (t : WithTop ℝ) ∧
        (t : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (j + 1) ∧
        R.jumpChain.categoricalPath w.1 x j = y) ↔ (t : WithTop ℝ) < h 0 ∧ x = y := by
      constructor
      · rintro ⟨j, hj, _, hU, hY⟩
        have hzero : j = 0 := Nat.eq_zero_of_le_zero hj
        subst j
        exact ⟨h1 ▸ hU, hz.symm.trans hY⟩
      · rintro ⟨hU, hY⟩
        exact ⟨0, le_rfl, h0, h1 ▸ hU, hz.trans hY⟩
    by_cases hv : (t : WithTop ℝ) < h 0 <;>
      simp only [hEv, hv, true_and, false_and, ite_true, ite_false]
  case succ k ih =>
    let tail : Ω := (fun j => w.1 (j + 1), fun j => w.2 (j + 1))
    let hTail := R.jumpHold tail.1 tail.2 (z 1)
    let zTail := R.jumpChain.categoricalPath tail.1 (z 1)
    have hmono : Monotone (clockArrival h) :=
      clockArrival_mono fun j => (exponentialHold_pos (R.rate_nonneg _) (he j)).le
    change (if (t : WithTop ℝ) < h 0 then if x = y then 1 else 0 else
      R.clockEndpointWeight k (t - w.2 0 / R.rate x) tail (z 1) y) =
      if ∃ j ≤ k + 1, clockArrival h j ≤ (t : WithTop ℝ) ∧
        (t : WithTop ℝ) < clockArrival h (j + 1) ∧ z j = y then 1 else 0
    by_cases hv : (t : WithTop ℝ) < h 0
    · rw [ite_eq_left hv]
      have hEv : (∃ j ≤ k + 1, clockArrival h j ≤ (t : WithTop ℝ) ∧
          (t : WithTop ℝ) < clockArrival h (j + 1) ∧ z j = y) ↔ x = y := by
        constructor
        · rintro ⟨j, _, hj, _, hjy⟩
          cases j with
          | zero => exact hz.symm.trans hjy
          | succ j =>
            have hj' := hmono (by omega : 1 ≤ j + 1)
            rw [h1] at hj'
            exact (not_lt_of_ge (hj'.trans hj) hv).elim
        · exact fun hy => ⟨0, by omega, h0, h1 ▸ hv, hz.trans hy⟩
      simp_rw [hEv]
    · rw [ite_eq_right hv]
      have hfirstle : h 0 ≤ (t : WithTop ℝ) := le_of_not_gt hv
      have hn : R.rate x ≠ 0 := by
        intro hr
        simp [hfirst, exponentialHold, hr] at hfirstle
      have hreal : h 0 = ((w.2 0 / R.rate x : ℝ) : WithTop ℝ) := by
        simp [hfirst, exponentialHold, hn]
      have htime : 0 ≤ t - w.2 0 / R.rate x := by
        rw [hreal, WithTop.coe_le_coe] at hfirstle
        exact sub_nonneg.mpr hfirstle
      rw [ih htime tail (fun j => he (j + 1)) (z 1)]
      have hZ (j : ℕ) : z (j + 1) = zTail j := categoricalPath_succ_shift _ _ _ _
      have hH (j : ℕ) : h (j + 1) = hTail j := by
        change exponentialHold (R.rate (z (j + 1))) (w.2 (j + 1)) =
          exponentialHold (R.rate (zTail j)) (w.2 (j + 1))
        rw [hZ]
      have hAt (j : ℕ) : clockArrival h (j + 1) = h 0 + clockArrival hTail j := by
        rw [clockArrival_succ_shift, funext hH]
      have hEv : (∃ j ≤ k + 1, clockArrival h j ≤ (t : WithTop ℝ) ∧
          (t : WithTop ℝ) < clockArrival h (j + 1) ∧ z j = y) ↔
        ∃ j ≤ k, clockArrival hTail j ≤ ((t - w.2 0 / R.rate x : ℝ) : WithTop ℝ) ∧
          ((t - w.2 0 / R.rate x : ℝ) : WithTop ℝ) < clockArrival hTail (j + 1) ∧ zTail j = y := by
        have hle (a : WithTop ℝ) : a ≤ ((t - w.2 0 / R.rate x : ℝ) : WithTop ℝ) ↔
            h 0 + a ≤ (t : WithTop ℝ) := hreal ▸ withTop_le_sub_iff a _ _
        have hlt (a : WithTop ℝ) : ((t - w.2 0 / R.rate x : ℝ) : WithTop ℝ) < a ↔
            (t : WithTop ℝ) < h 0 + a := by simpa only [not_le] using not_congr (hle a)
        constructor
        · rintro ⟨j, hj, hL, hU, hMark⟩
          cases j with
          | zero => exact (hv (h1 ▸ hU)).elim
          | succ j =>
            rw [hAt] at hL hU
            rw [hZ] at hMark
            exact ⟨j, by omega, (hle _).mpr hL, (hlt _).mpr hU, hMark⟩
        · rintro ⟨j, hj, hL, hU, hMark⟩
          exact ⟨j + 1, by omega, hAt j ▸ (hle _).mp hL,
            hAt (j + 1) ▸ (hlt _).mp hU, hZ j ▸ hMark⟩
      simp_rw [hEv]
      rfl

theorem jumpClockMeasure_real_arrival_endpoint {t : ℝ} (ht : 0 ≤ t) (x y : Fin (n + 1)) :
    jumpClockMeasure.real {w | ∃ j : ℕ,
      clockArrival (R.jumpHold w.1 w.2 x) j ≤ (t : WithTop ℝ) ∧
        (t : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (j + 1) ∧
        R.jumpChain.categoricalPath w.1 x j = y} = R.semigroup t x y := by
  classical
  let arrival (j : ℕ) (w : Ω) := clockArrival (R.jumpHold w.1 w.2 x) j
  let mark (j : ℕ) (w : Ω) := R.jumpChain.categoricalPath w.1 x j
  let B (j : ℕ) := {w | arrival j w ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < arrival (j + 1) w ∧ mark j w = y}
  let A (k : ℕ) := {w | ∃ j ≤ k, w ∈ B j}
  have hArrival (j : ℕ) : Measurable (arrival j) :=
    measurable_clockArrival _ (R.measurable_jumpHold x) j
  have hSkeleton : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun z => cumulativeMass (R.jumpChain.P z)) x
  have hMark (j : ℕ) : Measurable (mark j) :=
    ((measurable_pi_apply j).comp hSkeleton).comp measurable_fst
  have hB (j : ℕ) : MeasurableSet (B j) :=
    (measurableSet_le (hArrival j) measurable_const).inter
      ((measurableSet_lt measurable_const (hArrival (j + 1))).inter
        (measurableSet_eq_fun (hMark j) measurable_const))
  have hA (k : ℕ) : MeasurableSet (A k) := by
    have hSet : A k = ⋃ j : {j : ℕ // j ≤ k}, B j := by
      ext w
      simp [A]
    rw [hSet]
    exact MeasurableSet.iUnion fun j => hB j
  have hMono : Monotone A := by
    intro k l hkl w hw
    obtain ⟨j, hj, hmem⟩ := hw
    exact ⟨j, hj.trans hkl, hmem⟩
  have hUnion : (⋃ k, A k) = {w : Ω | ∃ j : ℕ, w ∈ B j} := by
    ext w
    constructor
    · intro hw
      obtain ⟨k, j, _, hj⟩ := Set.mem_iUnion.mp hw
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, j, le_rfl, hj⟩
  have hExact (k : ℕ) : jumpClockMeasure.real (A k) = R.firstJumpApprox k t x y := by
    rw [← R.integral_clockEndpointWeight k ht, ← mul_one (jumpClockMeasure.real (A k))]
    change (jumpClockMeasure.real (A k) • (1 : ℝ)) = _
    rw [← setIntegral_const, ← integral_indicator (hA k)]
    apply integral_congr_ae
    filter_upwards [ae_jumpClockMeasure_inputs (fun z => cumulativeMass (R.jumpChain.P z))]
      with w hw
    rw [R.clockEndpointWeight_eq_arrival_indicator k ht w hw.2 x y]
    by_cases h : w ∈ A k
    · rw [Set.indicator_of_mem h]
      exact (ite_eq_left h).symm
    · rw [Set.indicator_of_notMem h]
      exact (ite_eq_right h).symm
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top jumpClockMeasure (⋃ k, A k))).comp
    (tendsto_measure_iUnion_atTop (μ := jumpClockMeasure) hMono)
  change Tendsto (fun k => jumpClockMeasure.real (A k)) atTop
    (𝓝 (jumpClockMeasure.real (⋃ k, A k))) at hlim
  simp_rw [hExact] at hlim
  change jumpClockMeasure.real {w : Ω | ∃ j : ℕ, w ∈ B j} = _
  rw [← hUnion]
  exact tendsto_nhds_unique hlim (R.tendsto_firstJumpApprox ht x y)

end RateChain

end Rhone.MarkovChain
