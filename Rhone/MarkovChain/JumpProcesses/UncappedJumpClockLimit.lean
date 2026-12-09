/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedJumpClockLaw
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldFDD

/-! # Uncapped Skorokhod convergence of coupled finite-state jump clocks -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Filter Topology
open External.RandomTrees.Skorokhod

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

private theorem finiteArrivalPath_caps_eq_of_past {S : Type*} [TopologicalSpace S]
    {T : ℝ} (hT : 0 < T) (hold : ℕ → WithTop ℝ) (z : ℕ → S) (hh : ∀ j, 0 < hold j)
    {k l : ℕ} (hkl : k ≤ l) (hcap : (T : WithTop ℝ) < clockArrival hold (k + 1)) :
    finiteArrivalPath hT (fun i : Fin l => clockArrival hold (i.val + 1))
      (fun i : Fin (l + 1) => z i.val) =
    finiteArrivalPath hT (fun i : Fin k => clockArrival hold (i.val + 1))
      (fun i : Fin (k + 1) => z i.val) := by
  classical
  apply External.RandomTrees.Skorokhod.ext
  intro t
  have hm := clockArrival_mono (fun j => (hh j).le)
  let P (j : ℕ) := ((t : ℝ) : WithTop ℝ) < clockArrival hold (j + 1)
  have hk : P k := (WithTop.coe_le_coe.mpr t.property.2).trans_lt hcap
  have hExists : ∃ j, P j := ⟨k, hk⟩
  let j := Nat.find hExists
  have hj : j ≤ k := Nat.find_min' hExists hk
  have hU : ((t : ℝ) : WithTop ℝ) < clockArrival hold (j + 1) := Nat.find_spec hExists
  have hL : clockArrival hold j ≤ ((t : ℝ) : WithTop ℝ) := by
    cases h : j with
    | zero => exact WithTop.coe_le_coe.mpr t.property.1
    | succ i =>
      have hi : i < j := h ▸ Nat.lt_succ_self _
      exact le_of_not_gt (show ¬ P i from Nat.find_min hExists hi)
  have hEval (a : ℕ) (ha : j ≤ a) :
      finiteArrivalPath hT (fun i : Fin a => clockArrival hold (i.val + 1))
        (fun i : Fin (a + 1) => z i.val) t = z j := by
    apply (finiteArrivalPath_apply_of_latest hT _ (fun _ _ hij => hm (Nat.succ_le_succ hij))
      (fun i => clockArrival_succ_pos hh i.val)
      (fun _ _ hij htop => clockArrival_strict_before_top hh (Nat.succ_lt_succ hij) htop)
      t ⟨j, Nat.lt_succ_of_le ha⟩)
    intro i
    change clockArrival hold (i.val + 1) ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < j
    constructor
    · intro hi
      by_contra! hji
      exact (not_lt_of_ge ((hm (Nat.succ_le_succ hji)).trans hi)) hU
    · intro hi
      exact (hm (Nat.succ_le_of_lt hi)).trans hL
  rw [hEval l (hj.trans hkl), hEval k hj]

private theorem coe_le_scaledGeometricHold {c : ℝ} (hc : 0 ≤ c) (p e : ℝ) :
    (c : WithTop ℝ) ≤ scaledGeometricHold c p e := by
  by_cases hp : p = 0
  · simp [scaledGeometricHold, hp]
  · rw [scaledGeometricHold, ite_eq_right hp, WithTop.coe_le_coe]
    exact (one_mul c).symm.trans_le (mul_le_mul_of_nonneg_right (by norm_cast; omega) hc)

private theorem scaledJumpClockArrival_lower {n : ℕ} (C : FinChain (Fin (n + 1)))
    {c : ℝ} (hc : 0 ≤ c) (x : Fin (n + 1)) (w : Ω) (j : ℕ) :
    (((j : ℝ) * c : ℝ) : WithTop ℝ) ≤ clockArrival (C.scaledJumpHold c w.1 w.2 x) j := by
  induction j with
  | zero => simp [clockArrival]
  | succ j ih =>
    have h : (c : WithTop ℝ) ≤ C.scaledJumpHold c w.1 w.2 x j :=
      coe_le_scaledGeometricHold hc _ _
    rw [Nat.cast_succ, add_mul, one_mul, WithTop.coe_add, clockArrival]
    exact add_le_add ih h

namespace FinChain

variable {n : ℕ} (C : FinChain (Fin (n + 1)))

def uncappedScaledJumpClockPath {S : Type*} [TopologicalSpace S] (c : ℝ)
    {T : ℝ} (hT : 0 < T) (x : Fin (n + 1)) (label : Fin (n + 1) → S) (w : Ω) : D T S :=
  C.finiteJumpClockPath (k := ⌊T / c⌋₊) c hT x label w

theorem uncappedScaledJumpClockPath_eq_of_past {S : Type*} [TopologicalSpace S]
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (x : Fin (n + 1)) (label : Fin (n + 1) → S) (w : Ω)
    {k : ℕ} (hcap : (T : WithTop ℝ) < clockArrival (C.scaledJumpHold c w.1 w.2 x) (k + 1)) :
    C.uncappedScaledJumpClockPath c hT x label w =
      C.finiteJumpClockPath (k := k) c hT x label w := by
  let K := ⌊T / c⌋₊
  have hK : (T : WithTop ℝ) < clockArrival (C.scaledJumpHold c w.1 w.2 x) (K + 1) := by
    have hn : T / c < ((K + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ]
      exact Nat.lt_floor_add_one _
    exact (WithTop.coe_lt_coe.mpr ((div_lt_iff₀ hc).mp hn)).trans_le
      (scaledJumpClockArrival_lower C hc.le x w (K + 1))
  have hpos (j : ℕ) : 0 < C.scaledJumpHold c w.1 w.2 x j :=
    (WithTop.coe_lt_coe.mpr hc).trans_le (coe_le_scaledGeometricHold hc.le _ _)
  let z (j : ℕ) := label (C.discreteGenerator.jumpChain.categoricalPath w.1 x j)
  rcases le_total k K with h | h
  · exact finiteArrivalPath_caps_eq_of_past hT _ z hpos h hcap
  · exact (finiteArrivalPath_caps_eq_of_past hT _ z hpos h hK).symm

theorem measurable_uncappedScaledJumpClockPath
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)] (c : ℝ) (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    Measurable (C.uncappedScaledJumpClockPath c hT x label) := by
  have hSk : Measurable (fun u : ℕ → ℝ => C.discreteGenerator.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun a => cumulativeMass (C.discreteGenerator.jumpChain.P a)) x
  have hlabel : Measurable label := Measurable.of_discrete
  have hTimes : Measurable (fun w : Ω => fun i : Fin ⌊T / c⌋₊ =>
      clockArrival (C.scaledJumpHold c w.1 w.2 x) (i.val + 1)) :=
    Measurable.of_eval fun i => measurable_clockArrival _ (C.measurable_scaledJumpHold c x) _
  have hMarks : Measurable (fun w : Ω => fun i : Fin (⌊T / c⌋₊ + 1) =>
      label (C.discreteGenerator.jumpChain.categoricalPath w.1 x i.val)) :=
    Measurable.of_eval fun i => hlabel.comp
      (((measurable_pi_apply i.val).comp hSk).comp measurable_fst)
  exact (measurable_finiteArrivalPath hT).comp (hTimes.prodMk hMarks)

end FinChain

theorem ae_tendsto_uncappedJumpClockPath {n : ℕ} {ι S : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {T : ℝ} (hT : 0 < T)
    [MetricSpace S] {C : ι → FinChain (Fin (n + 1))}
    {c : ι → ℝ} {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m)
    (hc0 : Tendsto c l (𝓝 0))
    (hExit : ∀ y, Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)))
    (hOff : ∀ y z, z ≠ y → Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)))
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    ∀ᵐ w ∂jumpClockMeasure,
      Tendsto (fun m => (C m).uncappedScaledJumpClockPath (c m) hT x label w)
        l (𝓝 (R.uncappedJumpClockPath hT x label w)) := by
  filter_upwards [ae_jumpClockMeasure_inputs (fun a => cumulativeMass (R.jumpChain.P a)),
    R.ae_jumpClockMeasure_tendsto_clockArrival x, R.ae_jumpClockMeasure_arrival_ne x hT]
    with w hw htime hTne
  let p := (R.jumpChain.categoricalPath w.1 x, w.2)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).mp htime T)
  have hPast : (T : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (K + 1) :=
    hK (K + 1) (Nat.le_succ K)
  obtain ⟨hArr, hMark⟩ := tendsto_jumpClock_arrivals hc hc0 hExit hOff w.1 w.2 hw.1 hw.2 x
  have hpos (j : ℕ) : 0 < R.jumpHold w.1 w.2 x j :=
    exponentialHold_pos (R.rate_nonneg _) (hw.2 j)
  have hCapped : Tendsto (fun m => (C m).finiteJumpClockPath (k := K) (c m) hT x label w)
      l (𝓝 (R.finiteJumpClockPath (k := K) hT x label w)) := by
    apply tendsto_finiteArrivalPath hT
      (fun _ _ hij => clockArrival_mono (fun j => (hpos j).le) (Nat.succ_le_succ hij))
      (fun i => clockArrival_succ_pos hpos i.val)
      (fun _ _ hij htop => clockArrival_strict_before_top hpos (Nat.succ_lt_succ hij) htop)
      (fun i => hTne (i.val + 1)) (fun i => hArr (i.val + 1))
    · exact tendsto_const_nhds
    · intro i hi
      exact tendsto_const_nhds.congr' <| (hMark (i.val + 1)
        (ne_of_lt (hi.trans_le le_top))).mono fun m hm => congrArg label (hm _ le_rfl).symm
  have hLimit : R.finiteJumpClockPath (k := K) hT x label w =
      R.uncappedJumpClockPath hT x label w := by
    have hcap := R.horizonJumpCap_le_of_past p hPast
    exact R.finiteJumpHoldPath_eq_of_past_horizon hT label p hw.2 hcap
      (R.horizonJumpCap_past T p ⟨K, hPast⟩)
  rw [hLimit] at hCapped
  refine hCapped.congr' ?_
  filter_upwards [hc, (hArr (K + 1)).eventually_const_lt hPast] with m hm hM
  exact ((C m).uncappedScaledJumpClockPath_eq_of_past hm hT x label w hM).symm

theorem tendstoInDistribution_uncappedJumpClockPath {n : ℕ} {ι S : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {T : ℝ} (hT : 0 < T)
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] {C : ι → FinChain (Fin (n + 1))}
    {c : ι → ℝ} {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m)
    (hc0 : Tendsto c l (𝓝 0))
    (hExit : ∀ y, Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)))
    (hOff : ∀ y z, z ≠ y → Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)))
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    TendstoInDistribution (fun m => (C m).uncappedScaledJumpClockPath (c m) hT x label) l
      (R.uncappedJumpClockPath hT x label) (fun _ => jumpClockMeasure) jumpClockMeasure := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun m => ((C m).measurable_uncappedScaledJumpClockPath (c m) hT x label).aemeasurable)
    (R.measurable_uncappedJumpClockPath hT x label).aemeasurable ?_
  exact ae_tendsto_uncappedJumpClockPath hT hc hc0 hExit hOff x label

end Rhone.MarkovChain
