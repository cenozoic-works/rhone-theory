/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualPrefix
public import Rhone.MarkovChain.JumpProcesses.JumpHoldObservations

/-! # The càdlàg degree path with an absorbing cemetery -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

def wfKilledStateCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

theorem wfKilledStateCode_injective : Function.Injective wfKilledStateCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [wfKilledStateCode]

noncomputable scoped instance wfKilledStateMetricSpace : MetricSpace (Option ℕ) :=
  MetricSpace.induced wfKilledStateCode wfKilledStateCode_injective inferInstance

scoped instance wfKilledStateDiscreteTopology : DiscreteTopology (Option ℕ) :=
  wfKilledStateCode_injective.isEmbedding_induced.discreteTopology

noncomputable scoped instance wfKilledStateMeasurableSpace : MeasurableSpace (Option ℕ) :=
  borel _

scoped instance wfKilledStateBorelSpace : BorelSpace (Option ℕ) := ⟨rfl⟩

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (x : ℕ)

def wfKilledRawObservation (w : DualClockStream) (t : ℝ) (m : Option ℕ) : Prop :=
  ∃ j, wfKilledArrival b a d x w j ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < wfKilledArrival b a d x w (j + 1) ∧
    wfKilledSkeleton b a d (some x) w.1 j = m

theorem exists_wfKilledRawObservation (w : DualClockStream)
    (hInf : Tendsto (wfKilledArrival b a d x w) atTop (𝓝 ⊤)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m, wfKilledRawObservation b a d x w t m := by
  obtain ⟨k, hk⟩ := ((WithTop.tendsto_nhds_top_iff _).mp hInf t).exists
  have h : ∃ j, (t : WithTop ℝ) < wfKilledArrival b a d x w (j + 1) := by
    cases k with
    | zero =>
      have hz : wfKilledArrival b a d x w 0 = 0 := rfl
      rw [hz] at hk
      exact (not_lt_of_ge (WithTop.coe_nonneg.mpr ht)) hk |>.elim
    | succ k => exact ⟨k, hk⟩
  let j := Nat.find h
  refine ⟨wfKilledSkeleton b a d (some x) w.1 j, j, ?_, Nat.find_spec h, rfl⟩
  cases hj : j with
  | zero =>
    exact WithTop.coe_nonneg.mpr ht
  | succ k =>
    exact le_of_not_gt (Nat.find_min h (show k < Nat.find h from
      by change k < j; rw [hj]; exact Nat.lt_succ_self k))

include hb ha hd in
theorem wfKilledRawObservation_unique (w : DualClockStream) (he : ∀ j, 0 < w.2 j)
    {t : ℝ} {m n : Option ℕ} (hm : wfKilledRawObservation b a d x w t m)
    (hn : wfKilledRawObservation b a d x w t n) : m = n := by
  obtain ⟨i, hi, hi', hei⟩ := hm
  obtain ⟨j, hj, hj', hej⟩ := hn
  have hA := wfKilledArrival_monotone b a d hb ha hd x w he
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (not_lt_of_ge ((hA (Nat.succ_le_of_lt h)).trans hj) hi').elim
    · exact h
    · exact (not_lt_of_ge ((hA (Nat.succ_le_of_lt h)).trans hi) hj').elim
  subst j
  exact hei.symm.trans hej

theorem wfKilledRawObservation_cap (K : ℕ) (hx : x < K) (w : DualClockStream)
    (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1) (he : ∀ j, 0 < w.2 j)
    {T t : ℝ} (htT : t ≤ T) (hNo : w ∉ wfKilledTopReached b a d hb ha hd K x T)
    {m : Option ℕ} (hm : wfKilledRawObservation b a d x w t m) :
    ∃ i : Fin (K + 2), wfKilledCapLabel K i = m ∧
      (wfKilledCapRateChain b a d hb ha hd K).holdObservation
        (wfKilledCapInput K x (wfKilledCapRateChain b a d hb ha hd K) w) t i := by
  classical
  obtain ⟨j, hj, hj', hjm⟩ := hm
  have hA := wfKilledArrival_monotone b a d hb ha hd x w he
  have hLive : ∀ k ≤ j, wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 k) := by
    intro k hk
    by_contra h
    have hEx : ∃ i, ¬wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 i) := ⟨k, h⟩
    have hMin : Nat.find hEx ≤ k := Nat.find_min' hEx h
    have hLate := wfKilledArrival_gt_of_first_top b a d hb ha hd hx w hu hNo
      (fun i hi => of_not_not (Nat.find_min hEx hi)) (Nat.find_spec hEx)
    exact (not_lt_of_ge (((hA (hMin.trans hk)).trans hj).trans
      (WithTop.coe_le_coe.mpr htT))) hLate
  let R := wfKilledCapRateChain b a d hb ha hd K
  let p := wfKilledCapInput K x R w
  have hMatch (k : ℕ) (hk : k ≤ j + 1) :=
    wfKilledFinite_eq_before_top b a d hb ha hd hx R (fun _ _ _ => rfl) w hu k
      (fun i hi => hLive i (by omega))
  exact ⟨p.1 j, (hMatch j (by omega)).1.trans hjm, j,
    (hMatch j (by omega)).2 ▸ hj, (hMatch (j + 1) le_rfl).2 ▸ hj', rfl⟩

variable {T : ℝ} (hT : 0 < T)

noncomputable def wfKilledCapPath (K : ℕ) (w : DualClockStream) : D T (Option ℕ) :=
  (wfKilledCapRateChain b a d hb ha hd K).uncappedJumpHoldPath hT (wfKilledCapLabel K)
    (wfKilledCapInput K x (wfKilledCapRateChain b a d hb ha hd K) w)

noncomputable def wfKilledCompactPath (w : DualClockStream) : D T (Option ℕ) := by
  classical
  exact if h : ∃ K, x < K ∧ w ∉ wfKilledTopReached b a d hb ha hd K x T then
    wfKilledCapPath b a d hb ha hd x hT (Nat.find h) w
  else wfKilledCapPath b a d hb ha hd x hT x w

theorem wfKilledCapPath_apply_of_observation (K : ℕ) (w : DualClockStream)
    (he : ∀ j, 0 < w.2 j)
    (hInf : Tendsto ((wfKilledCapRateChain b a d hb ha hd K).holdArrival
      (wfKilledCapInput K x (wfKilledCapRateChain b a d hb ha hd K) w)) atTop (𝓝 ⊤))
    (t : Set.Icc (0 : ℝ) T) (i : Fin (K + 2))
    (hObs : (wfKilledCapRateChain b a d hb ha hd K).holdObservation
      (wfKilledCapInput K x (wfKilledCapRateChain b a d hb ha hd K) w) t.val i) :
    wfKilledCapPath b a d hb ha hd x hT K w t = wfKilledCapLabel K i := by
  let R := wfKilledCapRateChain b a d hb ha hd K
  let p := wfKilledCapInput K x (wfKilledCapRateChain b a d hb ha hd K) w
  obtain ⟨j, hj, hj', hji⟩ := hObs
  have hPast : ∃ k : ℕ, (T : WithTop ℝ) < R.holdArrival p (k + 1) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((WithTop.tendsto_nhds_top_iff _).mp hInf T)
    exact ⟨k, hk (k + 1) (Nat.le_succ k)⟩
  have hBound : j ≤ R.horizonJumpCap T p := by
    by_contra! h
    have hz := (R.horizonJumpCap_past T p hPast).trans_le
      (R.monotone_holdArrival p he (Nat.succ_le_of_lt h))
    exact (not_lt_of_ge (hj.trans (WithTop.coe_le_coe.mpr t.property.2))) hz
  change R.uncappedJumpHoldPath hT (wfKilledCapLabel K) p t = _
  rw [RateChain.uncappedJumpHoldPath]
  have hEval := R.finiteJumpHoldPath_apply_of_holdArrival hT (wfKilledCapLabel K) p
    he t j hBound hj hj'
  apply hEval.trans
  exact congrArg (wfKilledCapLabel K) hji

theorem wfKilledCapPath_apply_of_rawObservation (K : ℕ) (hx : x < K) (w : DualClockStream)
    (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1) (he : ∀ j, 0 < w.2 j)
    (hInf : Tendsto ((wfKilledCapRateChain b a d hb ha hd K).holdArrival
      (wfKilledCapInput K x (wfKilledCapRateChain b a d hb ha hd K) w)) atTop (𝓝 ⊤))
    (hNo : w ∉ wfKilledTopReached b a d hb ha hd K x T)
    (t : Set.Icc (0 : ℝ) T) {m : Option ℕ} (h : wfKilledRawObservation b a d x w t.val m) :
    wfKilledCapPath b a d hb ha hd x hT K w t = m := by
  obtain ⟨i, hi, hObs⟩ := wfKilledRawObservation_cap b a d hb ha hd x K hx w hu he
    t.property.2 hNo h
  exact (wfKilledCapPath_apply_of_observation b a d hb ha hd x hT K w he hInf t i hObs).trans hi

theorem ae_wfKilledCompactPath_eq_cap (K : ℕ) (hx : x < K) :
    ∀ᵐ w ∂jumpClockMeasure, w ∉ wfKilledTopReached b a d hb ha hd K x T →
      wfKilledCompactPath b a d hb ha hd x hT w = wfKilledCapPath b a d hb ha hd x hT K w := by
  classical
  have hCap (K : ℕ) :=
    (wfKilledCapRateChain b a d hb ha hd K).ae_jumpClockMeasure_tendsto_clockArrival
      (wfDualCapStart K x)
  filter_upwards [ae_wfDualClock_inputs, ae_wfKilledArrival_tendsto_top b a d hb ha hd x,
    ae_all_iff.mpr hCap] with w hw hD hCaps
  intro hNo
  have h : ∃ L, x < L ∧ w ∉ wfKilledTopReached b a d hb ha hd L x T := ⟨K, hx, hNo⟩
  rw [wfKilledCompactPath, dite_eq_left h]
  apply External.RandomTrees.Skorokhod.ext
  intro t
  obtain ⟨m, hm⟩ := exists_wfKilledRawObservation b a d x w hD t.property.1
  have h₁ := wfKilledCapPath_apply_of_rawObservation b a d hb ha hd x hT
    (Nat.find h) (Nat.find_spec h).1 w hw.1 hw.2 (hCaps _) (Nat.find_spec h).2 t hm
  have h₂ := wfKilledCapPath_apply_of_rawObservation b a d hb ha hd x hT
    K hx w hw.1 hw.2 (hCaps _) hNo t hm
  exact h₁.trans h₂.symm

theorem ae_eventually_wfKilledCapPath_eq_compact :
    ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ K : ℕ in atTop,
      wfKilledCapPath b a d hb ha hd x hT K w = wfKilledCompactPath b a d hb ha hd x hT w := by
  have hEq (K : ℕ) : ∀ᵐ w ∂jumpClockMeasure, x < K →
      w ∉ wfKilledTopReached b a d hb ha hd K x T →
      wfKilledCompactPath b a d hb ha hd x hT w = wfKilledCapPath b a d hb ha hd x hT K w := by
    by_cases hK : x < K
    · exact (ae_wfKilledCompactPath_eq_cap b a d hb ha hd x hT K hK).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hK h).elim
  filter_upwards [ae_all_iff.mpr hEq,
    ae_eventually_not_wfKilledTopReached b a d hb ha hd x hT.le] with w hW hNo
  filter_upwards [eventually_gt_atTop x, hNo] with K hK hk
  exact (hW K hK hk).symm

theorem ae_wfKilledCompactPath_rawObservation :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : Set.Icc (0 : ℝ) T,
      wfKilledRawObservation b a d x w t.val (wfKilledCompactPath b a d hb ha hd x hT w t) := by
  classical
  have hCap (K : ℕ) :=
    (wfKilledCapRateChain b a d hb ha hd K).ae_jumpClockMeasure_tendsto_clockArrival
      (wfDualCapStart K x)
  filter_upwards [ae_wfDualClock_inputs, ae_wfKilledArrival_tendsto_top b a d hb ha hd x,
    ae_all_iff.mpr hCap, ae_eventually_not_wfKilledTopReached b a d hb ha hd x hT.le]
    with w hw hD hCaps hNo
  intro t
  obtain ⟨m, hm⟩ := exists_wfKilledRawObservation b a d x w hD t.property.1
  obtain ⟨K, hK, hNK⟩ := ((eventually_gt_atTop x).and hNo).exists
  have h : ∃ L, x < L ∧ w ∉ wfKilledTopReached b a d hb ha hd L x T := ⟨K, hK, hNK⟩
  rw [wfKilledCompactPath, dite_eq_left h]
  have hEval := wfKilledCapPath_apply_of_rawObservation b a d hb ha hd x hT
    (Nat.find h) (Nat.find_spec h).1 w hw.1 hw.2 (hCaps _) (Nat.find_spec h).2 t hm
  rw [hEval]
  exact hm

theorem ae_wfKilledCompactPath_apply_eq_on_overlap {U : ℝ} (hU : 0 < U) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U),
      (t : ℝ) = (u : ℝ) →
      wfKilledCompactPath b a d hb ha hd x hT w t =
        wfKilledCompactPath b a d hb ha hd x hU w u := by
  filter_upwards [ae_wfDualClock_inputs,
    ae_wfKilledCompactPath_rawObservation b a d hb ha hd x hT,
    ae_wfKilledCompactPath_rawObservation b a d hb ha hd x hU] with w hw hObsT hObsU
  intro t u htu
  exact wfKilledRawObservation_unique b a d hb ha hd x w hw.2 (hObsT t) (htu ▸ hObsU u)

variable [MeasurableSpace (D T (Option ℕ))] [BorelSpace (D T (Option ℕ))]

theorem measurable_wfKilledCapPath (K : ℕ) :
    Measurable (wfKilledCapPath b a d hb ha hd x hT K) :=
  (wfKilledCapRateChain b a d hb ha hd K).measurable_uncappedJumpClockPath
    hT (wfDualCapStart K x) (wfKilledCapLabel K)

theorem aemeasurable_wfKilledCompactPath :
    AEMeasurable (wfKilledCompactPath b a d hb ha hd x hT) jumpClockMeasure := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (fun K => (measurable_wfKilledCapPath b a d hb ha hd x hT K).aemeasurable)
  exact (ae_eventually_wfKilledCapPath_eq_compact b a d hb ha hd x hT).mono fun _ h =>
    tendsto_const_nhds.congr' (h.mono fun _ hEq => hEq.symm)

noncomputable def wfKilledCompactPathLaw : ProbabilityMeasure (D T (Option ℕ)) :=
  ⟨jumpClockMeasure.map (wfKilledCompactPath b a d hb ha hd x hT),
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_wfKilledCompactPath b a d hb ha hd x hT)).2 inferInstance⟩

end Rhone.Diffusion
