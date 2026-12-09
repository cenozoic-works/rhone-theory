/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathNonexplosion
public import Rhone.MarkovChain.JumpProcesses.JumpHoldObservations

/-! # The càdlàg degree path on a compact horizon -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a) (x : ℕ)

def wfDualRawObservation (w : DualClockStream) (t : ℝ) (m : ℕ) : Prop :=
  ∃ j, wfDualArrival b a x w j ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < wfDualArrival b a x w (j + 1) ∧ wfDualSkeleton b a x w.1 j = m

theorem exists_wfDualRawObservation (w : DualClockStream)
    (hInf : Tendsto (wfDualArrival b a x w) atTop (𝓝 ⊤)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m, wfDualRawObservation b a x w t m := by
  obtain ⟨k, hk⟩ := ((WithTop.tendsto_nhds_top_iff _).mp hInf t).exists
  have h : ∃ j, (t : WithTop ℝ) < wfDualArrival b a x w (j + 1) := by
    cases k with
    | zero =>
      have hz : wfDualArrival b a x w 0 = 0 := rfl
      rw [hz] at hk
      exact (not_lt_of_ge (WithTop.coe_nonneg.mpr ht)) hk |>.elim
    | succ k => exact ⟨k, hk⟩
  let j := Nat.find h
  refine ⟨wfDualSkeleton b a x w.1 j, j, ?_, Nat.find_spec h, rfl⟩
  cases hj : j with
  | zero =>
    exact WithTop.coe_nonneg.mpr ht
  | succ k =>
    exact le_of_not_gt (Nat.find_min h (show k < Nat.find h from
      by change k < j; rw [hj]; exact Nat.lt_succ_self k))

include hb ha in
theorem wfDualRawObservation_unique (w : DualClockStream) (he : ∀ j, 0 < w.2 j)
    {t : ℝ} {m n : ℕ} (hm : wfDualRawObservation b a x w t m)
    (hn : wfDualRawObservation b a x w t n) : m = n := by
  obtain ⟨i, hi, hi', hei⟩ := hm
  obtain ⟨j, hj, hj', hej⟩ := hn
  have hA := wfDualArrival_monotone b a hb ha x w he
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (not_lt_of_ge ((hA (Nat.succ_le_of_lt h)).trans hj) hi').elim
    · exact h
    · exact (not_lt_of_ge ((hA (Nat.succ_le_of_lt h)).trans hi) hj').elim
  subst j
  exact hei.symm.trans hej

theorem wfDualRawObservation_cap (K : ℕ) (hx : x ≤ K) (w : DualClockStream)
    (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1) (he : ∀ j, 0 < w.2 j)
    {T t : ℝ} (htT : t ≤ T) (hNo : w ∉ wfDualCapOverflow b a hb.le ha K x T)
    {m : ℕ} (hm : wfDualRawObservation b a x w t m) :
    ∃ i : Fin (K + 2), i.val = m ∧
      (wfDualCapRateChain b a hb.le ha K).holdObservation
        (wfDualCapInput b a hb.le ha K x w) t i := by
  obtain ⟨j, hj, hj', hjm⟩ := hm
  have hA := wfDualArrival_monotone b a hb ha x w he
  have hLive : ∀ k ≤ j, wfDualSkeleton b a x w.1 k ≤ K := by
    intro k hk
    by_contra! h
    have hEx : ∃ i, K < wfDualSkeleton b a x w.1 i := ⟨k, h⟩
    have hMin : Nat.find hEx ≤ k := Nat.find_min' hEx h
    have hLate := wfDualArrival_gt_of_first_exit b a hb ha hx w hu hNo
      (fun i hi => le_of_not_gt (Nat.find_min hEx hi)) (Nat.find_spec hEx)
    exact (not_lt_of_ge (((hA (hMin.trans hk)).trans hj).trans
      (WithTop.coe_le_coe.mpr htT))) hLate
  let R := wfDualCapRateChain b a hb.le ha K
  let p := wfDualCapInput b a hb.le ha K x w
  have hStart : wfDualCapStart K x = ⟨x, by omega⟩ := Fin.ext (min_eq_left hx)
  have hJ : (p.1 j).val = m := by
    simp only [p, wfDualCapInput, hStart]
    exact (wfDualCap_categoricalPath_eq_before_exit b a hb ha hx w.1 hu j
      (fun i hi => hLive i hi.le)).trans hjm
  have hArr (k : ℕ) (hk : k ≤ j + 1) :
      R.holdArrival p k = wfDualArrival b a x w k := by
    simp only [R, p, wfDualCapInput, hStart]
    exact wfDualCap_arrival_eq_before_exit b a hb ha hx w hu k
      (fun i hi => hLive i (by omega))
  exact ⟨p.1 j, hJ, j, hArr j (by omega) ▸ hj, hArr (j + 1) le_rfl ▸ hj', rfl⟩

variable {T : ℝ} (hT : 0 < T)

noncomputable def wfDualCapPath (K : ℕ) (w : DualClockStream) : D T ℕ :=
  (wfDualCapRateChain b a hb.le ha K).uncappedJumpHoldPath hT Fin.val
    (wfDualCapInput b a hb.le ha K x w)

noncomputable def wfDualCompactPath (w : DualClockStream) : D T ℕ := by
  classical
  exact if h : ∃ K, x ≤ K ∧ w ∉ wfDualCapOverflow b a hb.le ha K x T then
    wfDualCapPath b a hb ha x hT (Nat.find h) w
  else wfDualCapPath b a hb ha x hT x w

theorem wfDualCapPath_apply_of_observation (K : ℕ) (w : DualClockStream)
    (he : ∀ j, 0 < w.2 j)
    (hInf : Tendsto ((wfDualCapRateChain b a hb.le ha K).holdArrival
      (wfDualCapInput b a hb.le ha K x w)) atTop (𝓝 ⊤))
    (t : Set.Icc (0 : ℝ) T) (i : Fin (K + 2))
    (hObs : (wfDualCapRateChain b a hb.le ha K).holdObservation
      (wfDualCapInput b a hb.le ha K x w) t.val i) :
    wfDualCapPath b a hb ha x hT K w t = i.val := by
  let R := wfDualCapRateChain b a hb.le ha K
  let p := wfDualCapInput b a hb.le ha K x w
  obtain ⟨j, hj, hj', hji⟩ := hObs
  have hPast : ∃ k : ℕ, (T : WithTop ℝ) < R.holdArrival p (k + 1) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((WithTop.tendsto_nhds_top_iff _).mp hInf T)
    exact ⟨k, hk (k + 1) (Nat.le_succ k)⟩
  have hBound : j ≤ R.horizonJumpCap T p := by
    by_contra! h
    have hz := (R.horizonJumpCap_past T p hPast).trans_le
      (R.monotone_holdArrival p he (Nat.succ_le_of_lt h))
    exact (not_lt_of_ge (hj.trans (WithTop.coe_le_coe.mpr t.property.2))) hz
  change R.uncappedJumpHoldPath hT Fin.val p t = _
  rw [RateChain.uncappedJumpHoldPath]
  exact (R.finiteJumpHoldPath_apply_of_holdArrival hT Fin.val p he t j hBound hj hj').trans
    (congrArg Fin.val hji)

theorem wfDualCapPath_apply_of_rawObservation (K : ℕ) (hx : x ≤ K) (w : DualClockStream)
    (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1) (he : ∀ j, 0 < w.2 j)
    (hInf : Tendsto ((wfDualCapRateChain b a hb.le ha K).holdArrival
      (wfDualCapInput b a hb.le ha K x w)) atTop (𝓝 ⊤))
    (hNo : w ∉ wfDualCapOverflow b a hb.le ha K x T)
    (t : Set.Icc (0 : ℝ) T) {m : ℕ} (h : wfDualRawObservation b a x w t.val m) :
    wfDualCapPath b a hb ha x hT K w t = m := by
  obtain ⟨i, hi, hObs⟩ := wfDualRawObservation_cap b a hb ha x K hx w hu he t.property.2 hNo h
  exact (wfDualCapPath_apply_of_observation b a hb ha x hT K w he hInf t i hObs).trans hi

theorem ae_wfDualCompactPath_eq_cap (K : ℕ) (hx : x ≤ K) :
    ∀ᵐ w ∂jumpClockMeasure, w ∉ wfDualCapOverflow b a hb.le ha K x T →
      wfDualCompactPath b a hb ha x hT w = wfDualCapPath b a hb ha x hT K w := by
  classical
  have hCap (K : ℕ) :=
    (wfDualCapRateChain b a hb.le ha K).ae_jumpClockMeasure_tendsto_clockArrival
      (wfDualCapStart K x)
  filter_upwards [ae_wfDualClock_inputs, ae_wfDualArrival_tendsto_top b a hb ha x,
    ae_all_iff.mpr hCap] with w hw hd hCaps
  intro hNo
  have h : ∃ L, x ≤ L ∧ w ∉ wfDualCapOverflow b a hb.le ha L x T := ⟨K, hx, hNo⟩
  rw [wfDualCompactPath, dite_eq_left h]
  apply External.RandomTrees.Skorokhod.ext
  intro t
  obtain ⟨m, hm⟩ := exists_wfDualRawObservation b a x w hd t.property.1
  have h₁ := wfDualCapPath_apply_of_rawObservation b a hb ha x hT
    (Nat.find h) (Nat.find_spec h).1 w hw.1 hw.2 (hCaps _) (Nat.find_spec h).2 t hm
  have h₂ := wfDualCapPath_apply_of_rawObservation b a hb ha x hT
    K hx w hw.1 hw.2 (hCaps _) hNo t hm
  exact h₁.trans h₂.symm

theorem ae_eventually_wfDualCapPath_eq_compact :
    ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ K : ℕ in atTop,
      wfDualCapPath b a hb ha x hT K w = wfDualCompactPath b a hb ha x hT w := by
  have hEq (K : ℕ) : ∀ᵐ w ∂jumpClockMeasure, x ≤ K →
      w ∉ wfDualCapOverflow b a hb.le ha K x T →
      wfDualCompactPath b a hb ha x hT w = wfDualCapPath b a hb ha x hT K w := by
    by_cases hK : x ≤ K
    · exact (ae_wfDualCompactPath_eq_cap b a hb ha x hT K hK).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hK h).elim
  filter_upwards [ae_all_iff.mpr hEq,
    ae_eventually_not_wfDualCapOverflow b a hb.le ha x hT.le] with w hW hNo
  filter_upwards [eventually_ge_atTop x, hNo] with K hK hk
  exact (hW K hK hk).symm

theorem ae_wfDualCompactPath_rawObservation :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : Set.Icc (0 : ℝ) T,
      wfDualRawObservation b a x w t.val (wfDualCompactPath b a hb ha x hT w t) := by
  classical
  have hCap (K : ℕ) :=
    (wfDualCapRateChain b a hb.le ha K).ae_jumpClockMeasure_tendsto_clockArrival
      (wfDualCapStart K x)
  filter_upwards [ae_wfDualClock_inputs, ae_wfDualArrival_tendsto_top b a hb ha x,
    ae_all_iff.mpr hCap, ae_eventually_not_wfDualCapOverflow b a hb.le ha x hT.le]
    with w hw hd hCaps hNo
  intro t
  obtain ⟨m, hm⟩ := exists_wfDualRawObservation b a x w hd t.property.1
  obtain ⟨K, hK, hNK⟩ := ((eventually_ge_atTop x).and hNo).exists
  have h : ∃ L, x ≤ L ∧ w ∉ wfDualCapOverflow b a hb.le ha L x T := ⟨K, hK, hNK⟩
  rw [wfDualCompactPath, dite_eq_left h]
  have hEval := wfDualCapPath_apply_of_rawObservation b a hb ha x hT
    (Nat.find h) (Nat.find_spec h).1 w hw.1 hw.2 (hCaps _) (Nat.find_spec h).2 t hm
  rw [hEval]
  exact hm

theorem ae_wfDualCompactPath_apply_eq_on_overlap {U : ℝ} (hU : 0 < U) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U),
      (t : ℝ) = (u : ℝ) →
      wfDualCompactPath b a hb ha x hT w t = wfDualCompactPath b a hb ha x hU w u := by
  filter_upwards [ae_wfDualClock_inputs,
    ae_wfDualCompactPath_rawObservation b a hb ha x hT,
    ae_wfDualCompactPath_rawObservation b a hb ha x hU] with w hw hObsT hObsU
  intro t u htu
  exact wfDualRawObservation_unique b a hb ha x w hw.2 (hObsT t) (htu ▸ hObsU u)

variable [MeasurableSpace (D T ℕ)] [BorelSpace (D T ℕ)]

theorem measurable_wfDualCapPath (K : ℕ) :
    Measurable (wfDualCapPath b a hb ha x hT K) :=
  (wfDualCapRateChain b a hb.le ha K).measurable_uncappedJumpClockPath
    hT (wfDualCapStart K x) Fin.val

theorem aemeasurable_wfDualCompactPath :
    AEMeasurable (wfDualCompactPath b a hb ha x hT) jumpClockMeasure := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (fun K => (measurable_wfDualCapPath b a hb ha x hT K).aemeasurable)
  exact (ae_eventually_wfDualCapPath_eq_compact b a hb ha x hT).mono fun _ h =>
    tendsto_const_nhds.congr' (h.mono fun _ hEq => hEq.symm)

noncomputable def wfDualCompactPathLaw : ProbabilityMeasure (D T ℕ) :=
  ⟨jumpClockMeasure.map (wfDualCompactPath b a hb ha x hT),
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_wfDualCompactPath b a hb ha x hT)).2 inferInstance⟩

end Rhone.Diffusion
