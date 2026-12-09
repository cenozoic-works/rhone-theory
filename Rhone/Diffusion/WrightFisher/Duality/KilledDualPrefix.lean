/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualClock

/-! # Exact stopped prefixes of the killed degree process -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain

noncomputable def wfKilledSkeleton (b a d : ℝ) (x : Option ℕ) (u : ℕ → ℝ) : ℕ → Option ℕ
  | 0 => x
  | j + 1 => wfKilledNext b a d (wfKilledSkeleton b a d x u j) (u j)

noncomputable def wfKilledStateRate (b a d : ℝ) : Option ℕ → ℝ :=
  fun z => z.elim 0 (wfKilledJumpRate b a d)

noncomputable def wfKilledArrival (b a d : ℝ) (x : ℕ) (w : DualClockStream) : ℕ → WithTop ℝ :=
  clockArrival (fun j => exponentialHold (wfKilledStateRate b a d
    (wfKilledSkeleton b a d (some x) w.1 j)) (w.2 j))

def wfKilledBelow (K : ℕ) (x : Option ℕ) : Prop := ∀ n, x = some n → n < K

theorem wfKilledBelow_label_not_top {K : ℕ} {i : Fin (K + 2)}
    (h : wfKilledBelow K (wfKilledCapLabel K i)) :
    i ≠ wfKilledTop K := by
  intro hi
  subst i
  have hLabel : wfKilledCapLabel K (wfKilledTop K) = some K := by
    simp [wfKilledCapLabel, wfKilledTop]
  exact (lt_irrefl K) (h K hLabel)

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

include hb ha hd in
theorem wfKilledArrival_monotone (x : ℕ) (w : DualClockStream) (he : ∀ j, 0 < w.2 j) :
    Monotone (wfKilledArrival b a d x w) := by
  apply clockArrival_mono
  intro j
  apply (exponentialHold_pos _ (he j)).le
  cases wfKilledSkeleton b a d (some x) w.1 j with
  | none => exact le_rfl
  | some n =>
    change 0 ≤ wfDualJumpRate b a n + (n : ℝ) * d / 2
    exact add_nonneg (wfDualJumpRate_nonneg hb ha n) (by positivity)

noncomputable def wfKilledCapInput (K x : ℕ) (R : RateChain (Fin (K + 2))) (w : DualClockStream) :
    (ℕ → Fin (K + 2)) × (ℕ → ℝ) :=
  (R.jumpChain.categoricalPath w.1 (wfDualCapStart K x), w.2)

theorem wfKilledStoppedChain_Q_of_ne {K : ℕ} (i j : Fin (K + 2))
    (hi : i ≠ wfKilledTop K) :
    (wfKilledStoppedChain b a d hb ha hd K).Q i j =
      (wfKilledCapRateChain b a d hb ha hd K).Q i j := by
  simp [wfKilledStoppedChain, RateChain.stopAt, hi]

theorem wfKilledFinite_eq_before_top {K x : ℕ} (hx : x < K)
    (R : RateChain (Fin (K + 2)))
    (hR : ∀ i j : Fin (K + 2), i ≠ wfKilledTop K →
      R.Q i j = (wfKilledCapRateChain b a d hb ha hd K).Q i j)
    (w : DualClockStream) (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1)
    (j : ℕ) (hj : ∀ k < j, wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 k)) :
    wfKilledCapLabel K ((wfKilledCapInput K x R w).1 j) =
        wfKilledSkeleton b a d (some x) w.1 j ∧
      R.holdArrival (wfKilledCapInput K x R w) j = wfKilledArrival b a d x w j := by
  induction j with
  | zero =>
    constructor
    · simp [wfKilledCapInput, wfKilledSkeleton, FinChain.categoricalPath, cdfSkeleton,
        wfKilledCapLabel, wfDualCapStart, hx.le]
    · rfl
  | succ j ih =>
    let p := wfKilledCapInput K x R w
    let i := p.1 j
    let C := wfKilledCapRateChain b a d hb ha hd K
    obtain ⟨hl, hA⟩ := ih (fun k hk => hj k (Nat.lt_succ_of_lt hk))
    have hBelow : wfKilledBelow K (wfKilledCapLabel K i) := hl ▸ hj j j.lt_succ_self
    have hNot := wfKilledBelow_label_not_top hBelow
    have hRate : R.rate i = C.rate i := congrArg Neg.neg (hR i i hNot)
    have hRow : R.jumpChain.P i = C.jumpChain.P i := by
      funext k
      simp only [RateChain.jumpChain_P, RateChain.jumpMatrix, hRate, hR i k hNot]
      rfl
    have hStep : wfKilledCapLabel K (cdfChoice (cumulativeMass (C.jumpChain.P i)) (w.1 j)) =
        wfKilledNext b a d (wfKilledCapLabel K i) (w.1 j) := by
      by_cases h : i.val ≤ K
      · have he : wfKilledCapLabel K i = some i.val := by simp [wfKilledCapLabel, h]
        rw [he]
        exact cdfChoice_wfKilledCapRateChain_live b a d hb ha hd i (hBelow _ he) (hu j).1 (hu j).2
      · have he : i = Fin.last (K + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [he, cdfChoice_rate_zero C _ (wfKilledCapRateChain_rate_last b a d hb ha hd K)
          (hu j).1 (hu j).2, wfKilledCapLabel_last]
        rfl
    have hExit : C.rate i = wfKilledStateRate b a d (wfKilledCapLabel K i) := by
      by_cases h : i.val ≤ K
      · rw [wfKilledCapRateChain_rate_live b a d hb ha hd i h]
        simp [wfKilledStateRate, wfKilledCapLabel, h]
      · have he : i = Fin.last (K + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [he, wfKilledCapRateChain_rate_last, wfKilledCapLabel_last]
        rfl
    constructor
    · change wfKilledCapLabel K (cdfChoice (cumulativeMass (R.jumpChain.P i)) (w.1 j)) = _
      rw [hRow, hStep, hl]
      rfl
    · change R.holdArrival p j + exponentialHold (R.rate i) (w.2 j) = _
      rw [hA, hRate, hExit, hl]
      rfl

theorem wfKilledArrival_gt_of_first_top {K x j : ℕ} (hx : x < K)
    (w : DualClockStream) (hu : ∀ i, 0 ≤ w.1 i ∧ w.1 i < 1)
    {T : ℝ} (hNo : w ∉ wfKilledTopReached b a d hb ha hd K x T)
    (hBefore : ∀ i < j, wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 i))
    (hAt : ¬wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 j)) :
    (T : WithTop ℝ) < wfKilledArrival b a d x w j := by
  let R := wfKilledStoppedChain b a d hb ha hd K
  let p := wfKilledStoppedInput b a d hb ha hd K x w
  obtain ⟨hl, hA⟩ := wfKilledFinite_eq_before_top b a d hb ha hd hx R
    (wfKilledStoppedChain_Q_of_ne b a d hb ha hd) w hu j hBefore
  change wfKilledCapLabel K (p.1 j) = _ at hl
  change R.holdArrival p j = _ at hA
  have hTop : p.1 j = wfKilledTop K := by
    by_contra! h
    apply hAt
    rw [← hl]
    intro n hn
    unfold wfKilledCapLabel at hn
    split at hn
    · obtain rfl := Option.some.inj hn
      have hv : (p.1 j).val ≠ K :=
        fun he => h (Fin.ext (by exact he))
      omega
    · contradiction
  have hInf : R.holdArrival p (j + 1) = ⊤ := by
    change R.holdArrival p j + exponentialHold (R.rate (p.1 j)) (p.2 j) = ⊤
    have hZ : R.rate (p.1 j) = 0 := by
      simp [hTop, R, wfKilledStoppedChain, RateChain.rate_stopAt]
    simp [hZ, exponentialHold]
  by_contra! h
  exact hNo ⟨j, hA ▸ h, hInf.symm ▸ WithTop.coe_lt_top _, hTop⟩

include hb ha hd in
theorem ae_wfKilledArrival_tendsto_top (x : ℕ) :
    ∀ᵐ w ∂jumpClockMeasure, Tendsto (wfKilledArrival b a d x w) atTop (𝓝 ⊤) := by
  have hOverflow (N : ℕ) := ae_eventually_not_wfKilledTopReached
    b a d hb ha hd x (Nat.cast_nonneg N)
  have hCap (K : ℕ) :=
    (wfKilledStoppedChain b a d hb ha hd K).ae_jumpClockMeasure_tendsto_clockArrival
      (wfDualCapStart K x)
  filter_upwards [ae_wfDualClock_inputs, ae_all_iff.mpr hOverflow, ae_all_iff.mpr hCap]
    with w hw hOver hFinite
  rw [WithTop.tendsto_nhds_top_iff]
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨K, hK, hNo⟩ := ((eventually_gt_atTop x).and (hOver N)).exists
  let R := wfKilledStoppedChain b a d hb ha hd K
  let p := wfKilledStoppedInput b a d hb ha hd K x w
  have hc : Tendsto (R.holdArrival p) atTop (𝓝 ⊤) := hFinite K
  obtain ⟨j, hj⟩ := ((WithTop.tendsto_nhds_top_iff _).mp hc (N : ℝ)).exists
  have hSome : ∃ m, ((N : ℝ) : WithTop ℝ) < wfKilledArrival b a d x w m := by
    by_cases hLive : ∀ i < j, wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 i)
    · have hEq := (wfKilledFinite_eq_before_top b a d hb ha hd hK R
        (wfKilledStoppedChain_Q_of_ne b a d hb ha hd) w hw.1 j hLive).2
      change R.holdArrival p j = _ at hEq
      exact ⟨j, hEq ▸ hj⟩
    · push Not at hLive
      obtain ⟨k, _, hk⟩ := hLive
      have hEx : ∃ i, ¬wfKilledBelow K (wfKilledSkeleton b a d (some x) w.1 i) := ⟨k, hk⟩
      classical
      exact ⟨Nat.find hEx, wfKilledArrival_gt_of_first_top b a d hb ha hd hK w hw.1 hNo
        (fun i hi => of_not_not (Nat.find_min hEx hi)) (Nat.find_spec hEx)⟩
  obtain ⟨m, hm⟩ := hSome
  filter_upwards [eventually_ge_atTop m] with j hj
  exact (WithTop.coe_le_coe.mpr hN).trans_lt
    (hm.trans_le (wfKilledArrival_monotone b a d hb ha hd x w hw.2 hj))

end Rhone.Diffusion
