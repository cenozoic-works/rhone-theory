/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathStoppedClock
public import Rhone.MarkovChain.JumpProcesses.JumpHoldCylinder
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Pathwise nonexplosion for Wright–Fisher's ancestral degree process -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Filter Topology Rhone.MarkovChain
open scoped ENNReal

abbrev DualClockStream := (ℕ → ℝ) × (ℕ → ℝ)

def wfDualCapStart (K x : ℕ) : Fin (K + 2) := ⟨min x K, by omega⟩

noncomputable def wfDualCapInput (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (K x : ℕ)
    (w : DualClockStream) : (ℕ → Fin (K + 2)) × (ℕ → ℝ) :=
  ((wfDualCapRateChain b a hb ha K).jumpChain.categoricalPath w.1 (wfDualCapStart K x), w.2)

theorem measurable_wfDualCapInput (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (K x : ℕ) :
    Measurable (wfDualCapInput b a hb ha K x) :=
  ((measurable_cdfSkeleton (fun y =>
    cumulativeMass ((wfDualCapRateChain b a hb ha K).jumpChain.P y))
    (wfDualCapStart K x)).comp measurable_fst).prodMk measurable_snd

def wfDualCapOverflow (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (K x : ℕ) (T : ℝ) :
    Set DualClockStream :=
  {w | (wfDualCapRateChain b a hb ha K).holdObservation
    (wfDualCapInput b a hb ha K x w) T (Fin.last (K + 1))}

theorem wfDualCapOverflow_real (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (K x : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    jumpClockMeasure.real (wfDualCapOverflow b a hb ha K x T) =
      (wfTruncatedDualChain b a 0 hb ha le_rfl K).semigroup T
        (some ⟨min x K, by omega⟩) none := by
  let R := wfDualCapRateChain b a hb ha K
  let e := wfDualCapEquiv K
  let z := Fin.last (K + 1)
  let i := wfDualCapStart K x
  let E := {p | R.holdObservation p T z}
  have hE : MeasurableSet E := R.measurableSet_holdObservation T z
  have hMap := R.map_jumpClockMeasure_jumpHoldLaw i
  change jumpClockMeasure.real ((wfDualCapInput b a hb ha K x) ⁻¹' E) = _
  rw [← map_measureReal_apply (measurable_wfDualCapInput b a hb ha K x) hE]
  change (jumpClockMeasure.map (fun w => (R.jumpChain.categoricalPath w.1 i, w.2))).real E = _
  rw [hMap]
  have hPoint := RateChain.jumpHoldLaw_real_holdObservation_cylinder_fin
    (m := 0) R (fun _ => T) hT monotone_const (fun _ => z) i
  have hEq : {p | ∀ _ : Fin 1, R.holdObservation p T z} = E := by
    ext p
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [hEq] at hPoint
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hPoint
  have hL := (wfTruncatedDualChain b a 0 hb ha le_rfl K).relabel_lumps e
  have hRelabel : R.semigroup T i z =
      (wfTruncatedDualChain b a 0 hb ha le_rfl K).semigroup T (e i) (e z) :=
    hL.semigroup_apply_of_injective e.injective T i z
  rw [hPoint, hRelabel, wfDualCapEquiv_last]
  rw [wfDualCapEquiv_apply_of_le i (by dsimp [i, wfDualCapStart]; omega)]
  rfl

theorem ae_eventually_not_wfDualCapOverflow (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (x : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ K : ℕ in atTop, w ∉ wfDualCapOverflow b a hb ha K x T := by
  let C : ℝ := b * T * Real.exp ((b + 1 / 4) ^ 2 * T) * (2 : ℝ) ^ x
  have hS : Summable (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one
      (r := (1 / 2 : ℝ)) 1 (by norm_num)
    simpa only [pow_one] using h.mul_left C
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun K => ?_)
  rw [← ofReal_measureReal (measure_ne_top jumpClockMeasure _),
    wfDualCapOverflow_real b a hb ha K x hT]
  apply ENNReal.ofReal_le_ofReal
  let i : Fin (K + 1) := ⟨min x K, by omega⟩
  refine (wfTruncatedDualChain_overflow_bound b a hb ha K i hT).trans ?_
  calc
    _ ≤ b * (K : ℝ) * T * Real.exp ((b + 1 / 4) ^ 2 * T) *
        (2 : ℝ) ^ x / (2 : ℝ) ^ K := by
      have he : i.val ≤ x := min_le_left _ _
      gcongr; norm_num
    _ = _ := by
      dsimp only [C]
      simp only [div_eq_mul_inv, ← inv_pow]
      ring

theorem ae_wfDualClock_inputs :
    ∀ᵐ w ∂jumpClockMeasure, (∀ j, 0 ≤ w.1 j ∧ w.1 j < 1) ∧ (∀ j, 0 < w.2 j) := by
  have hPos := ae_jumpClockMeasure_inputs (n := 0) (fun _ _ => 0)
  have hU : ∀ᵐ w ∂jumpClockMeasure, ∀ j, w.1 j ∈ Set.Ico (0 : ℝ) 1 := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold jumpClockMeasure
    exact Measure.quasiMeasurePreserving_fst.ae ae_uniformClock_mem
  exact (hU.and hPos).mono fun _ h => ⟨h.1, h.2.2⟩

variable (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a)

include hb ha in
theorem wfDualArrival_monotone (x : ℕ) (w : DualClockStream) (he : ∀ j, 0 < w.2 j) :
    Monotone (wfDualArrival b a x w) :=
  clockArrival_mono fun j => (exponentialHold_pos (wfDualJumpRate_nonneg hb.le ha _) (he j)).le

theorem wfDualArrival_gt_of_first_exit {K x j : ℕ} (hx : x ≤ K)
    (w : DualClockStream) (hu : ∀ i, 0 ≤ w.1 i ∧ w.1 i < 1)
    {T : ℝ} (hNo : w ∉ wfDualCapOverflow b a hb.le ha K x T)
    (hBefore : ∀ i < j, wfDualSkeleton b a x w.1 i ≤ K)
    (hOut : K < wfDualSkeleton b a x w.1 j) :
    (T : WithTop ℝ) < wfDualArrival b a x w j := by
  let R := wfDualCapRateChain b a hb.le ha K
  let p := wfDualCapInput b a hb.le ha K x w
  have heStart : wfDualCapStart K x = ⟨x, by omega⟩ := Fin.ext (min_eq_left hx)
  have heJ : (p.1 j).val = wfDualSkeleton b a x w.1 j := by
    simp only [p, wfDualCapInput, heStart]
    exact wfDualCap_categoricalPath_eq_before_exit b a hb ha hx w.1 hu j hBefore
  have hLast : p.1 j = Fin.last (K + 1) := by
    apply Fin.ext
    have hi := (p.1 j).isLt
    simp only [Fin.val_last]
    omega
  have heArr : R.holdArrival p j = wfDualArrival b a x w j := by
    simp only [p, wfDualCapInput, heStart, R]
    exact wfDualCap_arrival_eq_before_exit b a hb ha hx w hu j hBefore
  have hInf : R.holdArrival p (j + 1) = ⊤ := by
    change R.holdArrival p j + exponentialHold (R.rate (p.1 j)) (p.2 j) = ⊤
    rw [hLast, wfDualCapRateChain_rate_last, exponentialHold]
    simp
  by_contra! hle
  exact hNo ⟨j, heArr ▸ hle, hInf.symm ▸ WithTop.coe_lt_top _, hLast⟩

include hb ha in
theorem ae_wfDualArrival_tendsto_top (x : ℕ) :
    ∀ᵐ w ∂jumpClockMeasure, Tendsto (wfDualArrival b a x w) atTop (𝓝 ⊤) := by
  have hOverflow (N : ℕ) := ae_eventually_not_wfDualCapOverflow b a hb.le ha x (Nat.cast_nonneg N)
  have hCap (K : ℕ) :=
    (wfDualCapRateChain b a hb.le ha K).ae_jumpClockMeasure_tendsto_clockArrival
      (wfDualCapStart K x)
  filter_upwards [ae_wfDualClock_inputs, ae_all_iff.mpr hOverflow, ae_all_iff.mpr hCap]
    with w hw hOver hFinite
  rw [WithTop.tendsto_nhds_top_iff]
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨K, hK, hNo⟩ := ((eventually_ge_atTop x).and (hOver N)).exists
  let R := wfDualCapRateChain b a hb.le ha K
  let p := wfDualCapInput b a hb.le ha K x w
  have hc : Tendsto (R.holdArrival p) atTop (𝓝 ⊤) := hFinite K
  obtain ⟨j, hj⟩ := ((WithTop.tendsto_nhds_top_iff _).mp hc (N : ℝ)).exists
  have hSome : ∃ m, ((N : ℝ) : WithTop ℝ) < wfDualArrival b a x w m := by
    by_cases hLive : ∀ i < j, wfDualSkeleton b a x w.1 i ≤ K
    · refine ⟨j, ?_⟩
      have heStart : wfDualCapStart K x = ⟨x, by omega⟩ := Fin.ext (min_eq_left hK)
      rw [← wfDualCap_arrival_eq_before_exit b a hb ha hK w hw.1 j hLive]
      simpa only [R, p, wfDualCapInput, heStart] using hj
    · push Not at hLive
      have hEx : ∃ i, K < wfDualSkeleton b a x w.1 i :=
        let ⟨i, _, hi⟩ := hLive
        ⟨i, hi⟩
      refine ⟨Nat.find hEx, ?_⟩
      exact wfDualArrival_gt_of_first_exit b a hb ha hK w hw.1 hNo
        (fun i hi => le_of_not_gt (Nat.find_min hEx hi)) (Nat.find_spec hEx)
  obtain ⟨m, hm⟩ := hSome
  filter_upwards [eventually_ge_atTop m] with i hi
  exact ((WithTop.coe_le_coe.mpr hN).trans_lt hm).trans_le
    (wfDualArrival_monotone b a hb ha x w hw.2 hi)

end Rhone.Diffusion
