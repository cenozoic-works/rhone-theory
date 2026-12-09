/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualCompactPath
public import Rhone.Diffusion.WrightFisher.Duality.CemeteryDual
public import Rhone.Probability.Skorokhod.Evaluation

/-! # Finite-dimensional laws of the uncapped birth/death trajectory with killing -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

theorem wfKilledCapExpectation_single_point (K x m : ℕ) (hx : x ≤ K) (hm : m ≤ K) (t : ℝ) :
    wfCapExpectation b a d hb ha hd K (fun i => if i = m then 1 else 0) x t =
      (wfKilledCapRateChain b a d hb ha hd K).semigroup t
        (wfDualCapStart K x) (wfDualCapStart K m) := by
  let i : Fin (K + 1) := ⟨x, by omega⟩
  let j : Fin (K + 1) := ⟨m, by omega⟩
  let R := wfTruncatedDualChain b a d hb ha hd K
  let e := wfDualCapEquiv K
  have hRel := (R.relabel_lumps e).semigroup_apply_of_injective e.injective t
    (wfDualCapStart K x) (wfDualCapStart K m)
  have hEx : e (wfDualCapStart K x) = some i := by
    have sel : wfDualCapStart K x = i.castSucc := Fin.ext (min_eq_left hx)
    rw [sel]
    exact wfDualCapEquiv_apply_of_le _ hx
  have hEm : e (wfDualCapStart K m) = some j := by
    have sel : wfDualCapStart K m = j.castSucc := Fin.ext (min_eq_left hm)
    rw [sel]
    exact wfDualCapEquiv_apply_of_le _ hm
  change wfCapExpectation b a d hb ha hd K (fun k => if k = m then 1 else 0) i.val t =
    (R.relabel e).semigroup t (wfDualCapStart K x) (wfDualCapStart K m)
  rw [wfCapExpectation_of_le, hRel, hEx, hEm]
  have hPay (k : wfTruncatedDualState K) :
      wfCapPayoff K (fun i => if i = m then 1 else 0) k = if k = some j then 1 else 0 := by
    cases k with
    | none => simp [wfCapPayoff]
    | some k =>
      have h : k.val = m ↔ k = j := by rw [Fin.ext_iff]
      simp [wfCapPayoff, h]
  simp only [hPay, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

def wfKilledCapEncode (K : ℕ) : Option ℕ → Fin (K + 2)
  | none => Fin.last (K + 1)
  | some n => wfDualCapStart K n

theorem wfKilledCapLabel_injective (K : ℕ) : Function.Injective (wfKilledCapLabel K) := by
  intro i j h
  apply Fin.ext
  by_cases hi : i.val ≤ K <;> by_cases hj : j.val ≤ K
  · simpa only [wfKilledCapLabel, hi, hj, ite_true, Option.some.injEq] using h
  · simp [wfKilledCapLabel, hi, hj] at h
  · simp [wfKilledCapLabel, hi, hj] at h
  · have hi' := i.isLt
    have hj' := j.isLt
    omega

theorem wfKilledCapLabel_encode (K : ℕ) (x : Option ℕ) (hx : wfKilledBelow (K + 1) x) :
    wfKilledCapLabel K (wfKilledCapEncode K x) = x := by
  cases x with
  | none => exact wfKilledCapLabel_last K
  | some x =>
    have h := Nat.le_of_lt_succ (hx x rfl)
    simp [wfKilledCapEncode, wfKilledCapLabel, wfDualCapStart, h]

theorem tendsto_wfKilledCapRateChain_semigroup (x m : Option ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => (wfKilledCapRateChain b a d hb ha hd K).semigroup t
      (wfKilledCapEncode K x) (wfKilledCapEncode K m)) atTop
      (𝓝 (wfCemeteryTransition b a d hb ha hd t x m)) := by
  cases x with
  | none =>
    apply tendsto_const_nhds.congr'
    cases m with
    | none =>
      filter_upwards with K
      let R := wfTruncatedDualChain b a d hb ha hd K
      let e := wfDualCapEquiv K
      have hRel := (R.relabel_lumps e).semigroup_apply_of_injective e.injective t
        (Fin.last (K + 1)) (Fin.last (K + 1))
      rw [wfDualCapEquiv_last] at hRel
      change (1 : ℝ) = (R.relabel e).semigroup t (Fin.last (K + 1)) (Fin.last (K + 1))
      rw [hRel, wfTruncatedDualChain_semigroup_absorbed]
      rfl
    | some m =>
      filter_upwards with K
      let R := wfTruncatedDualChain b a d hb ha hd K
      let e := wfDualCapEquiv K
      have hRel := (R.relabel_lumps e).semigroup_apply_of_injective e.injective t
        (Fin.last (K + 1)) (wfDualCapStart K m)
      rw [wfDualCapEquiv_last, wfDualCapEquiv_apply_of_le _ (min_le_right m K)] at hRel
      change (0 : ℝ) = (R.relabel e).semigroup t (Fin.last (K + 1)) (wfDualCapStart K m)
      rw [hRel, wfTruncatedDualChain_semigroup_absorbed]
      rfl
  | some x =>
    cases m with
    | none =>
      have h := (tendsto_wfCapExpectation b a d hb ha hd (fun _ => 1)
        zero_le_one (fun _ => by norm_num) x ht).const_sub 1
      apply h.congr'
      filter_upwards [eventually_ge_atTop x] with K hx
      let R := wfTruncatedDualChain b a d hb ha hd K
      let e := wfDualCapEquiv K
      let i : Fin (K + 1) := ⟨x, by omega⟩
      have hRel := (R.relabel_lumps e).semigroup_apply_of_injective e.injective t
        (wfDualCapStart K x) (Fin.last (K + 1))
      have he : e (wfDualCapStart K x) = some i := by
        simpa only [e, wfDualCapStart, min_eq_left hx] using
          wfDualCapEquiv_apply_of_le (wfDualCapStart K x) (min_le_right x K)
      rw [he, wfDualCapEquiv_last] at hRel
      change 1 - wfCapExpectation b a d hb ha hd K (fun _ => 1) i.val t =
        (R.relabel e).semigroup t (wfDualCapStart K x) (Fin.last (K + 1))
      rw [wfCapExpectation_of_le, hRel]
      have hr := R.semigroup_row_sum t (some i)
      rw [Fintype.sum_option] at hr ⊢
      simp only [wfCapPayoff, mul_zero, mul_one, zero_add]
      linarith
    | some m =>
      have h := tendsto_wfCapExpectation b a d hb ha hd (fun i => if i = m then 1 else 0)
        zero_le_one (fun i => by split <;> norm_num) x ht
      apply h.congr'
      filter_upwards [eventually_ge_atTop x, eventually_ge_atTop m] with K hx hm
      exact wfKilledCapExpectation_single_point b a d hb ha hd K x m hx hm t

theorem wfKilledRawObservation_real_cylinder (x : ℕ) {r : ℕ}
    (v : Fin (r + 1) → ℝ) (h0 : 0 ≤ v 0) (hv : Monotone v)
    (y : Fin (r + 1) → Option ℕ) :
    jumpClockMeasure.real {w | ∀ i, wfKilledRawObservation b a d x w (v i) (y i)} =
      wfCemeteryTransition b a d hb ha hd (v 0) (some x) (y 0) *
      ∏ j : Fin r, wfCemeteryTransition b a d hb ha hd
        (v j.succ - v j.castSucc) (y j.castSucc) (y j.succ) := by
  classical
  let T := v (Fin.last r)
  have h0v (i : Fin (r + 1)) : 0 ≤ v i := h0.trans (hv (Fin.zero_le i))
  have hT : 0 ≤ T := h0v _
  let R (K : ℕ) := wfKilledCapRateChain b a d hb ha hd K
  let E (K : ℕ) : Set DualClockStream :=
    {w | ∀ i, (R K).holdObservation (wfKilledCapInput K x (R K) w)
      (v i) (wfKilledCapEncode K (y i))}
  let F : Set DualClockStream := {w | ∀ i, wfKilledRawObservation b a d x w (v i) (y i)}
  have hE (K : ℕ) : MeasurableSet (E K) := by
    change MeasurableSet {w | ∀ i, (R K).holdObservation (wfKilledCapInput K x (R K) w)
      (v i) (wfKilledCapEncode K (y i))}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      ((R K).measurableSet_holdObservation (v i) (wfKilledCapEncode K (y i))).preimage
        (((measurable_cdfSkeleton (fun v => cumulativeMass ((R K).jumpChain.P v))
          (wfDualCapStart K x)).comp measurable_fst).prodMk measurable_snd)
  have hAll (w : DualClockStream) (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1)
      (he : ∀ j, 0 < w.2 j) (hD : Tendsto (wfKilledArrival b a d x w) atTop (𝓝 ⊤))
      (K : ℕ) (hx : x < K) (hy : ∀ i, wfKilledBelow (K + 1) (y i))
      (hn : w ∉ wfKilledTopReached b a d hb ha hd K x T) : w ∈ E K ↔ w ∈ F := by
    constructor
    · intro hOld i
      obtain ⟨m, hm⟩ := exists_wfKilledRawObservation b a d x w hD (h0v i)
      obtain ⟨j, hj, hJ⟩ := wfKilledRawObservation_cap b a d hb ha hd x K hx w hu he
        (hv (Fin.le_last i)) hn hm
      have hSame := (R K).holdObservation_unique _ he hJ (hOld i)
      have hM : m = y i := by
        rw [← hj, hSame]
        exact wfKilledCapLabel_encode K (y i) (hy i)
      exact hM ▸ hm
    · intro hNew i
      obtain ⟨j, hj, hJ⟩ := wfKilledRawObservation_cap b a d hb ha hd x K hx w hu he
        (hv (Fin.le_last i)) hn (hNew i)
      have hSame : j = wfKilledCapEncode K (y i) := (wfKilledCapLabel_injective K)
        (hj.trans (wfKilledCapLabel_encode K (y i) (hy i)).symm)
      exact hSame ▸ hJ
  have hEq : ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ K in atTop, w ∈ E K ↔ w ∈ F := by
    filter_upwards [ae_wfDualClock_inputs, ae_wfKilledArrival_tendsto_top b a d hb ha hd x,
      ae_eventually_not_wfKilledTopReached b a d hb ha hd x hT] with w hw hD hNo
    let M := Finset.univ.sup (fun i => (y i).getD 0)
    have hi (i : Fin (r + 1)) : (y i).getD 0 ≤ M :=
      Finset.le_sup (f := fun j => (y j).getD 0) (Finset.mem_univ i)
    filter_upwards [eventually_gt_atTop x, eventually_ge_atTop M, hNo] with K hx hK hn
    apply hAll w hw.1 hw.2 hD K hx _ hn
    intro i n hn
    have hi' := hi i
    rw [hn] at hi'
    exact Nat.lt_succ_of_le (hi'.trans hK)
  have hF : NullMeasurableSet F jumpClockMeasure := by
    refine ⟨liminf E atTop, MeasurableSet.measurableSet_liminf hE, ?_⟩
    filter_upwards [hEq] with w hw
    apply propext
    rw [mem_liminf_iff_eventually_mem]
    exact ⟨fun h => hw.mono (fun _ hk => hk.mpr h),
      fun h => ((hw.and h).mono (fun _ hk => hk.1.mp hk.2)).exists |>.choose_spec⟩
  have hLim : Tendsto (fun K => jumpClockMeasure.real (E K)) atTop
      (𝓝 (jumpClockMeasure.real F)) := by
    let I (s : Set DualClockStream) := s.indicator (fun _ => (1 : ℝ))
    have hI (K : ℕ) : Measurable (I (E K)) := measurable_const.indicator (hE K)
    have hD := tendsto_integral_of_dominated_convergence (μ := jumpClockMeasure)
      (F := fun k => I (E k)) (f := I F) (fun _ => 1)
      (fun K => (hI K).aestronglyMeasurable) (integrable_const _) (fun K => by
        apply Eventually.of_forall
        intro w
        by_cases hw : w ∈ E K <;> simp [I, hw]) (by
        filter_upwards [hEq] with w hw
        apply tendsto_const_nhds.congr'
        filter_upwards [hw] with K hk
        by_cases h : w ∈ F
        · simp [I, h, hk.mpr h]
        · have hK : w ∉ E K := fun he => h (hk.mp he)
          simp [I, h, hK])
    have hIF : (∫ w, I F w ∂jumpClockMeasure) = jumpClockMeasure.real F := by
      simp only [I, integral_indicator₀ hF, integral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply_univ]
    simpa only [I, integral_indicator_const (1 : ℝ) (hE _), smul_eq_mul, mul_one, hIF] using hD
  have hFinite (K : ℕ) : jumpClockMeasure.real (E K) =
      (R K).semigroup (v 0) (wfDualCapStart K x) (wfKilledCapEncode K (y 0)) *
      ∏ j : Fin r, (R K).semigroup (v j.succ - v j.castSucc)
        (wfKilledCapEncode K (y j.castSucc)) (wfKilledCapEncode K (y j.succ)) := by
    exact (R K).jumpClockMeasure_real_arrival_cylinder v h0 hv
      (fun i => wfKilledCapEncode K (y i)) (wfDualCapStart K x)
  have hSemi := (tendsto_wfKilledCapRateChain_semigroup b a d hb ha hd (some x) (y 0) h0).mul
    (tendsto_finsetProd (Finset.univ : Finset (Fin r)) fun j _ =>
      tendsto_wfKilledCapRateChain_semigroup b a d hb ha hd (y j.castSucc) (y j.succ)
        (sub_nonneg.mpr (hv (Fin.castSucc_le_succ j))))
  exact tendsto_nhds_unique hLim (hSemi.congr fun K => (hFinite K).symm)

theorem wfKilledCompactPathLaw_real_cylinder (x : ℕ)
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T (Option ℕ))] [BorelSpace (D T (Option ℕ))]
    {r : ℕ} (v : Fin (r + 1) → Set.Icc (0 : ℝ) T) (hv : Monotone v) (y : Fin (r + 1) → Option ℕ) :
    (wfKilledCompactPathLaw b a d hb ha hd x hT : Measure (D T (Option ℕ))).real
        {f | ∀ i, f (v i) = y i} =
      wfCemeteryTransition b a d hb ha hd (v 0).val (some x) (y 0) *
      ∏ j : Fin r, wfCemeteryTransition b a d hb ha hd
        ((v j.succ).val - (v j.castSucc).val) (y j.castSucc) (y j.succ) := by
  let E : Set (D T (Option ℕ)) := {f | ∀ i, f (v i) = y i}
  have hE : MeasurableSet E := by
    change MeasurableSet {f : D T (Option ℕ) | ∀ i, f (v i) = y i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_skorokhod_eval_discrete (v i)) measurable_const
  change (jumpClockMeasure.map (wfKilledCompactPath b a d hb ha hd x hT)).real E = _
  have hM := aemeasurable_wfKilledCompactPath b a d hb ha hd x hT
  rw [map_measureReal_apply_of_aemeasurable hM hE]
  have hRaw := wfKilledRawObservation_real_cylinder b a d hb ha hd x
    (fun i => (v i).val) (v 0).property.1 (fun _ _ h => hv h) y
  refine (congrArg ENNReal.toReal (measure_congr ?_)).trans hRaw
  filter_upwards [ae_wfDualClock_inputs, ae_wfKilledCompactPath_rawObservation b a d hb ha hd x hT]
    with w hw hObs
  apply propext
  change (∀ i, wfKilledCompactPath b a d hb ha hd x hT w (v i) = y i) ↔
    ∀ i, wfKilledRawObservation b a d x w (v i).val (y i)
  exact ⟨fun h i => h i ▸ hObs (v i), fun h i =>
    wfKilledRawObservation_unique b a d hb ha hd x w hw.2 (hObs (v i)) (h i)⟩

end Rhone.Diffusion
