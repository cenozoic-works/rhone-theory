/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathCompactPath
public import Rhone.Probability.Skorokhod.Evaluation

/-! # Finite-dimensional laws of the uncapped birth/death trajectory -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a)

theorem wfCapExpectation_single_point (K x m : ℕ) (hx : x ≤ K) (hm : m ≤ K) (t : ℝ) :
    wfCapExpectation b a 0 hb.le ha le_rfl K (fun i => if i = m then 1 else 0) x t =
      (wfDualCapRateChain b a hb.le ha K).semigroup t
        (wfDualCapStart K x) (wfDualCapStart K m) := by
  let i : Fin (K + 1) := ⟨x, by omega⟩
  let j : Fin (K + 1) := ⟨m, by omega⟩
  let R := wfTruncatedDualChain b a 0 hb.le ha le_rfl K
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
  change wfCapExpectation b a 0 hb.le ha le_rfl K (fun k => if k = m then 1 else 0) i.val t =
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

theorem tendsto_wfDualCapRateChain_semigroup (x m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => (wfDualCapRateChain b a hb.le ha K).semigroup t
      (wfDualCapStart K x) (wfDualCapStart K m)) atTop
      (𝓝 (wfUnboundedTransition b a hb.le ha t x m)) := by
  have h := tendsto_wfCapExpectation b a 0 hb.le ha le_rfl (fun i => if i = m then 1 else 0)
    zero_le_one (fun i => by split <;> norm_num) x ht
  apply h.congr'
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop m] with K hx hm
  exact wfCapExpectation_single_point b a hb ha K x m hx hm t

theorem wfDualRawObservation_real_cylinder (x : ℕ) {r : ℕ}
    (v : Fin (r + 1) → ℝ) (h0 : 0 ≤ v 0) (hv : Monotone v)
    (y : Fin (r + 1) → ℕ) :
    jumpClockMeasure.real {w | ∀ i, wfDualRawObservation b a x w (v i) (y i)} =
      wfUnboundedTransition b a hb.le ha (v 0) x (y 0) *
      ∏ j : Fin r, wfUnboundedTransition b a hb.le ha
        (v j.succ - v j.castSucc) (y j.castSucc) (y j.succ) := by
  classical
  let T := v (Fin.last r)
  have h0v (i : Fin (r + 1)) : 0 ≤ v i := h0.trans (hv (Fin.zero_le i))
  have hT : 0 ≤ T := h0v _
  let R (K : ℕ) := wfDualCapRateChain b a hb.le ha K
  let E (K : ℕ) : Set DualClockStream :=
    {w | ∀ i, (R K).holdObservation (wfDualCapInput b a hb.le ha K x w)
      (v i) (wfDualCapStart K (y i))}
  let F : Set DualClockStream := {w | ∀ i, wfDualRawObservation b a x w (v i) (y i)}
  have hE (K : ℕ) : MeasurableSet (E K) := by
    change MeasurableSet {w | ∀ i, (R K).holdObservation (wfDualCapInput b a hb.le ha K x w)
      (v i) (wfDualCapStart K (y i))}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      ((R K).measurableSet_holdObservation (v i) (wfDualCapStart K (y i))).preimage
        (measurable_wfDualCapInput b a hb.le ha K x)
  have hAll (w : DualClockStream) (hu : ∀ j, 0 ≤ w.1 j ∧ w.1 j < 1)
      (he : ∀ j, 0 < w.2 j) (hD : Tendsto (wfDualArrival b a x w) atTop (𝓝 ⊤))
      (K : ℕ) (hx : x ≤ K) (hy : ∀ i, y i ≤ K)
      (hn : w ∉ wfDualCapOverflow b a hb.le ha K x T) : w ∈ E K ↔ w ∈ F := by
    constructor
    · intro hOld i
      obtain ⟨m, hm⟩ := exists_wfDualRawObservation b a x w hD (h0v i)
      obtain ⟨j, hj, hJ⟩ := wfDualRawObservation_cap b a hb ha x K hx w hu he
        (hv (Fin.le_last i)) hn hm
      have hSame := (R K).holdObservation_unique _ he hJ (hOld i)
      have hM : m = y i := by
        rw [← hj, hSame]
        exact min_eq_left (hy i)
      exact hM ▸ hm
    · intro hNew i
      obtain ⟨j, hj, hJ⟩ := wfDualRawObservation_cap b a hb ha x K hx w hu he
        (hv (Fin.le_last i)) hn (hNew i)
      have hSame : j = wfDualCapStart K (y i) := Fin.ext (hj.trans (min_eq_left (hy i)).symm)
      exact hSame ▸ hJ
  have hEq : ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ K in atTop, w ∈ E K ↔ w ∈ F := by
    filter_upwards [ae_wfDualClock_inputs, ae_wfDualArrival_tendsto_top b a hb ha x,
      ae_eventually_not_wfDualCapOverflow b a hb.le ha x hT] with w hw hD hNo
    let M := Finset.univ.sup y
    have hi (i : Fin (r + 1)) : y i ≤ M := Finset.le_sup (Finset.mem_univ i)
    filter_upwards [eventually_ge_atTop x, eventually_ge_atTop M, hNo] with K hx hK hn
    exact hAll w hw.1 hw.2 hD K hx (fun i => (hi i).trans hK) hn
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
      (R K).semigroup (v 0) (wfDualCapStart K x) (wfDualCapStart K (y 0)) *
      ∏ j : Fin r, (R K).semigroup (v j.succ - v j.castSucc)
        (wfDualCapStart K (y j.castSucc)) (wfDualCapStart K (y j.succ)) := by
    exact (R K).jumpClockMeasure_real_arrival_cylinder v h0 hv
      (fun i => wfDualCapStart K (y i)) (wfDualCapStart K x)
  have hSemi := (tendsto_wfDualCapRateChain_semigroup b a hb ha x (y 0) h0).mul
    (tendsto_finsetProd (Finset.univ : Finset (Fin r)) fun j _ =>
      tendsto_wfDualCapRateChain_semigroup b a hb ha (y j.castSucc) (y j.succ)
        (sub_nonneg.mpr (hv (Fin.castSucc_le_succ j))))
  exact tendsto_nhds_unique hLim (hSemi.congr fun K => (hFinite K).symm)

theorem wfDualCompactPathLaw_real_cylinder (x : ℕ)
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T ℕ)] [BorelSpace (D T ℕ)]
    {r : ℕ} (v : Fin (r + 1) → Set.Icc (0 : ℝ) T) (hv : Monotone v) (y : Fin (r + 1) → ℕ) :
    (wfDualCompactPathLaw b a hb ha x hT : Measure (D T ℕ)).real
        {f | ∀ i, f (v i) = y i} =
      wfUnboundedTransition b a hb.le ha (v 0).val x (y 0) *
      ∏ j : Fin r, wfUnboundedTransition b a hb.le ha
        ((v j.succ).val - (v j.castSucc).val) (y j.castSucc) (y j.succ) := by
  let E : Set (D T ℕ) := {f | ∀ i, f (v i) = y i}
  have hE : MeasurableSet E := by
    change MeasurableSet {f : D T ℕ | ∀ i, f (v i) = y i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_skorokhod_eval_discrete (v i)) measurable_const
  change (jumpClockMeasure.map (wfDualCompactPath b a hb ha x hT)).real E = _
  rw [map_measureReal_apply_of_aemeasurable (aemeasurable_wfDualCompactPath b a hb ha x hT) hE]
  have hRaw := wfDualRawObservation_real_cylinder b a hb ha x
    (fun i => (v i).val) (v 0).property.1 (fun _ _ h => hv h) y
  refine (congrArg ENNReal.toReal (measure_congr ?_)).trans hRaw
  filter_upwards [ae_wfDualClock_inputs, ae_wfDualCompactPath_rawObservation b a hb ha x hT]
    with w hw hObs
  apply propext
  change (∀ i, wfDualCompactPath b a hb ha x hT w (v i) = y i) ↔
    ∀ i, wfDualRawObservation b a x w (v i).val (y i)
  exact ⟨fun h i => h i ▸ hObs (v i), fun h i =>
    wfDualRawObservation_unique b a hb ha x w hw.2 (hObs (v i)) (h i)⟩

end Rhone.Diffusion
