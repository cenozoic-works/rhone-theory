/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockRestart
public import Rhone.MarkovChain.JumpProcesses.FirstJumpClockBridge
public import Rhone.MarkovChain.JumpProcesses.JumpClockTail

/-! # Endpoint laws of the finite-jump common-clock process -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

def clockEndpointWeight : ℕ → ℝ → Ω → Fin (n + 1) → Fin (n + 1) → ℝ
  | 0, t, w, x, y =>
    if (t : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) then
      if x = y then 1 else 0 else 0
  | k + 1, t, w, x, y =>
    if (t : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) then
      if x = y then 1 else 0
    else
      clockEndpointWeight k (t - w.2 0 / R.rate x)
        (fun j => w.1 (j + 1), fun j => w.2 (j + 1)) (R.jumpChain.categoricalPath w.1 x 1) y

theorem norm_clockEndpointWeight_le_one (k : ℕ) (t : ℝ) (w : Ω) (x y : Fin (n + 1)) :
    ‖R.clockEndpointWeight k t w x y‖ ≤ 1 := by
  induction k generalizing t w x with
  | zero => simp only [clockEndpointWeight]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [clockEndpointWeight]
    split_ifs <;> first | exact ih _ _ _ | norm_num

theorem measurable_clockEndpointWeight (k : ℕ) (x y : Fin (n + 1)) :
    Measurable (fun a : ℝ × Ω => R.clockEndpointWeight k a.1 a.2 x y) := by
  induction k generalizing x
  all_goals
    have hcut : MeasurableSet {a : ℝ × Ω |
        (a.1 : WithTop ℝ) < exponentialHold (R.rate x) (a.2.2 0)} :=
      measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
        ((measurable_exponentialHold _).comp ((measurable_pi_apply 0).comp measurable_snd.snd))
  case zero => exact measurable_const.ite hcut measurable_const
  case succ k ih =>
    have hSkeleton : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x) :=
      measurable_cdfSkeleton (fun z => cumulativeMass (R.jumpChain.P z)) x
    have hCat : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x 1) :=
      (measurable_pi_apply 1).comp hSkeleton
    have hNext : Measurable (fun a : ℝ × Ω => R.jumpChain.categoricalPath a.2.1 x 1) :=
      hCat.comp measurable_snd.fst
    have hArg : Measurable (fun a : ℝ × Ω => (a.1 - a.2.2 0 / R.rate x,
        (fun j : ℕ => a.2.1 (j + 1), fun j : ℕ => a.2.2 (j + 1)))) := by
      apply Measurable.prodMk
      · exact measurable_fst.sub (((measurable_pi_apply 0).comp measurable_snd.snd).div_const _)
      · exact (Measurable.of_eval fun j => (measurable_pi_apply (j + 1)).comp
          measurable_snd.fst).prodMk (Measurable.of_eval fun j =>
            (measurable_pi_apply (j + 1)).comp measurable_snd.snd)
    have hFunc : Measurable (fun a : Fin (n + 1) × (ℝ × Ω) =>
        R.clockEndpointWeight k a.2.1 a.2.2 a.1 y) :=
      measurable_from_prod_countable_right ih
    exact measurable_const.ite hcut (hFunc.comp (hNext.prodMk hArg))

theorem integral_clockEndpointWeight (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : Fin (n + 1)) :
    (∫ w, R.clockEndpointWeight k t w x y ∂jumpClockMeasure) = R.firstJumpApprox k t x y := by
  classical
  induction k generalizing t x
  all_goals
    let A := {e : ℝ | (t : WithTop ℝ) < exponentialHold (R.rate x) e}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_exponentialHold _)
    let d : ℝ := if x = y then 1 else 0
    have hdi : ‖d‖ ≤ 1 := by dsimp [d]; split_ifs <;> norm_num
    have hBase : (∫ e, A.indicator (fun _ => d) e ∂expMeasure 1) = R.firstJumpApprox 0 t x y := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul,
        R.firstJumpApprox_zero_eq_clock ht]
  case zero =>
    let F (a : ℝ × (Fin (n + 1) × Ω)) := if a.1 ∈ A then d else 0
    have hF : Measurable F := measurable_const.ite (measurable_fst hA) measurable_const
    have hFbound (a : ℝ × (Fin (n + 1) × Ω)) : ‖F a‖ ≤ 1 := by
      by_cases ha : a.1 ∈ A
      · simpa [F, ha] using hdi
      · simp [F, ha]
    have h := R.jumpChain.integral_jumpClockMeasure_restart x F hF 1 hFbound
    change (∫ w, R.clockEndpointWeight 0 t w x y ∂jumpClockMeasure) = _
    rw [← hBase]
    change (∫ w, F (w.2 0, (R.jumpChain.categoricalPath w.1 x 1,
      (fun j => w.1 (j + 1), fun j => w.2 (j + 1)))) ∂jumpClockMeasure) = _
    rw [h]
    apply integral_congr_ae
    refine ae_of_all _ fun e => ?_
    have hConst (z : Fin (n + 1)) : (∫ w, F (e, (z, w)) ∂jumpClockMeasure) =
        A.indicator (fun _ => d) e := by
      apply integral_eq_const
      exact ae_of_all _ fun _ => by simp only [F, Set.indicator_apply]
    simp_rw [hConst, ← sum_mul, R.jumpChain.row_sum, one_mul]
  case succ k ih =>
    let F (a : ℝ × (Fin (n + 1) × Ω)) := if a.1 ∈ A then d else
      R.clockEndpointWeight k (t - a.1 / R.rate x) a.2.2 a.2.1 y
    have hFcore : Measurable (fun a : Fin (n + 1) × (ℝ × Ω) =>
        R.clockEndpointWeight k a.2.1 a.2.2 a.1 y) :=
      measurable_from_prod_countable_right (fun z => R.measurable_clockEndpointWeight k z y)
    have hFm : Measurable F := measurable_const.ite (measurable_fst hA)
      (hFcore.comp (measurable_snd.fst.prodMk
        ((measurable_const.sub (measurable_fst.div_const _)).prodMk measurable_snd.snd)))
    have hFbound (a : ℝ × (Fin (n + 1) × Ω)) : ‖F a‖ ≤ 1 := by
      by_cases ha : a.1 ∈ A
      · simpa [F, ha] using hdi
      · simpa [F, ha] using R.norm_clockEndpointWeight_le_one k _ _ _ _
    change (∫ w, F (w.2 0, (R.jumpChain.categoricalPath w.1 x 1,
      (fun j => w.1 (j + 1), fun j => w.2 (j + 1)))) ∂jumpClockMeasure) = _
    rw [R.jumpChain.integral_jumpClockMeasure_restart x F hFm 1 hFbound,
      R.firstJumpApprox_succ_eq_clock k ht, ← hBase]
    let G (e : ℝ) := ∑ z, R.jumpChain.P x z * R.firstJumpApprox k (t - e / R.rate x) z y
    have hEq (e : ℝ) :
        (∑ z, R.jumpChain.P x z * ∫ w, F (e, (z, w)) ∂jumpClockMeasure) =
          (A.indicator (fun _ => d) e + (Aᶜ).indicator G e) := by
      by_cases he : e ∈ A
      · simp [F, he, ← sum_mul, R.jumpChain.row_sum]
      · have hle : exponentialHold (R.rate x) e ≤ (t : WithTop ℝ) := le_of_not_gt he
        have hn : R.rate x ≠ 0 := by
          intro h
          simp [exponentialHold, h] at hle
        have htime : 0 ≤ t - e / R.rate x := by
          rw [exponentialHold, ite_eq_right hn, WithTop.coe_le_coe] at hle
          exact sub_nonneg.mpr hle
        simp only [F, he, ite_eq_right, Set.indicator_of_notMem, Set.mem_compl_iff,
          not_false_eq_true, Set.indicator_of_mem, zero_add, G]
        apply sum_congr rfl
        intro z _
        rw [ih htime z]
    simp_rw [hEq]
    have hGc : Continuous G := continuous_finsetSum _ fun z _ =>
      continuous_const.mul ((R.continuous_firstJumpApprox k z y).comp
        (continuous_const.sub (continuous_id.div_const _)))
    have hGi : Integrable ((Aᶜ).indicator G) (expMeasure 1) := by
      have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
      refine Integrable.of_bound (hGc.measurable.indicator hA.compl).aestronglyMeasurable 1 ?_
      refine ae_of_all _ fun e => ?_
      by_cases he : e ∈ A
      · simp [he]
      · have hUniform : ‖∑ z, R.jumpChain.P x z *
            ∫ w, F (e, (z, w)) ∂jumpClockMeasure‖ ≤ 1 := by
          calc
            _ ≤ ∑ z, ‖R.jumpChain.P x z * ∫ w, F (e, (z, w)) ∂jumpClockMeasure‖ :=
              norm_sum_le _ _
            _ ≤ ∑ z, R.jumpChain.P x z * 1 := by
              apply sum_le_sum
              intro z _
              rw [norm_mul, Real.norm_of_nonneg (R.jumpChain.nonneg _ _)]
              apply mul_le_mul_of_nonneg_left _ (R.jumpChain.nonneg _ _)
              simpa only [probReal_univ, mul_one] using
                (norm_integral_le_of_norm_le_const
                  (μ := jumpClockMeasure) (ae_of_all _ fun w => hFbound (e, z, w)))
            _ = 1 := by simp [R.jumpChain.row_sum]
        rw [hEq e, Set.indicator_of_notMem he, zero_add] at hUniform
        exact hUniform
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [integral_add ((integrable_const d).indicator hA) hGi, integral_indicator hA.compl]
    have hAc : Aᶜ = {e | exponentialHold (R.rate x) e ≤ (t : WithTop ℝ)} := by
      ext e
      exact not_lt (a := (t : WithTop ℝ)) (b := exponentialHold (R.rate x) e)
    rw [hAc]

theorem tendsto_integral_clockEndpointWeight {t : ℝ} (ht : 0 ≤ t) (x y : Fin (n + 1)) :
    Tendsto (fun k => ∫ w, R.clockEndpointWeight k t w x y ∂jumpClockMeasure)
      atTop (𝓝 (R.semigroup t x y)) := by
  simp_rw [R.integral_clockEndpointWeight _ ht]
  exact R.tendsto_firstJumpApprox ht x y

end Rhone.MarkovChain.RateChain
