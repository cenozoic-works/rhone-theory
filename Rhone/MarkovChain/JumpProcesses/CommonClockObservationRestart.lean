/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockResidualOccupation
public import Rhone.MarkovChain.JumpProcesses.FirstJumpClockBridge

/-! # Common-clock restart after observing a deterministic-time state -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

private theorem integral_cut_survival
    (G : ℝ → Ω → Fin (n + 1) → ℝ) (hGm : ∀ x, Measurable (fun a : ℝ × Ω => G a.1 a.2 x))
    (hRes : ∀ (s : ℝ), 0 ≤ s → ∀ (w : Ω), (∀ j, 0 < w.2 j) → ∀ x : Fin (n + 1),
      (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) →
      G s w x = G 0 (residualJumpClock (R.rate x * s) w) x)
    {s : ℝ} (hs : 0 ≤ s) (x : Fin (n + 1)) :
    (∫ w in {w : Ω | (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0)},
      G s w x ∂jumpClockMeasure) = Real.exp (-(R.rate x * s)) *
      ∫ w, G 0 w x ∂jumpClockMeasure := by
  let A := {w : Ω | (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0)}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const
    ((measurable_exponentialHold _).comp ((measurable_pi_apply 0).comp measurable_snd))
  have hPos : ∀ᵐ w ∂jumpClockMeasure, ∀ j, 0 < w.2 j :=
    (ae_jumpClockMeasure_inputs (fun z => cumulativeMass (R.jumpChain.P z))).mono fun _ h => h.2
  have he : (fun w => G s w x) =ᵐ[jumpClockMeasure.restrict A]
      fun w => G 0 (residualJumpClock (R.rate x * s) w) x :=
    (ae_restrict_iff' hAm).2 (hPos.mono fun w hw hwA => hRes s hs w hw x hwA)
  change (∫ w in A, G s w x ∂jumpClockMeasure) = _
  rw [integral_congr_ae he]
  by_cases hR : R.rate x = 0
  · have hA : A = Set.univ := by
      ext w
      simp [A, exponentialHold, hR]
    have hz (w : Ω) : residualJumpClock 0 w = w := by
      apply Prod.ext
      · rfl
      · funext j
        by_cases hj : j = 0 <;> simp [residualJumpClock, hj]
    simp only [hR, zero_mul, neg_zero, Real.exp_zero, one_mul, hA, Measure.restrict_univ, hz]
  · have hR' := lt_of_le_of_ne (R.rate_nonneg x) (Ne.symm hR)
    have hA : A = {w : Ω | R.rate x * s < w.2 0} := by
      ext w
      change ((s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0)) ↔ R.rate x * s < w.2 0
      rw [exponentialHold, ite_eq_right hR, WithTop.coe_lt_coe, lt_div_iff₀ hR', mul_comm]
    have hM := map_jumpClockMeasure_residual (mul_nonneg (R.rate_nonneg x) hs)
    have hMeas : Measurable (fun w : Ω => G 0 w x) :=
      (hGm x).comp (measurable_const.prodMk measurable_id)
    rw [← integral_map (measurable_residualJumpClock _).aemeasurable
      hMeas.aestronglyMeasurable, hA]
    change (∫ w, G 0 w x ∂(jumpClockMeasure.restrict
      {w : Ω | R.rate x * s < w.2 0}).map (residualJumpClock (R.rate x * s))) = _
    rw [show (jumpClockMeasure.restrict {w : Ω | R.rate x * s < w.2 0}).map
      (residualJumpClock (R.rate x * s)) = _ from hM,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

open Classical in
theorem integral_clockEndpointWeight_mul_restart
    (G : ℝ → Ω → Fin (n + 1) → ℝ)
    (hGm : ∀ x, Measurable (fun a : ℝ × Ω => G a.1 a.2 x))
    (D : ℝ) (hD : 0 ≤ D) (hGb : ∀ s w x, ‖G s w x‖ ≤ D)
    (hRes : ∀ (s : ℝ), 0 ≤ s → ∀ (w : Ω), (∀ j, 0 < w.2 j) → ∀ x : Fin (n + 1),
      (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) →
      G s w x = G 0 (residualJumpClock (R.rate x * s) w) x)
    (hAfter : ∀ (s : ℝ), 0 ≤ s → ∀ (w : Ω), (∀ j, 0 < w.2 j) → ∀ x : Fin (n + 1),
      exponentialHold (R.rate x) (w.2 0) ≤ (s : WithTop ℝ) →
      G s w x = G (s - w.2 0 / R.rate x)
        (fun j => w.1 (j + 1), fun j => w.2 (j + 1))
        (R.jumpChain.categoricalPath w.1 x 1))
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (x y : Fin (n + 1)) :
    (∫ w, R.clockEndpointWeight k s w x y * G s w x ∂jumpClockMeasure) =
      R.firstJumpApprox k s x y * (∫ w, G 0 w y ∂jumpClockMeasure) := by
  have hPos : ∀ᵐ w ∂jumpClockMeasure, ∀ j, 0 < w.2 j :=
    (ae_jumpClockMeasure_inputs (fun z => cumulativeMass (R.jumpChain.P z))).mono fun _ h => h.2
  induction k generalizing s x
  all_goals
    let A := {w : Ω | (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0)}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const
      ((measurable_exponentialHold _).comp ((measurable_pi_apply 0).comp measurable_snd))
    let d : ℝ := if x = y then 1 else 0
    let M := ∫ w, G 0 w y ∂jumpClockMeasure
    have hSurv : (∫ w, A.indicator (fun w => d * G s w x) w ∂jumpClockMeasure) =
        R.firstJumpApprox 0 s x y * M := by
      rw [integral_indicator hAm, integral_const_mul,
        R.integral_cut_survival G hGm hRes hs x]
      by_cases he : x = y
      · subst x
        simp [d, M, firstJumpApprox]
      · simp [d, he, firstJumpApprox]
  case zero =>
    rw [← hSurv]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      change (if w ∈ A then d else 0) * G s w x = A.indicator (fun w => d * G s w x) w
      by_cases hw : w ∈ A <;> simp [hw]
  case succ k ih =>
    let U := {e : ℝ | exponentialHold (R.rate x) e ≤ (s : WithTop ℝ)}
    have hUm : MeasurableSet U := measurableSet_le (measurable_exponentialHold _) measurable_const
    let F (a : ℝ × (Fin (n + 1) × Ω)) := if a.1 ∈ U then
      R.clockEndpointWeight k (s - a.1 / R.rate x) a.2.2 a.2.1 y *
        G (s - a.1 / R.rate x) a.2.2 a.2.1 else 0
    have hFcore : Measurable (fun a : Fin (n + 1) × (ℝ × Ω) =>
        R.clockEndpointWeight k a.2.1 a.2.2 a.1 y * G a.2.1 a.2.2 a.1) :=
      measurable_from_prod_countable_right fun z =>
        (R.measurable_clockEndpointWeight k z y).mul (hGm z)
    have hfHead : Measurable (fun a : ℝ × (Fin (n + 1) × Ω) => s - a.1 / R.rate x) :=
      measurable_const.sub (measurable_fst.div_const _)
    have hF : Measurable F :=
      (hFcore.comp (measurable_snd.fst.prodMk (hfHead.prodMk measurable_snd.snd))).ite
        (measurable_fst hUm) measurable_const
    have hFb (a : ℝ × (Fin (n + 1) × Ω)) : ‖F a‖ ≤ D := by
      by_cases ha : a.1 ∈ U
      · dsimp only [F]
        rw [ite_eq_left ha, norm_mul]
        exact (mul_le_mul
          (R.norm_clockEndpointWeight_le_one k _ _ _ _) (hGb _ _ _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · dsimp only [F]
        rw [ite_eq_right ha, norm_zero]
        exact hD
    let input (w : Ω) :=
      (w.2 0, (R.jumpChain.categoricalPath w.1 x 1,
        (fun j : ℕ => w.1 (j + 1), fun j : ℕ => w.2 (j + 1))))
    have hInput : Measurable input := by
      have hSk : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x) :=
        measurable_cdfSkeleton (fun z => cumulativeMass (R.jumpChain.P z)) x
      have hNext : Measurable (fun w : Ω => R.jumpChain.categoricalPath w.1 x 1) :=
        ((measurable_pi_apply 1).comp hSk).comp measurable_fst
      exact ((measurable_pi_apply 0).comp measurable_snd).prodMk
        (hNext.prodMk measurePreserving_jumpClockMeasure_headTail.measurable.snd)
    have hPoint : ∀ᵐ w ∂jumpClockMeasure, R.clockEndpointWeight (k + 1) s w x y * G s w x =
        A.indicator (fun p => d * G s p x) w + F (input w) := by
      filter_upwards [hPos] with w hw
      by_cases ha : w ∈ A
      · have hLt : (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) := ha
        have hNu : w.2 0 ∉ U := fun hu =>
          not_lt_of_ge (show exponentialHold (R.rate x) (w.2 0) ≤ (s : WithTop ℝ) from hu) hLt
        simp only [clockEndpointWeight, ite_eq_left hLt, Set.indicator_of_mem ha,
          F, input, ite_eq_right hNu, add_zero, d]
      · have hA' : ¬ (s : WithTop ℝ) < exponentialHold (R.rate x) (w.2 0) := ha
        have hu : w.2 0 ∈ U := le_of_not_gt hA'
        rw [Set.indicator_of_notMem ha, zero_add]
        rw [clockEndpointWeight, ite_eq_right hA', hAfter s hs w hw x hu]
        exact (ite_eq_left hu).symm
    have hFint : Integrable (fun w => F (input w)) jumpClockMeasure :=
      Integrable.of_bound (hF.comp hInput).aestronglyMeasurable D (ae_of_all _ fun _ => hFb _)
    have hGint : Integrable (A.indicator (fun w : Ω => d * G s w x)) jumpClockMeasure := by
      have hmeas : Measurable (fun w : Ω => G s w x) :=
        (hGm x).comp (measurable_const.prodMk measurable_id)
      exact ((Integrable.of_bound hmeas.aestronglyMeasurable D
        (ae_of_all _ fun w => hGb s w x)).const_mul d).indicator hAm
    rw [integral_congr_ae hPoint, integral_add hGint hFint, hSurv]
    have hInt :
        (∫ w, F (input w) ∂jumpClockMeasure) =
          ∫ e, ∑ z, R.jumpChain.P x z * (∫ w, F (e, (z, w)) ∂jumpClockMeasure) ∂expMeasure 1 :=
      R.jumpChain.integral_jumpClockMeasure_restart x F hF D hFb
    rw [hInt, R.firstJumpApprox_succ_eq_clock k hs]
    let J (e : ℝ) := ∑ z, R.jumpChain.P x z * R.firstJumpApprox k (s - e / R.rate x) z y
    have hInner (e : ℝ) :
        (∑ z, R.jumpChain.P x z * (∫ w, F (e, (z, w)) ∂jumpClockMeasure)) =
          U.indicator (fun v => J v * M) e := by
      by_cases he : e ∈ U
      · have hRate : R.rate x ≠ 0 := by
          intro h
          change exponentialHold (R.rate x) e ≤ (s : WithTop ℝ) at he
          simp [exponentialHold, h] at he
        have htime : 0 ≤ s - e / R.rate x := by
          have hh : exponentialHold (R.rate x) e ≤ (s : WithTop ℝ) := he
          rw [exponentialHold, ite_eq_right hRate, WithTop.coe_le_coe] at hh
          exact sub_nonneg.mpr hh
        simp only [F, ite_eq_left he, Set.indicator_of_mem he]
        simp_rw [ih htime]
        simp only [J, M, mul_assoc, sum_mul]
      · simp [F, he]
    simp_rw [hInner]
    rw [integral_indicator hUm, integral_mul_const]
    ring

end Rhone.MarkovChain.RateChain
