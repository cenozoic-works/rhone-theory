/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockObservationRestart

/-! # Finite-dimensional semigroup laws of the common marked jump clock -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

theorem integral_clockOccupation_mul_prod {m : ℕ} (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j)
    (z : Fin m → Fin (n + 1)) {s : ℝ} (hs : 0 ≤ s) (x y : Fin (n + 1)) :
    (∫ w, R.clockOccupation s w x y * ∏ j, R.clockOccupation (s + v j) w x (z j)
        ∂jumpClockMeasure) =
      R.semigroup s x y * (∫ w, ∏ j, R.clockOccupation (v j) w y (z j) ∂jumpClockMeasure) := by
  let G (a : ℝ) (w : Ω) (q : Fin (n + 1)) :=
    ∏ j, R.clockOccupation (a + v j) w q (z j)
  have hGm (q : Fin (n + 1)) : Measurable (fun a : ℝ × Ω => G a.1 a.2 q) :=
    Finset.measurable_prod _ fun j _ =>
      (R.measurable_clockOccupation q (z j)).comp
        ((measurable_fst.add_const (v j)).prodMk measurable_snd)
  have hGb (a : ℝ) (w : Ω) (q : Fin (n + 1)) : ‖G a w q‖ ≤ 1 := by
    simp only [G, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => R.norm_clockOccupation_le_one _ _ _ _)
  have hR (a : ℝ) (ha : 0 ≤ a) (w : Ω) (he : ∀ j, 0 < w.2 j) (q : Fin (n + 1))
      (hwait : (a : WithTop ℝ) < exponentialHold (R.rate q) (w.2 0)) :
      G a w q = G 0 (residualJumpClock (R.rate q * a) w) q := by
    simp only [G, zero_add]
    exact prod_congr rfl fun j _ =>
      R.clockOccupation_add_residual ha (hv j) w he q (z j) hwait
  have hA (a : ℝ) (ha : 0 ≤ a) (w : Ω) (he : ∀ j, 0 < w.2 j) (q : Fin (n + 1))
      (hwait : exponentialHold (R.rate q) (w.2 0) ≤ (a : WithTop ℝ)) :
      G a w q = G (a - w.2 0 / R.rate q)
        (fun j => w.1 (j + 1), fun j => w.2 (j + 1))
        (R.jumpChain.categoricalPath w.1 q 1) := by
    exact prod_congr rfl fun j _ =>
      R.clockOccupation_add_afterJump ha (hv j) w he q (z j) hwait
  have hStep (k : ℕ) := R.integral_clockEndpointWeight_mul_restart G hGm 1 zero_le_one hGb
    hR hA k hs x y
  have hlim : Tendsto
      (fun k => ∫ w, R.clockEndpointWeight k s w x y * G s w x ∂jumpClockMeasure)
      atTop (𝓝 (∫ w, R.clockOccupation s w x y * G s w x ∂jumpClockMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (((R.measurable_clockEndpointWeight k x y).mul (hGm x)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun w => ?_
      rw [norm_mul]
      exact (mul_le_mul (R.norm_clockEndpointWeight_le_one _ _ _ _ _) (hGb _ _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [ae_jumpClockMeasure_inputs (fun z => cumulativeMass (R.jumpChain.P z))]
        with w hw
      refine tendsto_const_nhds.congr' ?_
      exact (R.eventually_clockEndpointWeight_eq_clockOccupation hs w hw.2 x y).mono
        fun _ hk => congrArg (fun p => p * G s w x) hk.symm
  simp_rw [hStep] at hlim
  have hlim' := (R.tendsto_firstJumpApprox hs x y).mul_const
    (∫ w, G 0 w y ∂jumpClockMeasure)
  simpa only [G, zero_add] using tendsto_nhds_unique hlim hlim'

theorem integral_clockOccupation_fin_succ {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv₀ : 0 ≤ v 0) (hv : Monotone v) (z : Fin (m + 1) → Fin (n + 1)) (x : Fin (n + 1)) :
    (∫ w, ∏ j, R.clockOccupation (v j) w x (z j) ∂jumpClockMeasure) =
      R.semigroup (v 0) x (z 0) *
        (∫ w, ∏ j : Fin m, R.clockOccupation (v j.succ - v 0) w (z 0) (z j.succ)
          ∂jumpClockMeasure) := by
  simp_rw [Fin.prod_univ_succ]
  have hz (j : Fin m) : 0 ≤ v j.succ - v 0 := sub_nonneg.mpr (hv (Fin.zero_le _))
  simpa only [add_sub_cancel] using
    R.integral_clockOccupation_mul_prod (fun j : Fin m => v j.succ - v 0) hz
      (fun j => z j.succ) hv₀ x (z 0)

theorem integral_clockOccupation_prod_eq_transitions {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv₀ : 0 ≤ v 0) (hv : Monotone v) (z : Fin (m + 1) → Fin (n + 1)) (x : Fin (n + 1)) :
    (∫ w, ∏ j, R.clockOccupation (v j) w x (z j) ∂jumpClockMeasure) =
      R.semigroup (v 0) x (z 0) *
        ∏ j : Fin m, R.semigroup (v j.succ - v j.castSucc) (z j.castSucc) (z j.succ) := by
  induction m generalizing x with
  | zero => simpa using R.integral_clockOccupation hv₀ x (z 0)
  | succ m ih =>
    rw [R.integral_clockOccupation_fin_succ v hv₀ hv z x]
    let v' (j : Fin (m + 1)) := v j.succ - v 0
    let z' (j : Fin (m + 1)) := z j.succ
    have hv₀' : 0 ≤ v' 0 := sub_nonneg.mpr (hv (Fin.zero_le _))
    have hv' : Monotone v' := fun _ _ hj => sub_le_sub_right (hv (Fin.succ_le_succ_iff.mpr hj)) _
    have h := ih v' hv₀' hv' z' (z 0)
    change R.semigroup (v 0) x (z 0) *
      (∫ w, ∏ j, R.clockOccupation (v' j) w (z 0) (z' j) ∂jumpClockMeasure) = _
    rw [h, Fin.prod_univ_succ]
    congr 2
    apply prod_congr rfl
    intro j _
    have hdiff :
        v' j.succ - v' j.castSucc = v j.succ.succ - v j.succ.castSucc := by
      simp only [v', Fin.succ_castSucc]
      ring
    rw [hdiff]
    simp only [z', Fin.succ_castSucc]

theorem jumpClockMeasure_real_arrival_cylinder {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv₀ : 0 ≤ v 0) (hv : Monotone v) (z : Fin (m + 1) → Fin (n + 1)) (x : Fin (n + 1)) :
    jumpClockMeasure.real {w | ∀ j, ∃ k : ℕ,
      clockArrival (R.jumpHold w.1 w.2 x) k ≤ (v j : WithTop ℝ) ∧
        (v j : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (k + 1) ∧
        R.jumpChain.categoricalPath w.1 x k = z j} =
      R.semigroup (v 0) x (z 0) *
        ∏ j : Fin m, R.semigroup (v j.succ - v j.castSucc) (z j.castSucc) (z j.succ) := by
  classical
  let A := {w : Ω | ∀ j, R.clockOccupation (v j) w x (z j) = 1}
  have hA : MeasurableSet A := by
    dsimp only [A]
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact ((R.measurable_clockOccupation x (z j)).comp
      (measurable_const.prodMk measurable_id)) (measurableSet_singleton _)
  have hSet : A = {w : Ω | ∀ j, ∃ k : ℕ,
      clockArrival (R.jumpHold w.1 w.2 x) k ≤ (v j : WithTop ℝ) ∧
        (v j : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) (k + 1) ∧
        R.jumpChain.categoricalPath w.1 x k = z j} := by
    ext w
    simp [A, clockOccupation]
  have hProd (w : Ω) : (∏ j, R.clockOccupation (v j) w x (z j)) =
      A.indicator (fun _ => (1 : ℝ)) w := by
    by_cases h : w ∈ A
    · rw [Set.indicator_of_mem h]
      exact prod_eq_one (fun j _ => h j)
    · rw [Set.indicator_of_notMem h]
      have hN : ¬∀ j, R.clockOccupation (v j) w x (z j) = 1 := h
      push Not at hN
      obtain ⟨j, hj⟩ := hN
      have hzero : R.clockOccupation (v j) w x (z j) = 0 := by
        unfold clockOccupation at hj ⊢
        split_ifs at hj ⊢ <;> simp_all
      exact prod_eq_zero (mem_univ j) hzero
  have h := R.integral_clockOccupation_prod_eq_transitions v hv₀ hv z x
  simp_rw [hProd] at h
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, hSet] at h
  exact h

end Rhone.MarkovChain.RateChain
