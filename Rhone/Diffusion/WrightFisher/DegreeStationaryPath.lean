/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeInvariant
public import Rhone.Diffusion.WrightFisher.BirthDeathGlobalPath
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Data.Fin.Rev

/-! # The stationary reversible compact degree path law -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Rhone.MarkovChain External.RandomTrees.Skorokhod
open scoped ENNReal NNReal

variable (b : ℝ) (hb : 0 < b)

local notation "p" => wfDegreeInvariantMass b
local notation "P" => wfUnboundedTransition b 0 hb.le le_rfl

theorem wfDegreeInvariantMass_path_detailedBalance {r : ℕ} (v : Fin r → ℝ)
    (hv : ∀ i, 0 ≤ v i) (z : Fin (r + 1) → ℕ) :
    p (z 0) * (∏ i : Fin r, P (v i) (z i.castSucc) (z i.succ)) =
      p (z (Fin.last r)) * (∏ i : Fin r, P (v i) (z i.succ) (z i.castSucc)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    rw [← mul_assoc, wfUnboundedTransition_noMutation_detailedBalance b hb _ _ (hv 0)]
    have h := ih (fun i => v i.succ) (fun i => hv i.succ) (fun i => z i.succ)
    simp only [Fin.succ_last] at h
    rw [mul_comm (p (z (0 : Fin (r + 1)).succ)), mul_assoc, h]
    ring

theorem wfDualSkeleton_noMutation_pos (x : ℕ) (hx : 0 < x)
    (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) (j : ℕ) :
    0 < wfDualSkeleton b 0 x u j := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [wfDualSkeleton, wfDualNext, ite_eq_right ih.ne']
    split
    next h =>
      by_contra! hh
      have hOne : wfDualSkeleton b 0 x u j = 1 := by omega
      rw [hOne] at h
      have hz : wfDualDeathRate 0 1 = 0 := by norm_num [wfDualDeathRate, wfMomentRate]
      rw [hz, zero_div] at h
      exact (not_lt_of_ge (hu j)) h
    next => exact Nat.succ_pos _

theorem ae_wfDualTrajectory_noMutation_pos (x : ℕ) (hx : 0 < x) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : ℝ≥0, 0 < wfDualTrajectory b 0 hb le_rfl x w t := by
  filter_upwards [ae_wfDualClock_inputs, ae_wfDualTrajectory_rawObservation b 0 hb le_rfl x]
    with w hw h t
  obtain ⟨j, _, _, he⟩ := h t
  exact he ▸ wfDualSkeleton_noMutation_pos b x hx w.1 (fun j => (hw.1 j).1) j

section Path

variable {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T ℕ)] [BorelSpace (D T ℕ)]

noncomputable def wfDegreeStationaryCompactLaw : ProbabilityMeasure (D T ℕ) :=
  ⟨Measure.sum fun n => ENNReal.ofReal (p n) •
    (wfDualCompactPathLaw b 0 hb le_rfl n hT : Measure (D T ℕ)), by
      constructor
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      have h := hasSum_wfDegreeInvariantMass b hb
      rw [← ENNReal.ofReal_tsum_of_nonneg (wfDegreeInvariantMass_nonneg b hb) h.summable,
        h.tsum_eq, ENNReal.ofReal_one]⟩

theorem wfDegreeStationaryCompactLaw_real_apply {E : Set (D T ℕ)} (hE : MeasurableSet E) :
    (wfDegreeStationaryCompactLaw b hb hT : Measure (D T ℕ)).real E =
      ∑' n, p n * (wfDualCompactPathLaw b 0 hb le_rfl n hT : Measure (D T ℕ)).real E := by
  unfold Measure.real
  change (Measure.sum _ E).toReal = _
  rw [Measure.sum_apply _ hE, ENNReal.tsum_toReal_eq (fun n => ?_)]
  · simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (wfDegreeInvariantMass_nonneg b hb _)]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem wfDegreeStationaryCompactLaw_real_cylinder {r : ℕ}
    (v : Fin (r + 1) → Set.Icc (0 : ℝ) T) (hv : Monotone v) (z : Fin (r + 1) → ℕ) :
    (wfDegreeStationaryCompactLaw b hb hT : Measure (D T ℕ)).real {f | ∀ i, f (v i) = z i} =
      p (z 0) * (∏ i : Fin r, P ((v i.succ).val - (v i.castSucc).val)
        (z i.castSucc) (z i.succ)) := by
  have hE : MeasurableSet {f : D T ℕ | ∀ i, f (v i) = z i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_skorokhod_eval_discrete (v i)) measurable_const
  rw [wfDegreeStationaryCompactLaw_real_apply b hb hT hE]
  simp_rw [wfDualCompactPathLaw_real_cylinder b 0 hb le_rfl _ hT v hv z, ← mul_assoc]
  rw [tsum_mul_right, (hasSum_wfDegreeInvariantMass_transition b hb (z 0) (v 0).property.1).tsum_eq]

theorem wfDegreeStationaryCompactLaw_real_cylinder_backward {r : ℕ}
    (v : Fin (r + 1) → Set.Icc (0 : ℝ) T) (hv : Monotone v) (z : Fin (r + 1) → ℕ) :
    (wfDegreeStationaryCompactLaw b hb hT : Measure (D T ℕ)).real {f | ∀ i, f (v i) = z i} =
      p (z (Fin.last r)) * (∏ i : Fin r, P ((v i.succ).val - (v i.castSucc).val)
        (z i.succ) (z i.castSucc)) := by
  rw [wfDegreeStationaryCompactLaw_real_cylinder b hb hT v hv z]
  exact wfDegreeInvariantMass_path_detailedBalance b hb _ (fun i =>
    sub_nonneg.mpr (hv (Fin.castSucc_le_succ i))) z

noncomputable def wfDegreeReflectTime {T : ℝ} (u : Set.Icc (0 : ℝ) T) : Set.Icc (0 : ℝ) T :=
  ⟨T - u.val, sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩

theorem wfDegreeStationaryCompactLaw_real_cylinder_timeReversal {r : ℕ}
    (v : Fin (r + 1) → Set.Icc (0 : ℝ) T) (hv : Monotone v) (z : Fin (r + 1) → ℕ) :
    (wfDegreeStationaryCompactLaw b hb hT : Measure (D T ℕ)).real {f | ∀ i, f (v i) = z i} =
      (wfDegreeStationaryCompactLaw b hb hT : Measure (D T ℕ)).real
        {f | ∀ i : Fin (r + 1), f (wfDegreeReflectTime (v i.rev)) = z i.rev} := by
  let v' (i : Fin (r + 1)) := wfDegreeReflectTime (v i.rev)
  have hv' : Monotone v' := by
    intro i j hij
    change T - (v i.rev).val ≤ T - (v j.rev).val
    have h : (v j.rev).val ≤ (v i.rev).val := hv (Fin.rev_le_rev.mpr hij)
    exact sub_le_sub_left h T
  change _ = (wfDegreeStationaryCompactLaw b hb hT : Measure (D T ℕ)).real
    {f | ∀ i, f (v' i) = z i.rev}
  rw [wfDegreeStationaryCompactLaw_real_cylinder_backward b hb hT v hv z,
    wfDegreeStationaryCompactLaw_real_cylinder b hb hT v' hv', Fin.rev_zero]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply, v', wfDegreeReflectTime, Fin.rev_succ, Fin.rev_castSucc,
    Fin.rev_rev]
  congr 1
  ring

end Path

end Rhone.Diffusion
