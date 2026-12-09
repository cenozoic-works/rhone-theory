/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Bounded-continuous terminal tests from actual L2 concentration. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

theorem integral_boundedContinuous_tendsto_of_L2_concentration
    (A Ω : Type*) [MeasurableSpace Ω] (l : Filter A)
    (mu : A → Measure Ω) (Y : A → Ω → ℝ) (b : ℝ)
    (hRegular : ∀ᶠ a in l, IsProbabilityMeasure (mu a) ∧
      AEStronglyMeasurable (Y a) (mu a) ∧
        Integrable (fun w => (Y a w - b) ^ 2) (mu a))
    (hL2 : Filter.Tendsto (fun a => ∫ w, (Y a w - b) ^ 2 ∂mu a) l (nhds (0 : ℝ))) :
    ∀ f : ℝ →ᵇ ℝ,
      Filter.Tendsto (fun a => ∫ w, f (Y a w) ∂mu a) l (nhds (f b)) := by
  intro f
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨delta,hdelta,hclose⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt f b from f.continuous.continuousAt) (eps/2) (half_pos heps)
  let K : ℝ := 2*‖f‖/delta^2
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (sq_nonneg _)
  have hPoint (x : ℝ) : |f x-f b| ≤ eps/2+K*(x-b)^2 := by
    by_cases hx : |x-b| < delta
    · have h := hclose (by simpa only [Real.dist_eq] using hx)
      have hk : 0 ≤ K*(x-b)^2 := mul_nonneg hK (sq_nonneg _)
      rw [Real.dist_eq] at h
      linarith
    · have hd : delta ≤ |x-b| := le_of_not_gt hx
      have hs : delta^2 ≤ (x-b)^2 := by nlinarith [sq_abs (x-b)]
      have heq : K*delta^2 = 2*‖f‖ := by dsimp only [K]; field_simp [hdelta.ne']
      have hm := mul_le_mul_of_nonneg_left hs hK
      have hb : |f x-f b| ≤ 2*‖f‖ := by simpa only [Real.dist_eq] using f.dist_le_two_norm x b
      linarith [half_pos heps]
  have hLimit : Tendsto
      (fun a => eps/2+K*(∫ w, (Y a w-b)^2 ∂mu a)) l (nhds (eps/2)) := by
    simpa only [mul_zero,add_zero] using (hL2.const_mul K).const_add (eps/2)
  have hSmall : ∀ᶠ a in l, eps/2+K*(∫ w, (Y a w-b)^2 ∂mu a) < eps :=
    hLimit.eventually (gt_mem_nhds (half_lt_self heps))
  filter_upwards [hRegular,hSmall] with a ha hsmall
  let : IsProbabilityMeasure (mu a) := ha.1
  have hfInt : Integrable (fun w => f (Y a w)) (mu a) := by
    exact Integrable.of_bound (f.continuous.comp_aestronglyMeasurable ha.2.1) ‖f‖
      (Eventually.of_forall fun w => f.norm_coe_le_norm (Y a w))
  have hDiffInt := hfInt.sub (integrable_const (f b))
  have hDomInt : Integrable (fun w => eps/2+K*(Y a w-b)^2) (mu a) :=
    (integrable_const _).add (ha.2.2.const_mul K)
  have hMono := integral_mono_ae hDiffInt.abs hDomInt
    (Eventually.of_forall fun w => hPoint (Y a w))
  rw [integral_add (integrable_const _) (ha.2.2.const_mul K),integral_const_mul] at hMono
  simp only [integral_const,probReal_univ,one_smul] at hMono
  have hEq : (∫ w, f (Y a w) ∂mu a)-f b = ∫ w, (f (Y a w)-f b) ∂mu a := by
    rw [integral_sub hfInt (integrable_const _)]
    simp
  rw [Real.dist_eq,hEq]
  exact (abs_integral_le_integral_abs.trans hMono).trans_lt hsmall

end Rhone.Diffusion
