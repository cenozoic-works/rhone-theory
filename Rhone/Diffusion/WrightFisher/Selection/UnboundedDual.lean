/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.CapMoment
public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualSemigroup

/-! # The selected diffusion moment dual with no degree cap -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.Probability
open scoped NNReal

theorem wfSelected_histMoment_unboundedExpectation
    {b a d x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a d x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (s : ℝ≥0) (hS : ∀ u ∈ S, u ≤ s)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wfHistMoment P S e n ((s : ℝ) + t) =
      wfUnboundedExpectation b a d hb ha hd (fun j => wfHistMoment P S e j s) n t := by
  let _ := hP.isProbabilityMeasure
  exact tendsto_nhds_unique (wfSelected_histMoment_tendsto_cap hb ha hd hP S e s hS n ht)
    (tendsto_wfCapExpectation b a d hb ha hd _ zero_le_one
      (fun j => abs_wfHistMoment_le_one P S e j _) n ht)

theorem wfSelected_histMoment_unboundedDual
    {b a x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a 0 x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (s : ℝ≥0) (hS : ∀ u ∈ S, u ≤ s)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    wfHistMoment P S e n ((s : ℝ) + t) =
      ∑' m, wfUnboundedTransition b a hb ha t n m * wfHistMoment P S e m s := by
  let _ := hP.isProbabilityMeasure
  rw [wfSelected_histMoment_unboundedExpectation hb ha le_rfl hP S e s hS n ht]
  exact (hasSum_wfUnboundedTransition_mul b a hb ha _ zero_le_one
    (fun j => abs_wfHistMoment_le_one P S e j _) n ht).tsum_eq.symm

theorem integral_pow_eq_wfSelected_unboundedDual
    {b a x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a 0 x P)
    (n : ℕ) (t : ℝ≥0) :
    (∫ w, w t ^ n ∂P) = ∑' m, wfUnboundedTransition b a hb ha t n m * x ^ m := by
  let _ := hP.isProbabilityMeasure
  have h := wfSelected_histMoment_unboundedDual hb ha hP ∅ (fun _ => 0) 0
    (by simp) n t.property
  have hStart (m : ℕ) : wfHistMoment P ∅ (fun _ => 0) m 0 = x ^ m := by
    simp only [wfHistMoment, Finset.prod_empty, mul_one, Real.toNNReal_zero]
    exact integral_eq_const (hP.start.mono fun w hw => by
      rw [hw, clampUnit_of_mem hP.start_mem])
  have hEnd : wfHistMoment P ∅ (fun _ => 0) n (↑(0 : ℝ≥0) + ↑t) = ∫ w, w t ^ n ∂P := by
    simp only [NNReal.coe_zero, zero_add, wfHistMoment, Real.toNNReal_coe,
      Finset.prod_empty, mul_one]
    exact integral_congr_ae (hP.mem.mono fun w hw => by
      change clampUnit (w t) ^ n = w t ^ n
      rw [clampUnit_of_mem (hw t)])
  refine hEnd.symm.trans (h.trans ?_)
  apply tsum_congr
  intro m
  exact congrArg (fun z => wfUnboundedTransition b a hb ha t n m * z) (hStart m)

end Rhone.Diffusion
