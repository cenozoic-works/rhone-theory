/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualApproximation
public import Rhone.Diffusion.WrightFisher.Selection.MutationMoments

/-! # Selected Wright–Fisher moments as limits of finite duals -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Topology Rhone.Probability
open scoped NNReal

theorem abs_wfHistMoment_le_one (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P]
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (n : ℕ) (u : ℝ) :
    |wfHistMoment P S e n u| ≤ 1 := by
  rw [wfHistMoment, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun w => clampUnit (w u.toNNReal) ^ n * ∏ t ∈ S, clampUnit (w t) ^ e t)
    (C := 1) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      have h₁ : |clampUnit (w u.toNNReal) ^ n| ≤ 1 := by
        simpa using abs_prod_clampUnit_pow_le {()} (fun _ => w u.toNNReal) (fun _ => n)
      have h₂ := abs_prod_clampUnit_pow_le S (fun t => w t) e
      exact (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  simpa using h

theorem wfSelected_histMoment_cap_approximation
    {b a d x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a d x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (s : ℝ≥0) (hS : ∀ u ∈ S, u ≤ s)
    (K : ℕ) (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |wfHistMoment P S e n.val ((s : ℝ) + t) -
      wfCapExpectation b a d hb ha hd K (fun j => wfHistMoment P S e j s) n.val t| ≤
      b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  let _ := hP.isProbabilityMeasure
  let f (j : ℕ) (u : ℝ) := wfHistMoment P S e j ((s : ℝ) + u)
  have hf (j : ℕ) : Continuous (f j) :=
    (continuous_wfHistMoment P S e j).comp (continuous_const.add continuous_id)
  have hbnd (j : ℕ) (u : ℝ) (_ : 0 ≤ u) : |f j u| ≤ 1 := abs_wfHistMoment_le_one P S e j _
  have hD (j : ℕ) (_ : j ≤ K) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (f j) ((wfMomentRate j + (j : ℝ) * a / 2) *
        (f (j - 1) u - f j u) + b * (j : ℝ) * (f (j + 1) u - f j u) -
        (j : ℝ) * d / 2 * f j u) (Ici u) u := by
    let H (v : ℝ) := (wfMomentRate j + (j : ℝ) * a / 2) *
        (wfHistMoment P S e (j - 1) v - wfHistMoment P S e j v) +
        b * (j : ℝ) * (wfHistMoment P S e (j + 1) v - wfHistMoment P S e j v) -
        (j : ℝ) * d / 2 * wfHistMoment P S e j v
    have hH : Continuous H :=
      ((continuous_const.mul ((continuous_wfHistMoment P S e _).sub
        (continuous_wfHistMoment P S e _))).add
        (continuous_const.mul ((continuous_wfHistMoment P S e _).sub
          (continuous_wfHistMoment P S e _)))).sub
        (continuous_const.mul (continuous_wfHistMoment P S e _))
    have hF (v : ℝ) (hv : 0 ≤ v) :
        f j v = wfHistMoment P S e j s + ∫ z in (s : ℝ)..((s : ℝ) + v), H z := by
      have he := wfHistMoment_integral_eq_selectionMutation hP S e hS j
        (show (s : ℝ) ≤ (s : ℝ) + v by linarith)
      simpa only [f, H, neg_neg] using he
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hH.intervalIntegrable (s : ℝ) ((s : ℝ) + u))
      hH.aestronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
    have hDeriv := (hI.const_add (wfHistMoment P S e j s)).comp u
      ((hasDerivAt_const u (s : ℝ)).add (hasDerivAt_id u))
    have hDeriv' : HasDerivAt (fun v => wfHistMoment P S e j s +
        ∫ z in (s : ℝ)..((s : ℝ) + v), H z) (H ((s : ℝ) + u)) u := by
      simpa only [Function.comp_def, id_eq, zero_add, mul_one] using hDeriv
    exact hDeriv'.hasDerivWithinAt.congr (fun v hv => hF v (hu.trans hv)) (hF u hu)
  have h := wfMomentSystem_cap_approximation b a d hb ha hd f hf 1 hbnd K hD n ht
  simpa only [f, add_zero, one_mul] using h

theorem wfSelected_histMoment_tendsto_cap
    {b a d x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a d x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (s : ℝ≥0) (hS : ∀ u ∈ S, u ≤ s)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => wfCapExpectation b a d hb ha hd K
      (fun j => wfHistMoment P S e j s) n t) atTop
      (𝓝 (wfHistMoment P S e n ((s : ℝ) + t))) := by
  let C : ℝ := b * t * Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n
  have hlim : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop n, hlim.eventually_lt_const hε] with K hK hErr
  rw [Real.dist_eq, abs_sub_comm]
  have h := wfSelected_histMoment_cap_approximation hb ha hd hP S e s hS K ⟨n, by omega⟩ ht
  refine h.trans_lt ?_
  convert hErr using 1
  dsimp only [C]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

end Rhone.Diffusion
