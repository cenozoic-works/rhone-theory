/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.StationaryPathLaw
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak closure of the selected Wright–Fisher martingale problem -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Polynomial Rhone.Probability
open scoped NNReal BoundedContinuousFunction Topology

private theorem continuous_wfSelectionMutationGenerator_polynomial
    (sigma a b : ℝ) (p : ℝ[X]) :
    Continuous (wfSelectionMutationGenerator sigma a b (fun x => p.eval x)) := by
  have hd : ContDiff ℝ 2 (fun x : ℝ => p.eval x) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 2
  have hd' : ContDiff ℝ 1 (deriv (fun x : ℝ => p.eval x)) :=
    (contDiff_succ_iff_deriv.mp hd).2.2
  have := hd'.continuous_deriv_one
  have := hd'.continuous
  unfold wfSelectionMutationGenerator wfGenerator
  fun_prop

theorem wrightFisherSelectionMutationInitialLaw_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {sigma a b : ℝ}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    {Ps : ι → ProbabilityMeasure C(ℝ≥0, ℝ)} {P : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hμ : Tendsto μs l (𝓝 μ)) (hP : Tendsto Ps l (𝓝 P))
    (hL : ∀ᶠ i in l, IsWrightFisherSelectionMutationInitialLaw sigma a b (μs i) (Ps i)) :
    IsWrightFisherSelectionMutationInitialLaw sigma a b μ P := by
  let Ω := C(ℝ≥0, ℝ)
  have hX0 : Continuous (fun w : Ω => w (0 : ℝ≥0)) := continuous_eval_const _
  have hMap : P.map (fun w => w (0 : ℝ≥0)) = μ := by
    have hLim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Ps P hP hX0
    have hEq : (fun i => (Ps i).map (fun w => w (0 : ℝ≥0))) =ᶠ[l] μs :=
      hL.mono fun i hi => Subtype.ext hi.2.1
    exact tendsto_nhds_unique hLim (hμ.congr' hEq.symm)
  let S : Set Ω := {w | ∀ t, w t ∈ Icc (0 : ℝ) 1}
  have hS : IsClosed S := by
    have hEq : S = ⋂ t : ℝ≥0, (fun w : Ω => w t) ⁻¹' Icc (0 : ℝ) 1 := by
      ext w
      simp [S]
    rw [hEq]
    exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)
  have hMass : (P : Measure Ω) S = 1 := by
    have hn : ∀ᶠ i in l, (Ps i : Measure Ω) S = 1 :=
      hL.mono fun i hi => by
        simpa only [measure_univ] using
          (ae_iff_measure_eq hS.measurableSet.nullMeasurableSet).mp hi.2.2.1
    have hPort := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hS
    rw [Filter.limsup_congr hn, Filter.limsup_const] at hPort
    exact le_antisymm prob_le_one hPort
  have hSupp : ∀ᵐ w ∂(P : Measure Ω), ∀ t, w t ∈ Icc (0 : ℝ) 1 :=
    (ae_iff_measure_eq hS.measurableSet.nullMeasurableSet).mpr (by
      simpa only [measure_univ] using hMass)
  refine ⟨inferInstance, ?_, hSupp, ?_⟩
  · exact congrArg (fun v : ProbabilityMeasure ℝ => (v : Measure ℝ)) hMap
  rintro f ⟨p, rfl⟩ s t hst k r hr H
  let V := wfSelectionMutationGenerator sigma a b (fun x : ℝ => p.eval x)
  let X (w : Ω) (u : ℝ) := clampUnit (w u.toNNReal)
  let F (w : Ω) :=
    ((p.eval (clampUnit (w t)) - p.eval (clampUnit (w s))) -
      ∫ u in (s : ℝ)..t, V (X w u)) * H (fun j => w (r j))
  have hV : Continuous V := continuous_wfSelectionMutationGenerator_polynomial sigma a b p
  have hX : Continuous (Function.uncurry X) := continuous_clampUnit.comp
    (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hI : Continuous (fun w : Ω => ∫ u in (s : ℝ)..t, V (X w u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun w u => V (X w u)) (hV.comp hX) (s : ℝ) (t : ℝ)
  have hF : Continuous F :=
    ((((p.continuous.comp continuous_clampUnit).comp (continuous_eval_const t)).sub
      ((p.continuous.comp continuous_clampUnit).comp (continuous_eval_const s))).sub hI).mul
        (H.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV.continuousOn (s := Icc (0 : ℝ) 1))
  let C := (A + A + B * |(t : ℝ) - s|) * ‖H‖
  have hC (w : Ω) : ‖F w‖ ≤ C := by
    have h1 : ‖∫ u in (s : ℝ)..t, V (X w u)‖ ≤ B * |(t : ℝ) - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hB _ (clampUnit_mem _)
    have h2 := (norm_sub_le (p.eval (clampUnit (w t))) (p.eval (clampUnit (w s)))).trans
      (add_le_add (hA _ (clampUnit_mem _)) (hA _ (clampUnit_mem _)))
    have h3 := (norm_sub_le _ (∫ u in (s : ℝ)..t, V (X w u))).trans (add_le_add h2 h1)
    dsimp only [F, C]
    rw [norm_mul]
    exact mul_le_mul h3 (H.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans h3)
  let G : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F, hF⟩ (2 * C) (fun w z => by
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    change ‖F w - F z‖ ≤ 2 * C
    exact (norm_sub_le _ _).trans (by linarith [hC w, hC z]))
  have hCongr {Q : Measure Ω} (hQ : ∀ᵐ w ∂Q, ∀ u, w u ∈ Icc (0 : ℝ) 1) :
      (∫ w, G w ∂Q) = ∫ w,
        (p.eval (w t) - p.eval (w s) - ∫ u in (s : ℝ)..t, V (w u.toNNReal)) *
          H (fun j => w (r j)) ∂Q := by
    apply integral_congr_ae
    filter_upwards [hQ] with w hw
    have hcut (u : ℝ≥0) : clampUnit (w u) = w u := clampUnit_of_mem (hw u)
    change F w = _
    simp only [F, X, hcut]
  have hZero : ∀ᶠ i in l, (∫ w, G w ∂(Ps i : Measure Ω)) = 0 := by
    filter_upwards [hL] with i hi
    exact (hCongr hi.2.2.1).trans (hi.2.2.2 _ ⟨p, rfl⟩ s t hst k r hr H)
  have hLim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) G
  have hLim0 : Tendsto (fun i => ∫ w, G w ∂(Ps i : Measure Ω)) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hZero.mono fun _ hi => hi.symm)
  exact (hCongr hSupp).symm.trans (tendsto_nhds_unique hLim hLim0)

end Rhone.Diffusion
