/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherDiffusionSelectionSign

/-! # Likelihood and estimation of genic selection with known mutation -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.Diffusion Rhone.Probability MeasureTheory
open scoped NNReal ENNReal

noncomputable def wfMutationAdjustedIncrement (a b : ℝ) (T : ℝ≥0) (w : C(ℝ≥0,ℝ)) : ℝ :=
  w T - w 0 - ∫ u in (0 : ℝ)..(T:ℝ),
    (a * (1-w u.toNNReal) - b*w u.toNNReal)/2

theorem wfSelectionMutation_stopped_likelihood {s r a b : ℝ} {μ : Measure ℝ}
    {P Q : Measure C(ℝ≥0,ℝ)} (hP : IsWrightFisherSelectionMutationInitialLaw s a b μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw r a b μ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (T : ℝ≥0) :
    Q.map (stopContinuousPath T) = (P.withDensity (fun w => ENNReal.ofReal <| Real.exp
      ((r-s)*wfMutationAdjustedIncrement a b T w - (r^2-s^2)/2*wfObservedHeterozygosity T w))).map
        (stopContinuousPath T) := by
  have hQr : IsWrightFisherSelectionMutationInitialLaw (s+(r-s)) a b μ Q := by simpa using hQ
  rw [wfSelection_transition_stopped hP hQr ha hb T]
  apply congrArg (Measure.map _)
  apply withDensity_congr_ae
  filter_upwards with w
  let m (u : ℝ) := (a*(1-w u.toNNReal)-b*w u.toNNReal)/2
  let v (u : ℝ) := w u.toNNReal*(1-w u.toNNReal)
  have hpot (u : ℝ) : wfGroundTransitionPotential s (r-s) a b (w u.toNNReal) =
      (r-s)*m u + (r^2-s^2)/2*v u := by
    unfold wfGroundTransitionPotential wfSelectionGroundPotential m v
    ring
  have hw : Continuous (fun u : ℝ => w u.toNNReal) := w.continuous.comp continuous_real_toNNReal
  have hm : Continuous m := by unfold m; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  simp only [hpot,intervalIntegral.integral_add ((hm.const_mul _).intervalIntegrable _ _)
    ((hv.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  change (r-s)*(w T-w 0)-((r-s)*(∫ u in (0:ℝ)..(T:ℝ),m u) +
    (r^2-s^2)/2*(∫ u in (0:ℝ)..(T:ℝ),v u)) =
    (r-s)*(w T-w 0-(∫ u in (0:ℝ)..(T:ℝ),m u))-(r^2-s^2)/2*(∫ u in (0:ℝ)..(T:ℝ),v u)
  ring

theorem wfSelection_logLikelihood_gap (D H s : ℝ) (hH : 0 < H) :
    (D/H*D-(D/H)^2/2*H) - (s*D-s^2/2*H) = H/2*(s-D/H)^2 := by
  field_simp
  ring

theorem wfSelection_logLikelihood_maximum (D H : ℝ) (hH : 0 < H) (s : ℝ) :
    s*D-s^2/2*H ≤ D/H*D-(D/H)^2/2*H ∧
      (s*D-s^2/2*H = D/H*D-(D/H)^2/2*H ↔ s = D/H) := by
  have h := wfSelection_logLikelihood_gap D H s hH
  refine ⟨by nlinarith [sq_nonneg (s-D/H)], ?_⟩
  constructor
  · intro he
    rw [he, sub_self] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity)))
  · rintro rfl
    rfl

theorem wfObservedHeterozygosity_pos (T : ℝ≥0) (hT : 0<T) (w : C(ℝ≥0,ℝ))
    (hw : ∀ u, w u ∈ Set.Icc (0:ℝ) 1) (h0 : w 0 ∈ Set.Ioo (0:ℝ) 1) :
    0 < wfObservedHeterozygosity T w := by
  let V (u : ℝ) := w u.toNNReal*(1-w u.toNNReal)
  have hW := w.continuous.comp continuous_real_toNNReal
  have hV : Continuous V := hW.mul (continuous_const.sub hW)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ : ℝ => (0:ℝ)) (g := V) (show (0:ℝ)<T from hT) continuousOn_const hV.continuousOn
    (fun u _ => mul_nonneg (hw _).1 (sub_nonneg.mpr (hw _).2))
    ⟨0,⟨le_rfl,T.property⟩,by simpa [V] using mul_pos h0.1 (sub_pos.mpr h0.2)⟩
  simpa only [wfObservedHeterozygosity,V,intervalIntegral.integral_zero] using h

theorem wfSelection_unique_path_estimate {s a b x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s a b x P) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (T : ℝ≥0) (hT : 0<T) :
    ∀ᵐ w ∂P, let D := wfMutationAdjustedIncrement a b T w
             let H := wfObservedHeterozygosity T w
             ∀ r, r*D-r^2/2*H ≤ D/H*D-(D/H)^2/2*H ∧
               (r*D-r^2/2*H = D/H*D-(D/H)^2/2*H ↔ r=D/H) := by
  filter_upwards [hP.mem,hP.start] with w hw h0
  exact wfSelection_logLikelihood_maximum _ _ (wfObservedHeterozygosity_pos T hT w hw (h0.symm ▸ hx))

end Rhone.Statistics
