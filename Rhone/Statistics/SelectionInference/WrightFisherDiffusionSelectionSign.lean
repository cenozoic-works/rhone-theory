/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.CoherentWindowLaw
public import Rhone.Diffusion.WrightFisher.ArbitraryInitialLaw
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # The likelihood of a genic selection coefficient from an observed diffusion path -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.Diffusion Rhone.Probability MeasureTheory
open scoped NNReal ENNReal

theorem wfSelection_transition_stopped {s d a b : ℝ} {μ : Measure ℝ}
    {P Q : Measure C(ℝ≥0,ℝ)} (hP : IsWrightFisherSelectionMutationInitialLaw s a b μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw (s+d) a b μ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (T : ℝ≥0) :
    Q.map (stopContinuousPath T) =
      (P.withDensity (fun w => ENNReal.ofReal (wfGroundTransitionWeight s d a b T w))).map
        (stopContinuousPath T) :=
  (coherent_window_laws_stopped_eq ha hb (hP.groundTransition_windowLaw d ha hb)
    hQ.windowLaw (fun {_ _} hst => hP.groundTransition_stopped_projective d ha hb _ _ hst)
    (fun {_ _} _ => rfl) T).symm

noncomputable def wfObservedHeterozygosity (T : ℝ≥0) (w : C(ℝ≥0,ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..(T:ℝ), w u.toNNReal * (1-w u.toNNReal)

theorem wfGenic_path_likelihood {s r x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) (T : ℝ≥0) :
    Q.map (stopContinuousPath T) = (P.withDensity (fun w =>
      ENNReal.ofReal (Real.exp ((r-s)*(w T-x)-(r^2-s^2)/2*wfObservedHeterozygosity T w)))).map
        (stopContinuousPath T) := by
  have hQr : IsWrightFisherSelectionMutationInitialLaw (s+(r-s)) 0 0 (Measure.dirac x) Q := by
    simpa using hQ.toInitialLaw
  rw [wfSelection_transition_stopped hP.toInitialLaw hQr (le_refl _) (le_refl _) T]
  apply congrArg (Measure.map _)
  apply withDensity_congr_ae
  filter_upwards [hP.start] with w hw
  have hpot (z : ℝ) : wfGroundTransitionPotential s (r-s) 0 0 z =
      (r^2-s^2)/2*(z*(1-z)) := by
    unfold wfGroundTransitionPotential wfSelectionGroundPotential
    ring
  simp only [wfGroundTransitionWeight,hpot,intervalIntegral.integral_const_mul,hw,
    wfObservedHeterozygosity]

theorem wfGenic_opposite_sign_stopped {σ x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x Q) (T : ℝ≥0) :
    Q.map (stopContinuousPath T) = (P.withDensity (fun w =>
      ENNReal.ofReal (Real.exp (2*σ*(w T-x))))).map (stopContinuousPath T) := by
  simpa only [neg_sq,sub_self,zero_div,zero_mul,sub_zero,sub_neg_eq_add,← two_mul] using
    wfGenic_path_likelihood hP hQ T

open ProbabilityTheory

private theorem map_density_of_output {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (X : A → B) (hX : Measurable X) (g : B → ℝ≥0∞) (hg : Measurable g) :
    (P.withDensity (fun w => g (X w))).map X = (P.map X).withDensity g := by
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  rw [lintegral_map hf hX,lintegral_withDensity_eq_lintegral_mul P
      (show Measurable (fun w => g (X w)) from hg.comp hX)
      (show Measurable (fun w => f (X w)) from hf.comp hX),
      lintegral_withDensity_eq_lintegral_mul _ hg hf,lintegral_map (hg.mul hf) hX]
  rfl

theorem condDistrib_same_of_observed_density {A B S : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : A → B) (Y : A → S) (hX : Measurable X) (hY : Measurable Y)
    (g : B → ℝ≥0∞) (hg : Measurable g)
    (hQ : Q = P.withDensity (fun w => g (X w))) :
    condDistrib Y X Q =ᵐ[Q.map X] condDistrib Y X P := by
  apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable
  have hMarg : Q.map X = (P.map X).withDensity g := by
    rw [hQ,map_density_of_output P X hX g hg]
  have hJoint : Q.map (fun w => (X w,Y w)) =
      (P.map (fun w => (X w,Y w))).withDensity (fun z => g z.1) := by
    rw [hQ]
    exact map_density_of_output P (fun w => (X w,Y w)) (hX.prodMk hY)
      (fun z => g z.1) (hg.comp measurable_fst)
  rw [hMarg,hJoint,Measure.withDensity_compProd hg,compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]

theorem wfGenic_opposite_sign_bridge {σ x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x Q) (T : ℝ≥0) :
    let L := P.map (stopContinuousPath T)
    let M := Q.map (stopContinuousPath T)
    let X (w : C(ℝ≥0,ℝ)) := w T
    condDistrib id X M =ᵐ[M.map X] condDistrib id X L := by
  dsimp only
  let X (w : C(ℝ≥0,ℝ)) := w T
  let g (y : ℝ) := ENNReal.ofReal (Real.exp (2*σ*(y-x)))
  have hX : Measurable X := ContinuousMap.measurable_eval T
  have hg : Measurable g := by unfold g; fun_prop
  have hS := (continuous_stopContinuousPath T).measurable
  apply condDistrib_same_of_observed_density X id hX measurable_id g hg
  rw [wfGenic_opposite_sign_stopped hP hQ T,← map_density_of_output P _ hS (fun w => g (X w)) (hg.comp hX)]
  simp only [X,g,stopContinuousPath,ContinuousMap.coe_mk,min_self]

theorem continuous_wfObservedHeterozygosity (T : ℝ≥0) : Continuous (wfObservedHeterozygosity T) := by
  let X (p : C(ℝ≥0,ℝ) × ℝ) := p.1 p.2.toNNReal
  have hX : Continuous X := continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (w : C(ℝ≥0,ℝ)) (u : ℝ) => w u.toNNReal * (1-w u.toNNReal))
    (hX.mul (continuous_const.sub hX)) _ _

theorem wfObservedHeterozygosity_stop (T : ℝ≥0) (w : C(ℝ≥0,ℝ)) :
    wfObservedHeterozygosity T (stopContinuousPath T w) = wfObservedHeterozygosity T w := by
  unfold wfObservedHeterozygosity
  apply intervalIntegral.integral_congr
  intro u hu
  have hle : u ≤ (T:ℝ) := hu.2.trans (sup_le (by positivity) le_rfl)
  have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hle
  simp only [stopContinuousPath,ContinuousMap.coe_mk,min_eq_left huT]

theorem wfGenic_selection_bridge {s r x : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) (T : ℝ≥0) :
    let L := P.map (stopContinuousPath T)
    let M := Q.map (stopContinuousPath T)
    let X (w : C(ℝ≥0,ℝ)) := (w T,wfObservedHeterozygosity T w)
    condDistrib id X M =ᵐ[M.map X] condDistrib id X L := by
  dsimp only
  let X (w : C(ℝ≥0,ℝ)) := (w T,wfObservedHeterozygosity T w)
  let g (y : ℝ × ℝ) := ENNReal.ofReal (Real.exp ((r-s)*(y.1-x)-(r^2-s^2)/2*y.2))
  have hX : Measurable X := (ContinuousMap.measurable_eval T).prodMk
    (continuous_wfObservedHeterozygosity T).measurable
  have hg : Measurable g := by unfold g; fun_prop
  have hS := (continuous_stopContinuousPath T).measurable
  apply condDistrib_same_of_observed_density X id hX measurable_id g hg
  rw [wfGenic_path_likelihood hP hQ T,
    ← map_density_of_output P _ hS (fun w => g (X w)) (hg.comp hX)]
  have he (w : C(ℝ≥0,ℝ)) : X (stopContinuousPath T w) = X w :=
    Prod.ext (congrArg w (min_self T)) (wfObservedHeterozygosity_stop T w)
  simp only [he]
  rfl

end Rhone.Statistics
