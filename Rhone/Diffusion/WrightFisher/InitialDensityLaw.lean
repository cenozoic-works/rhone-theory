/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.StationaryEntropy
public import Rhone.Probability.InitialDensityZeroTest

/-! # Wright–Fisher path laws and entropy for absolutely continuous initial measures -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory InformationTheory ProbabilityTheory Set Polynomial
open scoped NNReal ENNReal BoundedContinuousFunction

private theorem continuous_polynomial_selection_mutation_generator
    (sigma theta1 theta2 : ℝ) (p : ℝ[X]) :
    Continuous (wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z)) := by
  have hp : wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) =
      fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
        (sigma * z * (1 - z) + (theta1 * (1 - z) - theta2 * z) / 2) *
          p.derivative.eval z :=
    funext fun z => by rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
  rw [hp]
  fun_prop

theorem IsWrightFisherSelectionMutationInitialLaw.withDensity_initial_rnDeriv
    {sigma theta1 theta2 : ℝ} {ν μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 ν P)
    [IsProbabilityMeasure μ] (hac : μ ≪ ν) :
    IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ
      (P.withDensity (μ.rnDeriv ν ∘ fun w => w 0)) := by
  let : IsProbabilityMeasure P := hP.1
  let X : C(ℝ≥0, ℝ) → ℝ := fun w => w 0
  have hX : Measurable X := ContinuousMap.measurable_eval _
  have hPX : P.map X = ν := hP.2.1
  have hν : IsProbabilityMeasure ν := hPX ▸
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := hν
  let density := μ.rnDeriv ν
  have hd : Measurable density := Measure.measurable_rnDeriv _ _
  let Q := P.withDensity (density ∘ X)
  have hQX : Q.map X = μ := by
    rw [Rhone.Probability.map_initialDensity P hX hd, hPX, Measure.withDensity_rnDeriv_eq μ ν hac]
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mp (hQX.symm ▸ inferInstance)
  refine ⟨inferInstance, hQX, (withDensity_absolutelyContinuous P _).ae_le hP.2.2.1, ?_⟩
  rintro _ ⟨p, rfl⟩ s t hst k r hr h
  let G : ℝ → ℝ := wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z)
  have hG : Continuous G := continuous_polynomial_selection_mutation_generator sigma theta1 theta2 p
  let increment : C(ℝ≥0, ℝ) → ℝ := fun w =>
    p.eval (w t) - p.eval (w s) - ∫ u in (s : ℝ)..t, G (w u.toNNReal)
  let D : C(ℝ≥0, ℝ) → ℝ := fun w => increment w * h (fun j => w (r j))
  change ∫ w, D w ∂Q = 0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  apply Rhone.Probability.integral_initialDensity_eq_zero_of_boundedContinuous
    P hX (C := (B + B + C * |(t : ℝ) - s|) * ‖h‖) (density := density) ?_ ?_ ?_ hd
  · have hcontinuous : Continuous D := by
      dsimp only [D, increment]
      apply Continuous.mul
      · apply Continuous.sub
        · exact (p.continuous.comp (continuous_eval_const t)).sub
            (p.continuous.comp (continuous_eval_const s))
        · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun w : C(ℝ≥0, ℝ) => fun u : ℝ => G (w u.toNNReal))
            (hG.comp (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      · exact h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
    exact hcontinuous.aestronglyMeasurable
  · filter_upwards [hP.2.2.1] with w hw
    have hbound : ‖increment w‖ ≤ B + B + C * |(t : ℝ) - s| := by
      dsimp only [increment]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hB _ (hw t)) (hB _ (hw s))))
        (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hC _ (hw u.toNNReal)))
    rw [show ‖D w‖ = ‖increment w‖ * ‖h (fun j => w (r j))‖ by simp only [D, norm_mul]]
    exact mul_le_mul hbound (h.norm_coe_le_norm _) (norm_nonneg _)
      ((norm_nonneg _).trans hbound)
  · intro g
    let r' : Fin (k + 1) → ℝ≥0 := Fin.cons 0 r
    let K : (Fin (k + 1) → ℝ) →ᵇ ℝ :=
      h.compContinuous ⟨fun z j => z j.succ, continuous_pi fun j => continuous_apply j.succ⟩ *
        g.compContinuous ⟨fun z => z 0, continuous_apply 0⟩
    have hr' : ∀ j, r' j ≤ s :=
      fun j => Fin.cases (show 0 ≤ s from by positivity) hr j
    have hzero := hP.2.2.2 _ ⟨p, rfl⟩ s t hst (k + 1) r' hr' K
    refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans hzero
    change increment w * h (fun j => w (r j)) * g (X w) =
      increment w * K (fun j => w (r' j))
    have hK : K (fun j => w (r' j)) = h (fun j => w (r j)) * g (X w) := rfl
    rw [hK, mul_assoc]

theorem IsWrightFisherSelectionMutationInitialLaw.kl_antitone_of_initial_absolutelyContinuous
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (hac : μ ≪ wrightMeasureSel sigma theta1 theta2) :
    Antitone (fun t : ℝ≥0 =>
      klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma theta1 theta2)) := by
  obtain ⟨P, hP, hmarg, _⟩ := wrightFisherSelectionMutation_stationaryPathLaw_exists sigma h1 h2
  have : IsProbabilityMeasure Q := hQ.1
  have h0 : IsProbabilityMeasure (Q.map (fun w : C(ℝ≥0, ℝ) => w 0)) :=
    (Measure.isProbabilityMeasure_map_iff (ContinuousMap.measurable_eval _).aemeasurable).mpr
      inferInstance
  let : IsProbabilityMeasure μ := hQ.2.1 ▸ h0
  have hlift := hP.withDensity_initial_rnDeriv hac
  rw [hQ.unique h1.le h2.le hlift]
  have : IsProbabilityMeasure (P.withDensity
      (μ.rnDeriv (wrightMeasureSel sigma theta1 theta2) ∘ fun w => w 0)) := hlift.1
  exact hP.initialDensity_kl_antitone hmarg _ (Measure.measurable_rnDeriv _ _)

end Rhone.Diffusion
