/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality

/-!
# Allele reflection of selection and mutation path laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal BoundedContinuousFunction

noncomputable def wfSMReflectPath (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ContinuousMap.const ℝ≥0 (1 : ℝ) - w

noncomputable def wfSMReflectLaw (P : Measure C(ℝ≥0, ℝ)) :
    Measure C(ℝ≥0, ℝ) :=
  P.map wfSMReflectPath

theorem continuous_wfSMReflectPath : Continuous wfSMReflectPath :=
  continuous_const.sub continuous_id

theorem wfSMReflectPath_involutive : Function.Involutive wfSMReflectPath := by
  intro w
  ext t
  change 1 - (1 - w t) = w t
  ring

theorem wfSMReflectLaw_involutive : Function.Involutive wfSMReflectLaw := by
  intro P
  rw [wfSMReflectLaw, wfSMReflectLaw,
    Measure.map_map continuous_wfSMReflectPath.measurable continuous_wfSMReflectPath.measurable]
  have hcomp : wfSMReflectPath ∘ wfSMReflectPath = id := by
    funext w
    exact wfSMReflectPath_involutive w
  rw [hcomp, Measure.map_id]

theorem IsWrightFisherSelectionMutationDiffusionLaw.reflect
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P) :
    IsWrightFisherSelectionMutationDiffusionLaw
      (-s) theta2 theta1 (1 - x) (wfSMReflectLaw P) := by
  let e : C(ℝ≥0, ℝ) ≃ᵐ C(ℝ≥0, ℝ) :=
    { toFun := wfSMReflectPath
      invFun := wfSMReflectPath
      left_inv := wfSMReflectPath_involutive
      right_inv := wfSMReflectPath_involutive
      measurable_toFun := continuous_wfSMReflectPath.measurable
      measurable_invFun := continuous_wfSMReflectPath.measurable }
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  refine { isProbabilityMeasure := ?_, start := ?_, mem := ?_, martingale := ?_ }
  · exact Measure.isProbabilityMeasure_map_iff continuous_wfSMReflectPath.measurable.aemeasurable
      |>.mpr inferInstance
  · change ∀ᵐ w ∂P.map e, w 0 = 1 - x
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [hP.start] with w hw
    change 1 - w 0 = 1 - x
    rw [hw]
  · change ∀ᵐ w ∂P.map e, ∀ t, w t ∈ Set.Icc (0 : ℝ) 1
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [hP.mem] with w hw
    intro t
    change 0 ≤ 1 - w t ∧ 1 - w t ≤ 1
    constructor <;> linarith [(hw t).1, (hw t).2]
  · rintro f ⟨p, rfl⟩ a b hab k r hr h
    let q : Polynomial ℝ := p.comp (1 - Polynomial.X)
    let c : C((Fin k → ℝ), (Fin k → ℝ)) :=
      ⟨fun v j => 1 - v j, continuous_pi fun j => continuous_const.sub (continuous_apply j)⟩
    have hm := hP.martingale (fun z => q.eval z) ⟨q, rfl⟩ a b hab k r hr
      (h.compContinuous c)
    have hfun (z : ℝ) : q.eval z = p.eval (1 - z) := by simp [q]
    have hgen (z : ℝ) : wfSelectionMutationGenerator s theta1 theta2 (fun z => q.eval z) z =
        wfSelectionMutationGenerator (-s) theta2 theta1 (fun z => p.eval z) (1 - z) := by
      simpa only [hfun] using wfSelectionMutationGenerator_reflect s theta1 theta2 p z
    simp only [hgen] at hm
    change (∫ w, (p.eval (w b) - p.eval (w a) -
      ∫ u in (a : ℝ)..b, wfSelectionMutationGenerator (-s) theta2 theta1
        (fun z => p.eval z) (w u.toNNReal)) * h (fun j => w (r j)) ∂P.map e) = 0
    rw [integral_map_equiv e]
    change (∫ w, (p.eval (1 - w b) - p.eval (1 - w a) -
      ∫ u in (a : ℝ)..b, wfSelectionMutationGenerator (-s) theta2 theta1
        (fun z => p.eval z) (1 - w u.toNNReal)) * h (fun j => 1 - w (r j)) ∂P) = 0
    simpa only [BoundedContinuousFunction.compContinuous_apply, c,
      ContinuousMap.coe_mk, hfun] using hm

end Rhone.Diffusion
