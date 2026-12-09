/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.FiniteAbsorption
public import Rhone.Diffusion.WrightFisher.Selection.BoundaryAbsorption
public import Rhone.Diffusion.Boundary.BoundaryTimeOccupation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # A uniform mean boundary time bound for selected Wright–Fisher paths -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

theorem selected_firstBoundaryTime_bound (sigma : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P →
      (∫⁻ w, wfFirstBoundaryTime w ∂P) ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, hoccupation⟩ := selected_interiorOccupation_bound sigma
  refine ⟨K, hK, ?_⟩
  intro x P hP
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let F : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞ := fun n w => min (n : ℝ≥0∞) (wfFirstBoundaryTime w)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    measurable_const.min measurable_wfFirstBoundaryTime
  have hFfinite : ∀ n w, F n w ≠ ∞ := fun n w =>
    ne_top_of_le_ne_top (by simp) (min_le_left _ _)
  have hFbound : ∀ n, (∫⁻ w, F n w ∂P) ≤ (n : ℝ≥0∞) := by
    intro n
    calc
      _ ≤ ∫⁻ _w : C(ℝ≥0, ℝ), (n : ℝ≥0∞) ∂P :=
        lintegral_mono fun w => min_le_left _ _
      _ = (n : ℝ≥0∞) := by simp
  have hFint : ∀ n, Integrable (fun w => (F n w).toReal) P := fun n =>
    integrable_toReal_of_lintegral_ne_top (hFm n).aemeasurable
      (ne_top_of_le_ne_top (by simp) (hFbound n))
  have hFoccupation : ∀ n,
      (fun w => (F n w).toReal) =ᵐ[P] wfInteriorOccupation (n : ℝ≥0) := by
    intro n
    filter_upwards [hP.mem, hP.boundary_absorbing_ae] with w hw ha
    have hnonneg : 0 ≤ wfInteriorOccupation (n : ℝ≥0) w := by
      apply intervalIntegral.integral_nonneg_of_forall (by positivity)
      intro u
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have he := congrArg ENNReal.toReal
      (wfInteriorOccupation_eq_min_firstBoundaryTime w hw ha (n : ℝ≥0))
    simpa [F, ENNReal.toReal_ofReal hnonneg] using he.symm
  have hFK : ∀ n, (∫⁻ w, F n w ∂P) ≤ ENNReal.ofReal K := by
    intro n
    calc
      _ = ∫⁻ w, ENNReal.ofReal ((F n w).toReal) ∂P :=
        lintegral_congr_ae (ae_of_all _ fun w => (ENNReal.ofReal_toReal (hFfinite n w)).symm)
      _ = ENNReal.ofReal (∫ w, (F n w).toReal ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hFint n)
          (ae_of_all _ fun w => ENNReal.toReal_nonneg)).symm
      _ = ENNReal.ofReal (∫ w, wfInteriorOccupation (n : ℝ≥0) w ∂P) :=
        congrArg ENNReal.ofReal (integral_congr_ae (hFoccupation n))
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (hoccupation hP (n : ℝ≥0))
  have hmono : Monotone F := by
    intro i j hij w
    exact min_le_min_right _ (by exact_mod_cast hij)
  have hsup : ∀ w : C(ℝ≥0, ℝ), (⨆ n, F n w) = wfFirstBoundaryTime w := by
    intro w
    apply le_antisymm (iSup_le fun n => min_le_right _ _)
    by_cases ht : wfFirstBoundaryTime w = ∞
    · simp [F, ht, ENNReal.iSup_natCast]
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ht
      exact le_iSup_of_le n (le_min hn.le le_rfl)
  calc
    _ = ∫⁻ w, ⨆ n, F n w ∂P := lintegral_congr_ae (ae_of_all _ fun w => (hsup w).symm)
    _ = ⨆ n, ∫⁻ w, F n w ∂P := lintegral_iSup hFm hmono
    _ ≤ ENNReal.ofReal K := iSup_le hFK

end Rhone.Diffusion
