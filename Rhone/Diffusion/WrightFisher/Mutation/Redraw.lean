/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Rhone.MarkovChain.BiallelicReset

/-! # The biallelic Wright–Fisher mutation generator in redraw form -/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal
open Rhone.MarkovChain.BiallelicReset

def wfRedrawGenerator (s rate target : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wfGenerator f x + (s * x * (1 - x) + rate * (target - x)) * deriv f x

theorem wfRedrawGenerator_directional (s rate target : ℝ) :
    wfRedrawGenerator s rate target =
      wfSelectionMutationGenerator s (2 * rate * target) (2 * rate * (1 - target)) := by
  funext f x
  unfold wfRedrawGenerator wfSelectionMutationGenerator
  ring

theorem wfRedrawGenerator_boundary_rates (s rate target : ℝ) :
    wfRedrawGenerator s rate target id 0 = rate * target ∧
      wfRedrawGenerator s rate target id 1 = -(rate * (1 - target)) := by
  simp [wfRedrawGenerator, wfGenerator]
  all_goals ring

theorem wfRedrawGenerator_zero (s target : ℝ) :
    wfRedrawGenerator s 0 target = wfSelectionMutationGenerator s 0 0 := by
  simpa using wfRedrawGenerator_directional s 0 target

theorem wfMutationRedraw_target (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) * equilibrium u v 1 = u := by
  by_cases h : u + v = 0
  · have h0 : u = 0 := by linarith
    rw [h, zero_mul, h0]
  · simpa [equilibrium, h, Rhone.MarkovChain.Biallelic.piOf] using mul_div_cancel₀ u h

theorem wfMutationRedraw_one_way_targets (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    equilibrium 0 v 1 = 0 ∧ equilibrium u 0 1 = 1 := by
  have hleft : v * equilibrium 0 v 1 = 0 := by
    simpa using wfMutationRedraw_target 0 v le_rfl hv.le
  have hright : u * equilibrium u 0 1 = u * 1 := by
    simpa using wfMutationRedraw_target u 0 hu.le le_rfl
  exact ⟨(mul_eq_zero.mp hleft).resolve_left hv.ne', mul_left_cancel₀ hu.ne' hright⟩

theorem wfSelectionMutationGenerator_eq_redraw (s u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    wfSelectionMutationGenerator s (2 * u) (2 * v) =
      wfRedrawGenerator s (u + v) (equilibrium u v 1) := by
  funext f x
  unfold wfSelectionMutationGenerator wfRedrawGenerator
  have hd : (2 * u * (1 - x) - 2 * v * x) / 2 =
      (u + v) * (equilibrium u v 1 - x) := by
    conv_rhs => rw [mul_sub, wfMutationRedraw_target u v hu hv]
    ring
  rw [hd]

theorem wfDiffusion_site_rate_and_redraw (s u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Rhone.MarkovChain.Biallelic.IsPIM (2 * (u + v)) (equilibrium u v)
        (Rhone.MarkovChain.Biallelic.rate2 u v) ∧
      wfSelectionMutationGenerator s (2 * u) (2 * v) =
        wfRedrawGenerator s (u + v) (equilibrium u v 1) :=
  ⟨rate_is_reset u v hu hv, wfSelectionMutationGenerator_eq_redraw s u v hu hv⟩

theorem isWrightFisherSelectionMutationDiffusionLaw_iff_redraw (s u v x : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (P : Measure C(ℝ≥0, ℝ)) :
    IsWrightFisherSelectionMutationDiffusionLaw s (2 * u) (2 * v) x P ↔
      IsMartingaleSolution (wfRedrawGenerator s (u + v) (equilibrium u v 1))
        polynomialFunctions (Set.Icc 0 1) x P := by
  unfold IsWrightFisherSelectionMutationDiffusionLaw
  rw [wfSelectionMutationGenerator_eq_redraw s u v hu hv]

theorem isWrightFisherRedrawDiffusionLaw_iff_directional (s rate target x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) :
    IsMartingaleSolution (wfRedrawGenerator s rate target) polynomialFunctions (Set.Icc 0 1) x P ↔
      IsWrightFisherSelectionMutationDiffusionLaw s (2 * rate * target)
        (2 * rate * (1 - target)) x P := by
  unfold IsWrightFisherSelectionMutationDiffusionLaw
  rw [wfRedrawGenerator_directional]

end Rhone.Diffusion
