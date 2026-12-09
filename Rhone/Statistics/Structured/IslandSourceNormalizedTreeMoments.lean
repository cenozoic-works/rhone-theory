/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.Structured.IslandPairCalendarMarks
public import Rhone.Statistics.IslandPairSpatialDesign
public import Rhone.Statistics.Structured.IslandSourceNormalizedEffectiveSize

/-! # Source-normalized tree moments in the symmetric island model -/

@[expose] public section
namespace Rhone.Statistics.IslandSourceNormalizedTreeMoments

open MeasureTheory ProbabilityTheory Coalescent.IslandPair
open MarkovChain.Identifiability Identifiability SpatialPairDesign
open IslandPairCalendarMarks IslandPairSpatialDesign IslandSourceNormalizedEffectiveSize

def initialState {k : ℕ} (a b : Fin (k + 2)) : Fin 2 :=
  if a = b then 0 else 1

theorem initialState_observe {k : ℕ} (a b : Fin (k + 2)) :
    transientCategory (initialState a b) = observe (k + 2) (some (a, b)) := by
  by_cases h : a = b <;> simp [initialState, transientCategory, observe, h]

noncomputable def heightLaw {k : ℕ} (γ : ℝ) (a b : Fin (k + 2)) : Measure ℝ :=
  pairLaw k 1 (γ / 2) (initialState a b)

theorem pairGenerator_source_rates (k : ℕ) (γ : ℝ) :
    let M := ((k : ℝ) + 1) * γ
    pairGenerator k 1 (γ / 2) = ![![-(1 + M), M], ![γ, -γ]] := by
  intro M
  have hγ : rejoiningRate k M = γ := by
    unfold rejoiningRate M
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  simpa only [hγ] using source_pair_generator k M

theorem pairGenerator_labelled (k : ℕ) (γ : ℝ)
    (a b : Fin (k + 2)) (j : Fin 2) :
    pairGenerator k 1 (γ / 2) (initialState a b) j =
      projectedGenerator (k + 2) (((k : ℝ) + 1) * (γ / 2)) 1
        (observe (k + 2) (some (a, b))) (transientCategory j) := by
  rw [pairGenerator_eq_projectedGenerator, initialState_observe]

theorem pairExitRate_labelled (k : ℕ) (γ : ℝ) (a b : Fin (k + 2)) :
    exitRate (pairGenerator k 1 (γ / 2)) (initialState a b) =
      projectedGenerator (k + 2) (((k : ℝ) + 1) * (γ / 2)) 1
        (observe (k + 2) (some (a, b))) none := by
  rw [exitRate_pairGenerator, initialState_observe]

/-- Source: durrett2008, sec. 4.6.2, Thms. 4.13–4.14, pp. 152–153. -/
theorem height_moments {k : ℕ} {γ : ℝ} (hγ : 0 < γ) (a b : Fin (k + 2)) :
    let d : ℝ := (k : ℝ) + 2
    (∫ t, t ∂heightLaw γ a b) = (if a = b then d else d + 1 / γ) ∧
    variance (fun t : ℝ => t) (heightLaw γ a b) =
      d ^ 2 + 2 * (d - 1) / γ + (if a = b then 0 else 1 / γ ^ 2) := by
  intro d
  have hq : 0 < γ / 2 := by positivity
  have hr : 2 * (γ / 2) = γ := by ring
  by_cases h : a = b
  · simp only [heightLaw, initialState, h, ↓reduceIte]
    constructor
    · rw [pairLaw_integral k one_pos hq, pairMeanPotential]
      simp [d]
    · rw [pairLaw_variance_same k one_pos hq]
      dsimp [d]
      field_simp
      ring
  · simp only [heightLaw, initialState, h, ↓reduceIte]
    constructor
    · rw [pairLaw_integral k one_pos hq, pairMeanPotential]
      simp [d, hr]
    · rw [pairLaw_variance_different k one_pos hq]
      dsimp [d]
      field_simp
      ring

/-- Source: durrett2008, sec. 4.6.2, Thms. 4.13–4.14, pp. 152–153. -/
theorem length_moments {k : ℕ} {γ : ℝ} (hγ : 0 < γ) (a b : Fin (k + 2)) :
    let d : ℝ := (k : ℝ) + 2
    (∫ t, lengthBeforeMRCA t ∂heightLaw γ a b) =
      2 * (if a = b then d else d + 1 / γ) ∧
    variance lengthBeforeMRCA (heightLaw γ a b) =
      4 * (d ^ 2 + 2 * (d - 1) / γ + (if a = b then 0 else 1 / γ ^ 2)) := by
  intro d
  have hm := height_moments hγ a b
  have hL : lengthBeforeMRCA = fun t : ℝ => 2 * t := by
    funext t
    simp [lengthBeforeMRCA, mul_comm]
  rw [hL, integral_const_mul]
  constructor
  · rw [hm.1]
  · rw [variance_const_mul, hm.2]
    norm_num [d]

end Rhone.Statistics.IslandSourceNormalizedTreeMoments
