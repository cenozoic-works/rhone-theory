/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralPerturbedPath
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Averaging conditional ancestry over coupled interior count histories -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Filter Topology Set MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented

structure PedigreeDesign where
  roster : (n : ℕ) → ℕ → Fin (census n) → Bool
  fitness : ℕ → ℕ → ℝ
  fitness_pos : ∀ n k, 0 < fitness n k
  left : (n : ℕ) → Fin (census n)
  right : (n : ℕ) → Fin (census n)

noncomputable def PedigreeDesign.read (D : PedigreeDesign) (B : Background) (T : ℝ) (n : ℕ)
    (H : LinkedPairState → ℝ) :=
  pedigreeConditional (census_pos n) (generationsAt n T) (D.roster n) (D.fitness n) (D.fitness_pos n)
    (B.reverseSwitch n (generationsAt n T)) (D.left n) (D.right n) H

theorem PedigreeDesign.read_bound (D : PedigreeDesign) (B : Background) (T : ℝ) (n : ℕ)
    (H : LinkedPairState → ℝ) : ‖D.read B T n H‖ ≤ ‖H‖ := by
  unfold PedigreeDesign.read pedigreeConditional
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun _ => norm_le_pi_norm H _))).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one

theorem coupled_pedigree_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → Background) (C : Ω → CountSchedule) (D : Ω → PedigreeDesign)
    {T : ℝ} (hT : 0 ≤ T) (s : Ω → LinkedPairState) (H : LinkedPairState → ℝ)
    (weight : Ω → ℝ) (hw : Integrable weight μ)
    (hmeas : ∀ n, AEStronglyMeasurable (fun ω => (D ω).read (B ω) T n H) μ)
    (hcount : ∀ᵐ ω ∂μ, ∀ n j k, j+k+1=generationsAt n T →
      twoTypeRosterCount ((D ω).roster n k) = ((C ω).count n (generationTime n j)).val)
    (hfreq : ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n t => ((C ω).share n t:ℝ)) (B ω).frequency atTop (Icc 0 T))
    (hterminal : ∀ᵐ ω ∂μ, ∀ n, typedPair ((D ω).roster n (generationsAt n T)) ((D ω).left n) ((D ω).right n) = s ω) :
    Tendsto (fun n => ∫ ω, weight ω * (D ω).read (B ω) T n H ∂μ) atTop
      (𝓝 (∫ ω, weight ω * ((B ω).transition 0 T).mulVec H (s ω) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun ω => ‖weight ω‖ * ‖H‖)
    (fun n => hw.aestronglyMeasurable.mul (hmeas n)) (hw.norm.mul_const _)
  · intro n
    filter_upwards with ω
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left ((D ω).read_bound (B ω) T n H) (norm_nonneg _)
  · filter_upwards [hcount,hfreq,hterminal] with ω hc hf hs
    apply Tendsto.const_mul
    exact (C ω).actual_path_conditional_limit (B ω) hT hf (D ω).roster (D ω).fitness (D ω).fitness_pos
      (D ω).left (D ω).right (s ω) H hc hs

end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
