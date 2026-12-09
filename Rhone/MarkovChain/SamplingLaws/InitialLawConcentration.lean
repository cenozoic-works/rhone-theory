/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Process
public import Mathlib.MeasureTheory.Measure.Real

/-! # Removing conditioning on a high-probability start -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

section OneProcess

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (P : DiscreteProcess S)
  (μ : Measure S) [IsProbabilityMeasure μ]

omit [MeasurableSingletonClass S] in
private theorem law_prob : IsProbabilityMeasure (P.law μ) := by
  constructor
  rw [law, Measure.bind_apply MeasurableSet.univ P.traj.aemeasurable]
  simp

private theorem law_real_ge_start (x : S) {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    μ.real {x} * (P.pathLaw x).real A ≤ (P.law μ).real A := by
  have h : μ {x} * P.pathLaw x A ≤ P.law μ A := by
    change μ {x} * P.traj x A ≤ μ.bind P.traj A
    rw [Measure.bind_apply hA P.traj.aemeasurable]
    calc
      _ = ∫⁻ y in {x}, P.traj y A ∂μ := by
        rw [Measure.restrict_singleton, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have := P.law_prob μ
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (measure_ne_top _ _) h

theorem abs_law_real_sub_pathLaw_real_le (x : S) {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    |(P.law μ).real A - (P.pathLaw x).real A| ≤ 1 - μ.real {x} := by
  have := P.law_prob μ
  have h₁ := P.law_real_ge_start μ x hA
  have h₂ := P.law_real_ge_start μ x hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h₂
  have hμ : 0 ≤ 1 - μ.real {x} := sub_nonneg.2 measureReal_le_one
  have hx₀ : 0 ≤ (P.pathLaw x).real A := measureReal_nonneg
  have hx₁ : 0 ≤ 1 - (P.pathLaw x).real A := sub_nonneg.2 measureReal_le_one
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hμ hx₁], by nlinarith [mul_nonneg hμ hx₀]⟩

end OneProcess

theorem tendsto_law_real_of_concentrating_start {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    [∀ N, MeasurableSingletonClass (S N)] (P : ∀ N, DiscreteProcess (S N))
    (μ : ∀ N, Measure (S N)) [∀ N, IsProbabilityMeasure (μ N)]
    (x : ∀ N, S N) (A : ∀ N, Set (ℕ → S N)) (hA : ∀ N, MeasurableSet (A N))
    (hμ : Tendsto (fun N => (μ N).real {x N}) atTop (𝓝 1)) {L : ℝ}
    (h : Tendsto (fun N => ((P N).pathLaw (x N)).real (A N)) atTop (𝓝 L)) :
    Tendsto (fun N => ((P N).law (μ N)).real (A N)) atTop (𝓝 L) := by
  let f (N : ℕ) := ((P N).law (μ N)).real (A N)
  let g (N : ℕ) := ((P N).pathLaw (x N)).real (A N)
  have hupper : Tendsto (fun N => (1 : ℝ) - (μ N).real {x N}) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hμ
  have habs : Tendsto (fun N => |f N - g N|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun N =>
        (P N).abs_law_real_sub_pathLaw_real_le (μ N) (x N) (hA N)) hupper
  have hdiff : Tendsto (fun N => f N - g N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  simpa only [zero_add, sub_add_cancel, f, g] using hdiff.add h

end Rhone.MarkovChain.DiscreteProcess
