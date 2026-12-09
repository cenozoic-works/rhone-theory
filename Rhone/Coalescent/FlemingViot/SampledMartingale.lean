/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.CoordinateLaw
public import Rhone.Coalescent.FlemingViot.FirstMoment
public import Rhone.Probability.Kernel.KernelTimeGridMartingaleTest
public import Mathlib.Probability.Martingale.Basic

/-! # The neutral Λ frequency process on increasing observation grids -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Rhone.Probability Filter
open scoped NNReal ENNReal

local notation "I" => Set.Icc (0 : ℝ) 1

def sampleLambdaFV (t : ℕ → ℝ≥0) (n : ℕ) (ω : ℝ≥0 → I) : ℝ :=
  ω (t n)

theorem stronglyMeasurable_sampleLambdaFV (t : ℕ → ℝ≥0) (n : ℕ) :
    StronglyMeasurable (sampleLambdaFV t n) :=
  (measurable_subtype_coe.comp (measurable_pi_apply (t n))).stronglyMeasurable

noncomputable def sampleLambdaFVFiltration (t : ℕ → ℝ≥0) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℝ≥0 → I)) :=
  Filtration.natural (sampleLambdaFV t) (stronglyMeasurable_sampleLambdaFV t)

theorem martingale_sampleLambdaFV {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤) (x : I)
    (t : ℕ → ℝ≥0) (ht : StrictMono t) :
    Martingale (sampleLambdaFV t) (sampleLambdaFVFiltration t) (lambdaFVCoordinateLaw hΛ x) := by
  let L := lambdaFVCoordinateLaw hΛ x
  let Y := sampleLambdaFV t
  let K := lambdaFVIntervalTransition hΛ
  let g (y : I) := ENNReal.ofReal (y : ℝ)
  have hg : Measurable g := ENNReal.continuous_ofReal.measurable.comp measurable_subtype_coe
  have hKg (u : ℝ≥0) (y : I) : ∫⁻ z, g z ∂K u y = g y := by
    change ∫⁻ z : I, ENNReal.ofReal (z : ℝ) ∂K u y = _
    rw [← ofReal_integral_eq_lintegral_ofReal, integral_lambdaFVIntervalTransition_id]
    · exact continuous_subtype_val.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ae_of_all _ fun z => z.property.1
  have hY (n : ℕ) : Integrable (Y n) L := by
    refine Integrable.of_bound (stronglyMeasurable_sampleLambdaFV t n).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun ω => by
      change |(ω (t n) : ℝ)| ≤ 1
      rw [abs_of_nonneg (ω (t n)).property.1]
      exact (ω (t n)).property.2
  change Martingale Y (sampleLambdaFVFiltration t) L
  refine martingale_of_setIntegral_eq_succ ?_ hY ?_
  · exact Filtration.stronglyAdapted_natural (stronglyMeasurable_sampleLambdaFV t)
  intro n A hA
  have hAm := (sampleLambdaFVFiltration t).le n A hA
  change MeasurableSet[Filtration.natural Y (stronglyMeasurable_sampleLambdaFV t) n] A at hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨B, hB, hAB⟩ := hA
  let T : Fin (n + 2) → ℝ≥0 := fun i => t i
  have hT : StrictMono T := fun _ _ hij => ht hij
  let P (p : Fin (n + 1) → I) (i : Set.Iic n) : ℝ := p ⟨i.1, Nat.lt_succ_of_le i.2⟩
  have hP : Measurable P := measurable_pi_iff.mpr fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply (⟨i.1, Nat.lt_succ_of_le i.2⟩ : Fin (n + 1)))
  let F (p : Fin (n + 1) → I) : ℝ≥0∞ := B.indicator 1 (P p)
  have hF : Measurable F := (measurable_const.indicator hB).comp hP
  have hprefix : Measurable (fun (p : Fin (n + 2) → I) (i : Fin (n + 1)) => p i.castSucc) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc
  have hEval : Measurable (fun (ω : ℝ≥0 → I) i => ω (T i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (T i)
  have hLeft : Measurable (fun p : Fin (n + 2) → I =>
      F (fun i => p i.castSucc) * g (p (Fin.last (n + 1)))) :=
    (hF.comp hprefix).mul (hg.comp (measurable_pi_apply _))
  have hRight : Measurable (fun p : Fin (n + 2) → I =>
      F (fun i => p i.castSucc) * g (p (Fin.last n).castSucc)) :=
    (hF.comp hprefix).mul (hg.comp (measurable_pi_apply _))
  have htest := lintegral_timeGrid_martingale_test K hg hKg 0 T x hF
  rw [← kernelCoordinateLaw_map_timeGrid K x (lambdaFVCoordinateLaw_projective hΛ x) T hT,
    lintegral_map hLeft hEval, lintegral_map hRight hEval] at htest
  have hind (ω : ℝ≥0 → I) (j : ℕ) :
      F (fun i => ω (T i.castSucc)) * g (ω (t j)) =
        A.indicator (fun ω => ENNReal.ofReal (Y j ω)) ω := by
    have hm : P (fun i => ω (T i.castSucc)) ∈ B ↔ ω ∈ A := by
      rw [← hAB]
      rfl
    by_cases hω : ω ∈ A
    · simp [F, Set.indicator_of_mem (hm.mpr hω), Set.indicator_of_mem hω, g, Y, sampleLambdaFV]
    · simp [F, Set.indicator_of_notMem (mt hm.mp hω), Set.indicator_of_notMem hω]
  change (∫⁻ ω, F (fun i => ω (T i.castSucc)) * g (ω (t (n + 1))) ∂L) =
    ∫⁻ ω, F (fun i => ω (T i.castSucc)) * g (ω (t n)) ∂L at htest
  simp_rw [hind, lintegral_indicator hAm] at htest
  have hn (j : ℕ) : 0 ≤ ∫ ω in A, Y j ω ∂L :=
    integral_nonneg_of_ae (ae_of_all _ fun ω => (ω (t j)).property.1)
  rw [← ofReal_integral_eq_lintegral_ofReal (hY (n + 1)).integrableOn
      (ae_of_all _ fun ω => (ω (t (n + 1))).property.1),
    ← ofReal_integral_eq_lintegral_ofReal (hY n).integrableOn
      (ae_of_all _ fun ω => (ω (t n)).property.1)] at htest
  exact ((ENNReal.ofReal_eq_ofReal_iff (hn (n + 1)) (hn n)).mp htest).symm

end Rhone.Coalescent
