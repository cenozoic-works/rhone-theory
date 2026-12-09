/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusProcess
public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.TwoLocus.ZeroWeightDrift
public import Rhone.Diffusion.WrightFisher.Mutation.Diversity
public import Rhone.Diffusion.TwoLocus.RecombinationCensusPath

/-! # Focal heterozygosity of the recombination diffusion on the gene-copy clock -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Filter Topology MarkovChain MarkovChain.WFAllocationLD
open scoped NNReal BoundedContinuousFunction

local notation "GametePath" => C(ℝ≥0, Fin 2 × Fin 2 → ℝ)
local notation "focal" => (margA (KB := 2) (0 : Fin 2))

/-- Source: durrett2008, sec. 8.2, Thms. 8.6, 8.8, pp. 322–325. -/
theorem IsTwoLocusProcessLaw.focal_heterozygosity_on_census_clock
    {πA πB : Fin 2 → ℝ} {R : ℝ} (hπB : ∑ j, πB j = 1)
    (x : gameteSimplex 2 2) {P : Measure GametePath}
    (hP : IsTwoLocusProcessLaw 0 0 (2*R) πA πB 0 0 (Measure.dirac x) P) (t : ℝ≥0) :
    (∫ w, eval (w ((1/2 : ℝ≥0) * t)) focal * (1 - eval (w ((1/2 : ℝ≥0) * t)) focal) ∂P) =
      eval x.val focal * (1 - eval x.val focal) * Real.exp (-(t : ℝ)) := by
  let V : GametePath → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath (0 : Fin 2)
  have hV : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun w : GametePath => eval (w ((1/2 : ℝ≥0) * u)) focal)
    exact (MvPolynomial.continuous_eval focal).measurable.comp (ContinuousMap.measurable_eval _)
  have hInit : ∀ᵐ w ∂P, w 0 = x.val := by
    apply (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable
      (measurableSet_singleton x.val)).1
    rw [hP.initial, Measure.map_dirac' measurable_subtype_coe]
    exact (ae_dirac_iff (measurableSet_singleton x.val)).2 rfl
  have hScalar : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 (eval x.val focal) (P.map V) := by
    simpa only [zero_div, zero_mul, twoLocusFavoredHalfLaw] using
      twoLocus_favoredMarginal_half hπB ⟨hP.isProbabilityMeasure, hInit, hP.mem, hP.martingale⟩
  have hmean := hScalar.mutation_diversity le_rfl le_rfl (eval_margA_mem_unitInterval x 0) t
  have hc : Continuous (fun w : C(ℝ≥0, ℝ) => w t * (1 - w t)) :=
    (continuous_eval_const t).mul (continuous_const.sub (continuous_eval_const t))
  rw [integral_map hV.aemeasurable hc.aestronglyMeasurable] at hmean
  simpa [V, twoLocusFavoredHalfPath] using hmean

/-- Source: durrett2008, sec. 8.2, Thms. 8.6, 8.8, pp. 322–325. -/
theorem doubled_haploid_clock_separates_focal_path_mean
    (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (hdiv : Tendsto M atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (a : ∀ n, AlleleCounts (M n) 4) (x : gameteSimplex 2 2)
    (hstart : Tendsto (fun n => ldMarginalH (countGametes (M n) (a n))) atTop
      (𝓝 (eval x.val focal * (1 - eval x.val focal))))
    (hdiversity : 0 < eval x.val focal * (1 - eval x.val focal))
    {πA πB : Fin 2 → ℝ} {R : ℝ} (hπB : ∑ j, πB j = 1) {P : Measure GametePath}
    (hP : IsTwoLocusProcessLaw 0 0 (2*R) πA πB 0 0 (Measure.dirac x) P) :
    ¬ Tendsto (fun n => ∫ ω, recombinationFocalPathTest (vecPath ((M n * 2 : ℕ) : ℝ)
      (fun m i => (((ω m).val i : ℕ) : ℝ) / (M n : ℝ)))
      ∂((ldWFChain (M n) (hM n) (r n) 0 (hr n) (hr' n) le_rfl (by norm_num)).pathLaw (a n)))
      atTop (𝓝 (∫ w, eval (w (1/2 : ℝ≥0)) focal * (1 - eval (w (1/2 : ℝ≥0)) focal) ∂P)) := by
  intro hconv
  have heq := tendsto_nhds_unique (recombinationFocalPathTest_limit M hM hdiv r hr hr' a hstart 2) hconv
  have hmean := hP.focal_heterozygosity_on_census_clock hπB x 1
  simp only [mul_one, NNReal.coe_one] at hmean
  rw [hmean, mul_comm (eval x.val focal * (1 - eval x.val focal))] at heq
  have hsep : Real.exp (-1)^2 < Real.exp (-1) := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact (ne_of_lt (mul_lt_mul_of_pos_right hsep hdiversity)) heq

end Rhone.Coalescent
