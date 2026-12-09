/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ProcessEntropy
public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.WrightFisher.Mutation.Relaxation

/-! # Infinite stationary-relative entropy from a zero mutation parent weight -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Diffusion MvPolynomial Set Filter
open scoped NNReal ENNReal

variable {KA KB : ℕ}

theorem twoLocus_klDiv_top_of_zero_favored_mutation
    {θA θB ρ : ℝ} (hθ : 0 < θA) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} (hzero : πA i₀ = 0)
    {x₀ : gameteSimplex KA KB}
    (hx₀ : 0 < eval x₀.val (margA (KB := KB) i₀))
    {π : Measure (gameteSimplex KA KB)}
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ 0 π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ 0 (Measure.dirac x₀) P)
    (t : ℝ≥0) :
    klDiv (twoLocusMarginal P t) π = ∞ := by
  let Y : (Fin KA × Fin KB → ℝ) → ℝ := fun x => eval x (margA (KB := KB) i₀)
  have hY : Continuous Y := MvPolynomial.continuous_eval _
  have hYn {x : Fin KA × Fin KB → ℝ} (hx : x ∈ gameteSimplex KA KB) : Y x ∈ Icc (0 : ℝ) 1 := by
    have hy : Y x = ∑ j, x (i₀, j) := by simp [Y, margA]
    rw [hy]
    refine ⟨Finset.sum_nonneg fun j _ => hx.1 _, ?_⟩
    calc
      ∑ j, x (i₀, j) ≤ ∑ i, ∑ j, x (i, j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hx.1 _) (Finset.mem_univ i₀)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  have hG (x : gameteSimplex KA KB) :
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ 0 (margA (KB := KB) i₀)) =
        -θA * Y x.val := by
    have h := twoLocusGenerator_favoredMarginal_half θA θB ρ πA hπB i₀ 0 x.property.2
      (Polynomial.X : Polynomial ℝ)
    simp only [Polynomial.eval₂_X, Polynomial.eval_X, hzero, mul_zero, sub_zero,
      zero_div, wfSelectionMutationGenerator, wfGenerator, deriv_id'', deriv_const] at h
    dsimp only [Y]
    linarith
  have hstat := hQ.isStationaryLaw.2 (margA (KB := KB) i₀)
  simp_rw [hG, integral_const_mul] at hstat
  have hint0 : (∫ x : gameteSimplex KA KB, Y x.val ∂π) = 0 :=
    (mul_eq_zero.mp hstat).resolve_left (neg_ne_zero.mpr hθ.ne')
  have hI : Integrable (fun x : gameteSimplex KA KB => Y x.val) π :=
    (hY.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAE : (fun x : gameteSimplex KA KB => Y x.val) =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => (hYn x.property).1) hI).1 hint0
  let A : Set (gameteSimplex KA KB) := {x | 0 < Y x.val}
  have hA : π A = 0 := by
    have h : ∀ᵐ x ∂π, x ∉ A := by
      filter_upwards [hAE] with x hx
      simp [A, hx]
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h
  apply klDiv_of_not_ac
  intro hAC
  have hAt : twoLocusMarginal P t A = 0 := hAC hA
  have hZ : ∀ᵐ x ∂twoLocusMarginal P t, Y x.val = 0 := by
    have h : ∀ᵐ x ∂twoLocusMarginal P t, x ∉ A := by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using hAt
    filter_upwards [h] with x hx
    exact le_antisymm (le_of_not_gt hx) (hYn x.property).1
  have hZint : (∫ x : gameteSimplex KA KB, Y x.val ∂twoLocusMarginal P t) = 0 := by
    rw [integral_congr_ae hZ, integral_zero]
  have emb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  have hEm : (twoLocusMarginal P t).map Subtype.val = P.map (fun w => w t) := by
    rw [twoLocusMarginal, emb.map_comap, Subtype.range_coe]
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
      isCompact_gameteSimplex.isClosed.measurableSet).2 (hP.mem.mono fun w hw => hw t)
  have hInt := hZint
  rw [← integral_map measurable_subtype_coe.aemeasurable hY.aestronglyMeasurable, hEm,
    integral_map (ContinuousMap.measurable_eval t).aemeasurable hY.aestronglyMeasurable] at hInt
  have hstart : ∀ᵐ w ∂P, w 0 = x₀.val := by
    apply (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable
      (MeasurableSet.singleton x₀.val)).1
    rw [hP.initial, Measure.map_dirac' measurable_subtype_coe]
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  have hHalf := twoLocus_favoredMarginal_half hπB
    ⟨hP.isProbabilityMeasure, hstart, hP.mem, hP.martingale⟩
  have hHalf' : IsWrightFisherSelectionMutationDiffusionLaw 0 0 θA (Y x₀.val)
      (twoLocusFavoredHalfLaw i₀ P) := by
    simpa only [zero_div, hzero, mul_zero, sub_zero, mul_one] using hHalf
  have hmean := hHalf'.mutation_mean le_rfl hθ.le (hYn x₀.property) (2 * t)
  have hf : Continuous (twoLocusFavoredHalfPath (KB := KB) i₀) :=
    (ContinuousMap.continuous_postcomp ⟨Y, hY⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun u : ℝ≥0 => (1 / 2 : ℝ≥0) * u,
        continuous_const.mul continuous_id⟩)
  rw [twoLocusFavoredHalfLaw, integral_map hf.aemeasurable
    (continuous_eval_const (2 * t)).aestronglyMeasurable] at hmean
  have ht : (1 / 2 : ℝ≥0) * (2 * t) = t := by ring
  have hmean' : (∫ w, Y (w t) ∂P) = Y x₀.val * Real.exp (-(0 + θA) * (2 * t : ℝ≥0) / 2) := by
    simpa only [twoLocusFavoredHalfPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ht,
      zero_div, zero_mul, add_zero] using hmean
  rw [hInt] at hmean'
  exact (mul_pos hx₀ (Real.exp_pos _)).ne' hmean'.symm

theorem exists_twoLocus_infinite_kl_at_all_times_of_zero_favored_mutation
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} (hzero : πA i₀ = 0)
    {x₀ : gameteSimplex KA KB} (hx₀ : 0 < eval x₀.val (margA (KB := KB) i₀)) :
    ∃ (π : Measure (gameteSimplex KA KB)) (P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary θA θB ρ πA πB i₀ 0 π Q ∧
      IsTwoLocusProcessLaw θA θB ρ πA πB i₀ 0 (Measure.dirac x₀) P ∧
      ∀ t : ℝ≥0, klDiv (twoLocusMarginal P t) π = ∞ := by
  obtain ⟨π, Q, hQ⟩ := exists_isProcessStationary hθA.le hθB hρ hπA0 hπB0 hπA hπB i₀ 0
  obtain ⟨P, hP, _⟩ := existsUnique_isTwoLocusProcessLaw hθA.le hθB hρ
    hπA0 hπB0 hπA hπB i₀ 0 (Measure.dirac x₀)
  exact ⟨π, P, Q, hQ, hP,
    twoLocus_klDiv_top_of_zero_favored_mutation hθA hπB hzero hx₀ hQ hP⟩

end Rhone.Coalescent
