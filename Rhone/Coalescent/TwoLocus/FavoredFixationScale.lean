/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.FixedFaceMixtureConvergence
public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.KimuraScaleGeometry

/-! # Exact scale law for favored-allele fixation -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped NNReal BoundedContinuousFunction

variable {KA KB : ℕ} {θB ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

local notation "Path" => C(ℝ≥0, Fin KA × Fin KB → ℝ)
local notation "fav" => (margA (KB := KB) i₀)
local notation "scale" => kimuraFixationFn (σ / 2)

private theorem favored_scale_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    scale y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨_, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry (σ / 2)
  have hh := hgeo y hy
  constructor
  · exact (mul_nonneg hm.le hy.1).trans hh.2.2.1
  · linarith only [hh.2.2.2.2.1, mul_nonneg hm.le (sub_nonneg.mpr hy.2)]

private theorem IsTwoLocusProcessLaw.integrable_favored_scale
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) (t : ℝ≥0) :
    Integrable (fun w => scale (eval (w t) fav)) P := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hc : Continuous (fun w : Path => scale (eval (w t) fav)) :=
    (kimuraFixationFn_geometry (σ / 2)).1.continuous.comp
      ((MvPolynomial.continuous_eval fav).comp (continuous_eval_const t))
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [hP.mem] with w hw
  have h := favored_scale_mem_Icc (σ := σ) (eval_margA_mem_unitInterval ⟨w t, hw t⟩ i₀)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

private theorem IsTwoLocusProcessLaw.favored_scale_mean_eq_point
    (x : gameteSimplex KA KB)
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) P)
    (hπB : ∑ j, πB j = 1) (t : ℝ≥0) :
    (∫ w, scale (eval (w t) fav) ∂P) = scale (eval x.val fav) := by
  let V : Path → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath i₀
  have hV : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun w : Path => eval (w ((1 / 2 : ℝ≥0) * u)) fav)
    exact (MvPolynomial.continuous_eval fav).measurable.comp (ContinuousMap.measurable_eval _)
  have hInit : ∀ᵐ w ∂P, w 0 = x.val := by
    apply (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable
      (measurableSet_singleton x.val)).1
    rw [hP.initial, Measure.map_dirac' measurable_subtype_coe]
    exact (ae_dirac_iff (measurableSet_singleton x.val)).2 rfl
  let η := P.map V
  have hScalar : IsWrightFisherSelectionMutationDiffusionLaw (σ / 2) 0 0 (eval x.val fav) η := by
    simpa only [zero_mul, twoLocusFavoredHalfLaw] using
      twoLocus_favoredMarginal_half hπB ⟨hP.isProbabilityMeasure, hInit, hP.mem, hP.martingale⟩
  let : IsProbabilityMeasure η := hScalar.isProbabilityMeasure
  have hSmooth := (kimuraFixationFn_geometry (σ / 2)).1
  have hGen (y : ℝ) : wfSelectionMutationGenerator (σ / 2) 0 0 scale y = 0 := by
    calc
      _ = wfGeneratorSel (σ / 2) scale y := by
        unfold wfSelectionMutationGenerator wfGeneratorSel
        ring
      _ = 0 := wfGeneratorSel_kimuraFixationFn (σ / 2) y
  have hI (s : ℝ≥0) : Integrable (fun v : C(ℝ≥0, ℝ) => scale (v s)) η := by
    refine Integrable.of_bound (hSmooth.continuous.comp
      (continuous_eval_const s)).aestronglyMeasurable 1 ?_
    filter_upwards [hScalar.mem] with v hv
    have h := favored_scale_mem_Icc (σ := σ) (hv s)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hM := hScalar.martingale_contDiff hSmooth 0 (2 * t) (by positivity) 0 Fin.elim0
    (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
  simp only [hGen, intervalIntegral.integral_zero, sub_zero,
    BoundedContinuousFunction.const_apply, mul_one] at hM
  rw [integral_sub (hI _) (hI 0)] at hM
  have hStart : (∫ v : C(ℝ≥0, ℝ), scale (v (0 : ℝ≥0)) ∂η) = scale (eval x.val fav) := by
    rw [integral_congr_ae (hScalar.start.mono fun v hv => congrArg scale hv)]
    simp
  have hT : (∫ v : C(ℝ≥0, ℝ), scale (v (2 * t)) ∂η) = scale (eval x.val fav) := by
    linarith only [hM, hStart]
  have hmapped : AEStronglyMeasurable (fun v : C(ℝ≥0, ℝ) => scale (v (2 * t))) (P.map V) :=
    (hI (2 * t)).aestronglyMeasurable
  rw [show η = P.map V from rfl, integral_map hV.aemeasurable hmapped] at hT
  have hClock : (1 / 2 : ℝ≥0) * (2 * t) = t := by ring
  change (∫ w, scale (eval (w ((1 / 2 : ℝ≥0) * (2 * t))) fav) ∂P) = _ at hT
  rwa [hClock] at hT

theorem IsTwoLocusProcessLaw.favored_scale_mean_eq_initial
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (t : ℝ≥0) :
    (∫ w, scale (eval (w t) fav) ∂P) =
      ∫ x : gameteSimplex KA KB, scale (eval x.val fav) ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure ν := ⟨by
    have he := congrArg (fun μ : Measure (Fin KA × Fin KB → ℝ) => μ Set.univ) hP.initial
    rw [Measure.map_apply (ContinuousMap.measurable_eval 0) MeasurableSet.univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ] at he
    exact he.symm⟩
  obtain ⟨κ, hMarkov, hκ⟩ :=
    twoLocus_processPathKernel_exists le_rfl hθB hρ hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  have hEq := hP.unique (IsTwoLocusProcessLaw.of_pathKernel κ hκ)
  let f (w : Path) := scale (eval (w t) fav)
  have hf : Integrable f P := hP.integrable_favored_scale t
  rw [hEq, Measure.comp_eq_comp_const_apply] at hf
  change (∫ w, f w ∂P) = _
  rw [hEq, Measure.comp_eq_comp_const_apply]
  rw [Kernel.integral_comp hf, Kernel.const_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (hκ x).favored_scale_mean_eq_point x hπB t

private theorem eval_favored_scale_on_fixedAFace
    (x : gameteSimplex KA KB) (a : Fin KA) (hx : x ∈ twoLocusFixedAFace a) :
    scale (eval x.val fav) = if i₀ = a then 1 else 0 := by
  have hZero (j : Fin KA) (hj : j ≠ a) : eval x.val (margA (KB := KB) j) = 0 := by
    simp [margA, show ∀ k, x.val (j, k) = 0 from hx j hj]
  by_cases hi : i₀ = a
  · subst a
    have hSum := sum_eval_margA x.property.2
    rw [sum_eq_single i₀ (fun j _ hj => hZero j hj)
      (fun h => (h (Finset.mem_univ i₀)).elim)] at hSum
    rw [hSum, kimuraFixationFn_one, ite_eq_left rfl]
  · rw [hZero i₀ hi, kimuraFixationFn_zero, ite_eq_right hi]

private theorem IsTwoLocusProcessLaw.eventually_eval_favored_scale_indicator
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      scale (eval (w (n : ℝ≥0)) fav) =
        (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀)).indicator
          (fun _ => (1 : ℝ)) w := by
  filter_upwards [hP.eventually_forever_fixedA_of_zero_mutation hθB hρ hπA0 hπB0 hπA hπB] with w hw
  obtain ⟨m, a, ha⟩ := hw
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
  obtain ⟨x, hx, he⟩ := ha ((n : ℝ≥0) - m)
  rw [add_tsub_cancel_of_le hmn] at he
  rw [← he, eval_favored_scale_on_fixedAFace x a hx]
  by_cases h : i₀ = a
  · subst a
    rw [ite_eq_left rfl, indicator_of_mem
      (show w ∈ twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀) from ⟨m, ha⟩)]
  · have hnot : w ∉ twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀) := by
      rintro ⟨k, hk⟩
      obtain ⟨v, hv, hvEq⟩ := ha (k : ℝ≥0)
      obtain ⟨u, hu, huEq⟩ := hk (m : ℝ≥0)
      rw [add_comm] at huEq
      have huEqV : u = v := Subtype.ext (huEq.trans hvEq.symm)
      exact (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace h))
        hu (huEqV.symm ▸ hv)
    rw [ite_eq_right h, indicator_of_notMem hnot]

theorem IsTwoLocusProcessLaw.favored_fixedAFace_weight_eq_scale
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀)) =
      ∫ x : gameteSimplex KA KB, scale (eval x.val fav) ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E := twoLocusEventuallyInAlleleFace (twoLocusFixedAFace (KB := KB) i₀)
  have hE : MeasurableSet E :=
    measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedAFace i₀)
  have h := hP.eventually_eval_favored_scale_indicator hθB hρ hπA0 hπB0 hπA hπB
  have hc (n : ℕ) : Continuous (fun w : Path => scale (eval (w (n : ℝ≥0)) fav)) :=
    (kimuraFixationFn_geometry (σ / 2)).1.continuous.comp
      ((MvPolynomial.continuous_eval fav).comp (continuous_eval_const _))
  have hLim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (n : ℕ) (w : Path) => scale (eval (w (n : ℝ≥0)) fav)) (fun _ => (1 : ℝ))
    (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
    (fun n => hP.mem.mono fun w hw => by
      have hb := favored_scale_mem_Icc (σ := σ)
        (eval_margA_mem_unitInterval ⟨w (n : ℝ≥0), hw (n : ℝ≥0)⟩ i₀)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2)
    (h.mono fun _ hw => (tendsto_congr' hw).2 tendsto_const_nhds)
  change Tendsto (fun n : ℕ => ∫ w, scale (eval (w (n : ℝ≥0)) fav) ∂P) atTop
    (𝓝 (∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂P)) at hLim
  simp_rw [hP.favored_scale_mean_eq_initial hθB hρ hπA0 hπB0 hπA hπB] at hLim
  rw [integral_indicator_const _ hE, smul_eq_mul, mul_one] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

theorem IsTwoLocusProcessLaw.favored_fixedAFace_weight_eq_exponential
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ) (hσ : σ ≠ 0)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀)) =
      ∫ x : gameteSimplex KA KB,
        (1 - Real.exp (-(σ * eval x.val fav))) / (1 - Real.exp (-σ)) ∂ν := by
  rw [hP.favored_fixedAFace_weight_eq_scale hθB hρ hπA0 hπB0 hπA hπB]
  have hhalf : σ / 2 ≠ 0 := div_ne_zero hσ (by norm_num)
  simp only [kimuraFixationFn_of_ne hhalf, kimuraFixation]
  rw [show (2 : ℝ) * (σ / 2) = σ by ring]

theorem IsTwoLocusProcessLaw.favored_fixedAFace_weight_eq_scale_of_point
    (x : gameteSimplex KA KB)
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace i₀)) =
      scale (eval x.val fav) := by
  rw [hP.favored_fixedAFace_weight_eq_scale hθB hρ hπA0 hπB0 hπA hπB, integral_dirac]

end Rhone.Coalescent
