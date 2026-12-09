/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.PolynomialMeanComparison
public import Rhone.Coalescent.LinkedSelection.SelectedTwoLocusMoranConvergence
public import Rhone.Diffusion.TwoLocus.ZeroWeightDrift

/-! # Boundary entropy for selected two-locus mutation -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory MvPolynomial Diffusion Set Filter Topology
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν π : Measure (gameteSimplex KA KB)}
variable {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

private theorem simplexEmbedding :
    MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → Fin KA × Fin KB → ℝ) :=
  MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet

private theorem eval_marginal_map
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (t : ℝ≥0) :
    (twoLocusMarginal P t).map Subtype.val = P.map (fun w => w t) := by
  rw [twoLocusMarginal, simplexEmbedding.map_comap, Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
    isCompact_gameteSimplex.isClosed.measurableSet).2 (hP.mem.mono fun w hw => hw t)

theorem IsTwoLocusProcessLaw.polynomialMean_eq_marginal
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (t : ℝ≥0) :
    twoLocusPolynomialMean P f (t : ℝ) =
      ∫ x : gameteSimplex KA KB, eval x.val f ∂twoLocusMarginal P t := by
  have hc := MvPolynomial.continuous_eval f
  rw [← integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable,
    eval_marginal_map hP t, integral_map (ContinuousMap.measurable_eval t).aemeasurable
      hc.aestronglyMeasurable]
  simp only [twoLocusPolynomialMean, Real.toNNReal_coe]

theorem IsTwoLocusProcessLaw.polynomialMean_eq_initial
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    twoLocusPolynomialMean P f 0 = ∫ x : gameteSimplex KA KB, eval x.val f ∂ν := by
  have h0 : twoLocusMarginal P 0 = ν := by
    rw [twoLocusMarginal, hP.initial, simplexEmbedding.comap_map]
  simpa only [NNReal.coe_zero, h0] using hP.polynomialMean_eq_marginal f 0

private theorem marginal_probability
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (t : ℝ≥0) :
    IsProbabilityMeasure (twoLocusMarginal P t) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
  rw [eval_marginal_map hP t]
  exact (Measure.isProbabilityMeasure_map_iff
    (ContinuousMap.measurable_eval t).aemeasurable).2 inferInstance

theorem IsTwoLocusProcessLaw.polynomial_positive_event_mass_lower
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (a b : ℝ)
    (hf : ∀ x : gameteSimplex KA KB, eval x.val f ∈ Icc (0 : ℝ) 1)
    (hgen : ∀ x : gameteSimplex KA KB, a * eval x.val f ≤
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∧
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ≤ b * eval x.val f) (t : ℝ≥0) :
    Real.exp (a * (t : ℝ)) * (∫ x : gameteSimplex KA KB, eval x.val f ∂ν) ≤
      (twoLocusMarginal P t).real {x | 0 < eval x.val f} := by
  let μ := twoLocusMarginal P t
  let : IsProbabilityMeasure μ := marginal_probability hP t
  let E : Set (gameteSimplex KA KB) := {x | 0 < eval x.val f}
  have hc : Continuous (fun x : gameteSimplex KA KB => eval x.val f) :=
    (MvPolynomial.continuous_eval f).comp continuous_subtype_val
  have hE : MeasurableSet E := (isOpen_lt continuous_const hc).measurableSet
  have hI : Integrable (fun x : gameteSimplex KA KB => eval x.val f) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : gameteSimplex KA KB) :
      eval x.val f ≤ E.indicator (1 : gameteSimplex KA KB → ℝ) x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact (hf x).2
    · rw [indicator_of_notMem hx]
      exact le_of_not_gt hx
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  have h := (hP.polynomialMean_exp_bounds f a b hgen ht).1
  rw [hP.polynomialMean_eq_initial f, hP.polynomialMean_eq_marginal f t] at h
  refine h.trans ?_
  have hJ := integral_mono hI (integrable_const (1 : ℝ) |>.indicator hE) hpoint
  change (∫ x : gameteSimplex KA KB, eval x.val f ∂μ) ≤
    ∫ x, E.indicator (1 : gameteSimplex KA KB → ℝ) x ∂μ at hJ
  rw [integral_indicator_one hE] at hJ
  exact hJ

private theorem zero_polynomial_positive_event
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (a b : ℝ)
    (hf : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val f)
    (hgen : ∀ x : gameteSimplex KA KB, a * eval x.val f ≤
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∧
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ≤ b * eval x.val f)
    (h0 : (∫ x : gameteSimplex KA KB, eval x.val f ∂ν) = 0) (t : ℝ≥0) :
    (twoLocusMarginal P t) {x | 0 < eval x.val f} = 0 := by
  let μ := twoLocusMarginal P t
  let : IsProbabilityMeasure μ := marginal_probability hP t
  have hI : Integrable (fun x : gameteSimplex KA KB => eval x.val f) μ :=
    ((MvPolynomial.continuous_eval f).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  have h := (hP.polynomialMean_exp_bounds f a b hgen ht).2
  rw [hP.polynomialMean_eq_initial f, hP.polynomialMean_eq_marginal f t, h0, mul_zero] at h
  have hzero := le_antisymm h (integral_nonneg hf)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf) hI).1 hzero
  have hm : ∀ᵐ x ∂μ, ¬ 0 < eval x.val f := by
    filter_upwards [hae] with x hx
    exact not_lt_of_ge (le_of_eq hx)
  simpa only [not_not] using ae_iff.mp hm

theorem IsProcessStationary.polynomial_positive_event_null_of_zero_start
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (a b : ℝ)
    (hf : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val f)
    (hgen : ∀ x : gameteSimplex KA KB, a * eval x.val f ≤
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∧
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ≤ b * eval x.val f)
    (x₀ : gameteSimplex KA KB) (hx₀ : eval x₀.val f = 0) :
    π {x | 0 < eval x.val f} = 0 := by
  obtain ⟨κ, hκm, hκ⟩ :=
    twoLocus_processPathKernel_exists hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hκm
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let E : Set (gameteSimplex KA KB) := {x | 0 < eval x.val f}
  have h0 : (∫ x : gameteSimplex KA KB, eval x.val f ∂Measure.dirac x₀) = 0 := by
    rw [integral_dirac _ x₀, hx₀]
  have hzero (t : ℝ≥0) := zero_polynomial_positive_event (hκ x₀) f a b hf hgen h0 t
  have hg := hQ.geometric_marginal_convergence_at_lag hθA hθB hρ hπA0 hπB0 hπA hπB
    (hκ x₀) κ hκ
  let τ := twoLocusSelectedMinorizationLag θA θB σ
  have hle (n : ℕ) : π.real E ≤ (1 / 2 : ℝ) ^ n := by
    have h := hg.1 n (n • τ) le_rfl E
    have he : (twoLocusMarginal (κ x₀) (n • τ)).real E = 0 := by
      rw [Measure.real_def, hzero (n • τ), ENNReal.toReal_zero]
    rwa [he, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ π.real E from ENNReal.toReal_nonneg)] at h
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : π.real E = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right (measure_ne_top _ _)

theorem IsProcessStationary.zero_weight_A_event_null
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (a : Fin KA) (ha : πA a = 0) :
    π {x | 0 < eval x.val (margA (KB := KB) a)} = 0 := by
  let x₀ : gameteSimplex KA KB :=
    ⟨fun g => πA g.1 * πB g.2, prod_mem_gameteSimplex hπA0 hπB0 hπA hπB⟩
  apply hQ.polynomial_positive_event_null_of_zero_start hθA hθB hρ hπA0 hπB0 hπA hπB
    (margA (KB := KB) a) (-(θA + |σ|)) (|σ| - θA)
    (fun x => (eval_margA_mem_unitInterval x a).1)
    (eval_twoLocusGenerator_margA_zero_weight_bounds πA hπB i₀ a σ ha) x₀
  simp [x₀, margA, ha]

theorem IsProcessStationary.zero_weight_B_event_null
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (b : Fin KB) (hb : πB b = 0) :
    π {x | 0 < eval x.val (margB (KA := KA) b)} = 0 := by
  let x₀ : gameteSimplex KA KB :=
    ⟨fun g => πA g.1 * πB g.2, prod_mem_gameteSimplex hπA0 hπB0 hπA hπB⟩
  apply hQ.polynomial_positive_event_null_of_zero_start hθA hθB hρ hπA0 hπB0 hπA hπB
    (margB (KA := KA) b) (-(θB + |σ|)) (|σ| - θB)
    (fun x => (eval_margB_mem_unitInterval x b).1)
    (eval_twoLocusGenerator_margB_zero_weight_bounds πB hπA i₀ b σ hb) x₀
  simp [x₀, margB, hb]

theorem IsTwoLocusProcessLaw.zero_weight_A_event_mass_lower
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hπB : ∑ j, πB j = 1) (a : Fin KA) (ha : πA a = 0) (t : ℝ≥0) :
    Real.exp (-(θA + |σ|) * (t : ℝ)) *
      (∫ x : gameteSimplex KA KB, eval x.val (margA (KB := KB) a) ∂ν) ≤
      (twoLocusMarginal P t).real {x | 0 < eval x.val (margA (KB := KB) a)} :=
  hP.polynomial_positive_event_mass_lower (margA (KB := KB) a) (-(θA + |σ|)) (|σ| - θA)
    (fun x => eval_margA_mem_unitInterval x a)
    (eval_twoLocusGenerator_margA_zero_weight_bounds πA hπB i₀ a σ ha) t

theorem IsTwoLocusProcessLaw.zero_weight_B_event_mass_lower
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (b : Fin KB) (hb : πB b = 0) (t : ℝ≥0) :
    Real.exp (-(θB + |σ|) * (t : ℝ)) *
      (∫ x : gameteSimplex KA KB, eval x.val (margB (KA := KA) b) ∂ν) ≤
      (twoLocusMarginal P t).real {x | 0 < eval x.val (margB (KA := KA) b)} :=
  hP.polynomial_positive_event_mass_lower (margB (KA := KA) b) (-(θB + |σ|)) (|σ| - θB)
    (fun x => eval_margB_mem_unitInterval x b)
    (eval_twoLocusGenerator_margB_zero_weight_bounds πB hπA i₀ b σ hb) t

def twoLocusActiveAlleleFace (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) :
    Set (gameteSimplex KA KB) :=
  {x | (∀ i, πA i = 0 → eval x.val (margA (KB := KB) i) = 0) ∧
       (∀ j, πB j = 0 → eval x.val (margB (KA := KA) j) = 0)}

private theorem eval_eq_zero_ae_of_positive_event_null
    (μ : Measure (gameteSimplex KA KB)) (f : MvPolynomial (Fin KA × Fin KB) ℝ)
    (h0 : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val f)
    (h : μ {x | 0 < eval x.val f} = 0) :
    ∀ᵐ x ∂μ, eval x.val f = 0 := by
  have hae : ∀ᵐ x : gameteSimplex KA KB ∂μ, ¬ 0 < eval x.val f := by
    apply ae_iff.mpr
    simpa only [not_not] using h
  filter_upwards [hae] with x hx
  exact le_antisymm (le_of_not_gt hx) (h0 x)

theorem IsProcessStationary.activeAlleleFace_ae
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ x ∂π, x ∈ twoLocusActiveAlleleFace πA πB := by
  have hA (a : Fin KA) : ∀ᵐ x : gameteSimplex KA KB ∂π,
      πA a = 0 → eval x.val (margA (KB := KB) a) = 0 := by
    by_cases ha : πA a = 0
    · exact (eval_eq_zero_ae_of_positive_event_null π (margA (KB := KB) a)
        (fun x => (eval_margA_mem_unitInterval x a).1)
        (hQ.zero_weight_A_event_null hθA hθB hρ hπA0 hπB0 hπA hπB a ha)).mono
          fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (ha h).elim
  have hB (b : Fin KB) : ∀ᵐ x : gameteSimplex KA KB ∂π,
      πB b = 0 → eval x.val (margB (KA := KA) b) = 0 := by
    by_cases hb : πB b = 0
    · exact (eval_eq_zero_ae_of_positive_event_null π (margB (KA := KA) b)
        (fun x => (eval_margB_mem_unitInterval x b).1)
        (hQ.zero_weight_B_event_null hθA hθB hρ hπA0 hπB0 hπA hπB b hb)).mono
          fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hb h).elim
  exact (eventually_all.mpr hA).and (eventually_all.mpr hB)

private theorem initial_probability
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) : IsProbabilityMeasure ν := by
  rw [← show twoLocusMarginal P 0 = ν from by
    rw [twoLocusMarginal, hP.initial, simplexEmbedding.comap_map]]
  exact marginal_probability hP 0

private theorem initial_zero_ae_of_later_positive_event_null
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (a b : ℝ)
    (hf : ∀ x : gameteSimplex KA KB, eval x.val f ∈ Icc (0 : ℝ) 1)
    (hgen : ∀ x : gameteSimplex KA KB, a * eval x.val f ≤
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∧
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ≤ b * eval x.val f)
    (t : ℝ≥0) (ht : (twoLocusMarginal P t) {x | 0 < eval x.val f} = 0) :
    ∀ᵐ x ∂ν, eval x.val f = 0 := by
  let : IsProbabilityMeasure ν := initial_probability hP
  have h := hP.polynomial_positive_event_mass_lower f a b hf hgen t
  rw [Measure.real_def, ht, ENNReal.toReal_zero] at h
  have hnonneg : 0 ≤ ∫ x : gameteSimplex KA KB, eval x.val f ∂ν :=
    integral_nonneg fun x => (hf x).1
  have hnonpos : (∫ x : gameteSimplex KA KB, eval x.val f ∂ν) ≤ 0 := by
    by_contra! hp
    exact (mul_pos (Real.exp_pos _) hp).not_ge h
  have hI : Integrable (fun x : gameteSimplex KA KB => eval x.val f) ν :=
    ((MvPolynomial.continuous_eval f).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => (hf x).1) hI).1
    (le_antisymm hnonpos hnonneg)

theorem IsTwoLocusProcessLaw.marginal_activeAlleleFace_ae
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hν : ∀ᵐ x ∂ν, x ∈ twoLocusActiveAlleleFace πA πB) (t : ℝ≥0) :
    ∀ᵐ x ∂twoLocusMarginal P t, x ∈ twoLocusActiveAlleleFace πA πB := by
  have hA (a : Fin KA) : ∀ᵐ x : gameteSimplex KA KB ∂twoLocusMarginal P t,
      πA a = 0 → eval x.val (margA (KB := KB) a) = 0 := by
    by_cases ha : πA a = 0
    · have h0 : (∫ x : gameteSimplex KA KB, eval x.val (margA (KB := KB) a) ∂ν) = 0 :=
        integral_eq_zero_of_ae (hν.mono fun _ hx => hx.1 a ha)
      have hNull := zero_polynomial_positive_event hP
        (margA (KB := KB) a) (-(θA + |σ|)) (|σ| - θA)
        (fun x => (eval_margA_mem_unitInterval x a).1)
        (eval_twoLocusGenerator_margA_zero_weight_bounds πA hπB i₀ a σ ha) h0 t
      exact (eval_eq_zero_ae_of_positive_event_null (twoLocusMarginal P t) (margA (KB := KB) a)
        (fun x => (eval_margA_mem_unitInterval x a).1) hNull).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (ha h).elim
  have hB (b : Fin KB) : ∀ᵐ x : gameteSimplex KA KB ∂twoLocusMarginal P t,
      πB b = 0 → eval x.val (margB (KA := KA) b) = 0 := by
    by_cases hb : πB b = 0
    · have h0 : (∫ x : gameteSimplex KA KB, eval x.val (margB (KA := KA) b) ∂ν) = 0 :=
        integral_eq_zero_of_ae (hν.mono fun _ hx => hx.2 b hb)
      have hNull := zero_polynomial_positive_event hP
        (margB (KA := KA) b) (-(θB + |σ|)) (|σ| - θB)
        (fun x => (eval_margB_mem_unitInterval x b).1)
        (eval_twoLocusGenerator_margB_zero_weight_bounds πB hπA i₀ b σ hb) h0 t
      exact (eval_eq_zero_ae_of_positive_event_null (twoLocusMarginal P t) (margB (KA := KA) b)
        (fun x => (eval_margB_mem_unitInterval x b).1) hNull).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hb h).elim
  exact (eventually_all.mpr hA).and (eventually_all.mpr hB)

theorem IsTwoLocusProcessLaw.activeAlleleFace_compl_null_iff
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (t : ℝ≥0) :
    (twoLocusMarginal P t) (twoLocusActiveAlleleFace πA πB)ᶜ = 0 ↔
      ν (twoLocusActiveAlleleFace πA πB)ᶜ = 0 := by
  constructor
  · intro ht
    have hA (a : Fin KA) : ∀ᵐ x : gameteSimplex KA KB ∂ν,
        πA a = 0 → eval x.val (margA (KB := KB) a) = 0 := by
      by_cases ha : πA a = 0
      · have hNull : (twoLocusMarginal P t) {x | 0 < eval x.val (margA (KB := KB) a)} = 0 := by
          apply measure_mono_null _ ht
          intro x hx hFac
          exact (show 0 < eval x.val (margA (KB := KB) a) from hx).ne' (hFac.1 a ha)
        exact (initial_zero_ae_of_later_positive_event_null hP
          (margA (KB := KB) a) (-(θA + |σ|)) (|σ| - θA) (fun x => eval_margA_mem_unitInterval x a)
          (eval_twoLocusGenerator_margA_zero_weight_bounds πA hπB i₀ a σ ha) t hNull).mono
            fun _ hx _ => hx
      · exact Eventually.of_forall fun _ h => (ha h).elim
    have hB (b : Fin KB) : ∀ᵐ x : gameteSimplex KA KB ∂ν,
        πB b = 0 → eval x.val (margB (KA := KA) b) = 0 := by
      by_cases hb : πB b = 0
      · have hNull : (twoLocusMarginal P t) {x | 0 < eval x.val (margB (KA := KA) b)} = 0 := by
          apply measure_mono_null _ ht
          intro x hx hFac
          exact (show 0 < eval x.val (margB (KA := KA) b) from hx).ne' (hFac.2 b hb)
        exact (initial_zero_ae_of_later_positive_event_null hP
          (margB (KA := KA) b) (-(θB + |σ|)) (|σ| - θB) (fun x => eval_margB_mem_unitInterval x b)
          (eval_twoLocusGenerator_margB_zero_weight_bounds πB hπA i₀ b σ hb) t hNull).mono
            fun _ hx _ => hx
      · exact Eventually.of_forall fun _ h => (hb h).elim
    have hFace : ∀ᵐ x ∂ν, x ∈ twoLocusActiveAlleleFace πA πB :=
      (eventually_all.mpr hA).and (eventually_all.mpr hB)
    exact ae_iff.mp hFace
  · intro hν
    exact ae_iff.mp (hP.marginal_activeAlleleFace_ae hπA hπB (ae_iff.mpr hν) t)

theorem IsProcessStationary.klDiv_top_of_initial_activeAlleleFace_compl
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hν : ν (twoLocusActiveAlleleFace πA πB)ᶜ ≠ 0) (t : ℝ≥0) :
    klDiv (twoLocusMarginal P t) π = ∞ := by
  apply klDiv_of_not_ac
  intro hAC
  have hNull := ae_iff.mp (hQ.activeAlleleFace_ae hθA hθB hρ hπA0 hπB0 hπA hπB)
  exact hν ((hP.activeAlleleFace_compl_null_iff hπA hπB t).1 (hAC hNull))

theorem mem_twoLocusActiveAlleleFace_iff_coordinates
    (x : gameteSimplex KA KB) :
    x ∈ twoLocusActiveAlleleFace πA πB ↔
      ∀ g, πA g.1 = 0 ∨ πB g.2 = 0 → x.val g = 0 := by
  constructor
  · intro h g hg
    rcases hg with ha | hb
    · have hzero : ∑ j, x.val (g.1, j) = 0 := by
        simpa only [margA, map_sum, eval_X] using h.1 g.1 ha
      have hle : x.val g ≤ ∑ j, x.val (g.1, j) :=
        Finset.single_le_sum (f := fun j => x.val (g.1, j))
          (fun j _ => x.property.1 (g.1, j)) (Finset.mem_univ g.2)
      exact le_antisymm (hzero ▸ hle) (x.property.1 g)
    · have hzero : ∑ i, x.val (i, g.2) = 0 := by
        simpa only [margB, map_sum, eval_X] using h.2 g.2 hb
      have hle : x.val g ≤ ∑ i, x.val (i, g.2) :=
        Finset.single_le_sum (f := fun i => x.val (i, g.2))
          (fun i _ => x.property.1 (i, g.2)) (Finset.mem_univ g.1)
      exact le_antisymm (hzero ▸ hle) (x.property.1 g)
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · simp only [margA, map_sum, eval_X]
      exact Finset.sum_eq_zero fun j _ => h (a, j) (Or.inl ha)
    · simp only [margB, map_sum, eval_X]
      exact Finset.sum_eq_zero fun i _ => h (i, b) (Or.inr hb)

theorem isClosed_twoLocusActiveAlleleFace (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) :
    IsClosed (twoLocusActiveAlleleFace πA πB) := by
  have h : twoLocusActiveAlleleFace πA πB =
      ⋂ g : Fin KA × Fin KB, {x : gameteSimplex KA KB |
        πA g.1 = 0 ∨ πB g.2 = 0 → x.val g = 0} := by
    ext x
    simp only [mem_twoLocusActiveAlleleFace_iff_coordinates, mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  apply isClosed_iInter
  intro g
  by_cases hg : πA g.1 = 0 ∨ πB g.2 = 0
  · have h : Continuous (fun x : gameteSimplex KA KB => x.val g) :=
      (continuous_apply g).comp continuous_subtype_val
    simpa only [hg, true_implies] using isClosed_eq h (continuous_const (y := (0 : ℝ)))
  · simp [hg]

theorem IsTwoLocusProcessLaw.path_activeAlleleFace_ae
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hν : ∀ᵐ x ∂ν, x ∈ twoLocusActiveAlleleFace πA πB) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Subtype.val '' (twoLocusActiveAlleleFace πA πB) := by
  let F : Set (Fin KA × Fin KB → ℝ) := Subtype.val '' (twoLocusActiveAlleleFace πA πB)
  have hF : IsClosed F :=
    ((isClosed_twoLocusActiveAlleleFace πA πB).isCompact.image continuous_subtype_val).isClosed
  have hFixed (t : ℝ≥0) : ∀ᵐ w ∂P, w t ∈ F := by
    apply (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable hF.measurableSet).1
    rw [← eval_marginal_map hP t]
    apply (ae_map_iff (measurable_subtype_coe.aemeasurable) hF.measurableSet).2
    exact (hP.marginal_activeAlleleFace_ae hπA hπB hν t).mono fun x hx =>
      Set.mem_image_of_mem Subtype.val hx
  let d := TopologicalSpace.denseSeq (ℝ≥0)
  have hdense : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hDae : ∀ᵐ w ∂P, ∀ n : ℕ, w (d n) ∈ F :=
    ae_all_iff.2 fun n => hFixed (d n)
  filter_upwards [hDae] with w hw t
  have hsub : range d ⊆ w ⁻¹' F := Set.range_subset_iff.mpr hw
  have hsup := closure_minimal hsub (hF.preimage w.continuous)
  rw [hdense.closure_eq] at hsup
  exact hsup (mem_univ t)

end Rhone.Coalescent
