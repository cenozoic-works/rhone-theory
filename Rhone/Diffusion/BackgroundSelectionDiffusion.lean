/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Mutation.Diversity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Background selection in the Wright–Fisher diffusion

In the equal-effect mutation-class coalescent approximation without recombination, the effective
population size is `N * exp (-u / (2 * s * h))`. Under this effective size, the neutral locus
evolves as a neutral Wright–Fisher diffusion sped up by `exp (u / (2 * s * h))`, yielding strictly
faster heterozygosity decay and strictly reduced stationary diversity under recurrent mutation.

Source: durrett2008, sec. 6.3, Theorem 6.7, p. 211 and eq. (6.19), p. 212. -/

@[expose] public section

namespace Rhone.Diffusion

open Filter MeasureTheory Polynomial Set Topology
open scoped NNReal BoundedContinuousFunction

/-- Effective population size factor `f₀ = exp (-u / (2 * s * h))` under background selection. -/
noncomputable def bgsEffectiveFactor (u s h : ℝ) : ℝ :=
  Real.exp (-(u / (2 * s * h)))

theorem bgsEffectiveFactor_pos (u s h : ℝ) : 0 < bgsEffectiveFactor u s h :=
  Real.exp_pos _

theorem bgsEffectiveFactor_lt_one {u s h : ℝ} (hu : 0 < u) (hs : 0 < s) (hh : 0 < h) :
    bgsEffectiveFactor u s h < 1 := by
  unfold bgsEffectiveFactor
  rw [Real.exp_lt_one_iff]
  exact neg_neg_of_pos (div_pos hu (by positivity))

/-- Drift speed-up factor `1 / f₀ = exp (u / (2 * s * h))` as a nonnegative real. -/
noncomputable def bgsSpeedFactor (u s h : ℝ) : ℝ≥0 :=
  ⟨Real.exp (u / (2 * s * h)), (Real.exp_pos _).le⟩

theorem bgsSpeedFactor_pos (u s h : ℝ) : 0 < (bgsSpeedFactor u s h : ℝ) :=
  Real.exp_pos _

theorem bgsSpeedFactor_mul_effective (u s h : ℝ) :
    (bgsSpeedFactor u s h : ℝ) * bgsEffectiveFactor u s h = 1 := by
  change Real.exp (u / (2 * s * h)) * Real.exp (-(u / (2 * s * h))) = 1
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem bgsSpeedFactor_gt_one {u s h : ℝ} (hu : 0 < u) (hs : 0 < s) (hh : 0 < h) :
    1 < (bgsSpeedFactor u s h : ℝ) := by
  change 1 < Real.exp (u / (2 * s * h))
  rw [Real.one_lt_exp_iff]
  exact div_pos hu (by positivity)

/-- Time-changed path `t ↦ w (exp (u / (2 * s * h)) * t)` at effective size `N * f₀`. -/
noncomputable def bgsTimeChangePath (u s h : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun t : ℝ≥0 => bgsSpeedFactor u s h * t, continuous_const.mul continuous_id⟩

private theorem continuous_bgsTimeChangePath (u s h : ℝ) :
    Continuous (bgsTimeChangePath u s h) :=
  ContinuousMap.continuous_precomp _

/-- Pushforward diffusion law under the background-selection effective-size time change. -/
noncomputable def bgsDiffusionLaw (u s h : ℝ) (P : Measure C(ℝ≥0, ℝ)) :
    Measure C(ℝ≥0, ℝ) :=
  P.map (bgsTimeChangePath u s h)

/-- Neutral Wright–Fisher generator with effective size `N * exp (-u / (2 * s * h))` and
unchanged mutation rates `θ₁`, `θ₂`. -/
noncomputable def bgsDiffusionGenerator (u s h θ₁ θ₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (bgsSpeedFactor u s h : ℝ) * wfGenerator f x +
    ((θ₁ * (1 - x) - θ₂ * x) / 2) * deriv f x

theorem bgsDiffusionGenerator_eq_scaled (u s h θ₁ θ₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bgsDiffusionGenerator u s h θ₁ θ₂ f x =
      (bgsSpeedFactor u s h : ℝ) *
        wfSelectionMutationGenerator 0 (bgsEffectiveFactor u s h * θ₁)
          (bgsEffectiveFactor u s h * θ₂) f x := by
  have hm := bgsSpeedFactor_mul_effective u s h
  unfold bgsDiffusionGenerator wfSelectionMutationGenerator
  have h1 : (bgsSpeedFactor u s h : ℝ) * (bgsEffectiveFactor u s h * θ₁) = θ₁ := by
    rw [← mul_assoc, hm, one_mul]
  have h2 : (bgsSpeedFactor u s h : ℝ) * (bgsEffectiveFactor u s h * θ₂) = θ₂ := by
    rw [← mul_assoc, hm, one_mul]
  calc
    (bgsSpeedFactor u s h : ℝ) * wfGenerator f x +
        ((θ₁ * (1 - x) - θ₂ * x) / 2) * deriv f x
        = (bgsSpeedFactor u s h : ℝ) * wfGenerator f x +
            (((bgsSpeedFactor u s h : ℝ) * (bgsEffectiveFactor u s h * θ₁) * (1 - x) -
              (bgsSpeedFactor u s h : ℝ) * (bgsEffectiveFactor u s h * θ₂) * x) / 2) *
              deriv f x := by rw [h1, h2]
    _ = _ := by ring

/-- Time-changing a neutral Wright–Fisher diffusion with rescaled mutation parameters
`(f₀ * θ₁, f₀ * θ₂)` by `1 / f₀ = exp (u / (2 * s * h))` yields a solution to the neutral
martingale problem at effective size `N * f₀` with unchanged mutation drift. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.toBGSDiffusionLaw
    {u s h θ₁ θ₂ x₀ : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0
      (bgsEffectiveFactor u s h * θ₁) (bgsEffectiveFactor u s h * θ₂) x₀ P) :
    IsMartingaleSolution (bgsDiffusionGenerator u s h θ₁ θ₂)
      polynomialFunctions (Set.Icc 0 1) x₀ (bgsDiffusionLaw u s h P) := by
  let c : ℝ≥0 := bgsSpeedFactor u s h
  have hc : Continuous (bgsTimeChangePath u s h) := continuous_bgsTimeChangePath u s h
  have hcpos : (0 : ℝ) < (c : ℝ) := bgsSpeedFactor_pos u s h
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr
      hP.isProbabilityMeasure, ?_, ?_, ?_⟩
  · have hmeas : MeasurableSet {v : C(ℝ≥0, ℝ) | v 0 = x₀} :=
      isClosed_eq (continuous_eval_const 0) continuous_const |>.measurableSet
    apply (ae_map_iff hc.measurable.aemeasurable hmeas).2
    filter_upwards [hP.start] with w hw
    change w (c * 0) = x₀
    simpa only [mul_zero] using hw
  · have hmeas : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, v t ∈ Set.Icc (0 : ℝ) 1} := by
      have he : {v : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, v t ∈ Set.Icc (0 : ℝ) 1} =
          ⋂ t : ℝ≥0, (fun v : C(ℝ≥0, ℝ) => v t) ⁻¹' Set.Icc (0 : ℝ) 1 := by
        ext v
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [he]
      exact (isClosed_iInter fun t : ℝ≥0 =>
        isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hc.measurable.aemeasurable hmeas).2
    filter_upwards [hP.mem] with w hw t
    exact hw (c * t)
  · rintro _ ⟨p, rfl⟩ a b hab k r hr g
    let f : ℝ → ℝ := fun y => p.eval y
    let A : ℝ → ℝ := bgsDiffusionGenerator u s h θ₁ θ₂ f
    let B : ℝ → ℝ := wfSelectionMutationGenerator 0
      (bgsEffectiveFactor u s h * θ₁) (bgsEffectiveFactor u s h * θ₂) f
    have hA : Continuous A := by
      have heq : A = fun z => (c : ℝ) * (z * (1 - z) / 2 * (derivative (derivative p)).eval z) +
          ((θ₁ * (1 - z) - θ₂ * z) / 2) * (derivative p).eval z := by
        funext z
        simp only [A, bgsDiffusionGenerator, f, wfGenerator_eval, Polynomial.deriv, c]
      rw [heq]
      fun_prop
    have hint (w : C(ℝ≥0, ℝ)) :
        (∫ τ in (a : ℝ)..b, A (w (c * τ.toNNReal))) =
          ∫ τ in ((c * a : ℝ≥0) : ℝ)..((c * b : ℝ≥0) : ℝ), B (w τ.toNNReal) := by
      have hpt (τ : ℝ) : A (w (c * τ.toNNReal)) = (c : ℝ) * B (w (((c : ℝ) * τ).toNNReal)) := by
        have hn : ((c : ℝ) * τ).toNNReal = c * τ.toNNReal := by
          rw [Real.toNNReal_mul hcpos.le, Real.toNNReal_coe]
        rw [hn]
        exact bgsDiffusionGenerator_eq_scaled u s h θ₁ θ₂ f (w (c * τ.toNNReal))
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun z => B (w z.toNNReal)) hcpos.ne']
      simp only [smul_eq_mul, NNReal.coe_mul]
      field_simp [hcpos.ne']
    let D : C(ℝ≥0, ℝ) → ℝ := fun v =>
      (f (v b) - f (v a) - ∫ τ in (a : ℝ)..b, A (v τ.toNNReal)) * g (fun j => v (r j))
    have hDc : Continuous D := by
      have hj : Continuous fun z : C(ℝ≥0, ℝ) × ℝ => A (z.1 z.2.toNNReal) :=
        hA.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      exact (((p.continuous.comp (continuous_eval_const b)).sub
        (p.continuous.comp (continuous_eval_const a))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
        (g.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ v, D v ∂P.map (bgsTimeChangePath u s h)) = 0
    rw [integral_map hc.measurable.aemeasurable hDc.aestronglyMeasurable]
    have hm := hP.martingale f ⟨p, rfl⟩ (c * a) (c * b)
      (mul_le_mul_of_nonneg_left hab c.property) k (fun j => c * r j)
      (fun j => mul_le_mul_of_nonneg_left (hr j) c.property) g
    calc
      (∫ w, D (bgsTimeChangePath u s h w) ∂P) =
          ∫ w, (f (w (c * b)) - f (w (c * a)) -
            ∫ τ in ((c * a : ℝ≥0) : ℝ)..((c * b : ℝ≥0) : ℝ), B (w τ.toNNReal)) *
              g (fun j => w (c * r j)) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        change (f (w (c * b)) - f (w (c * a)) - ∫ τ in (a : ℝ)..b, A (w (c * τ.toNNReal))) *
          g (fun j => w (c * r j)) = _
        rw [hint w]
      _ = 0 := hm

/-- Exact neutral heterozygosity decay under the background-selection time-changed diffusion. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.bgs_neutral_heterozygosity_decay
    {u s h x₀ : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x₀ P) (t : ℝ≥0) :
    (∫ v, 2 * (v t * (1 - v t)) ∂bgsDiffusionLaw u s h P) =
      Real.exp (-(t : ℝ) / bgsEffectiveFactor u s h) * (2 * (x₀ * (1 - x₀))) := by
  have hc : Continuous (bgsTimeChangePath u s h) := continuous_bgsTimeChangePath u s h
  have hobs : Continuous (fun v : C(ℝ≥0, ℝ) => 2 * (v t * (1 - v t))) := by
    have hev : Continuous (fun v : C(ℝ≥0, ℝ) => v t) := continuous_eval_const t
    fun_prop
  unfold bgsDiffusionLaw
  rw [integral_map hc.measurable.aemeasurable hobs.aestronglyMeasurable]
  change (∫ w, 2 * (w (bgsSpeedFactor u s h * t) * (1 - w (bgsSpeedFactor u s h * t))) ∂P) = _
  rw [integral_const_mul]
  have hm : (∫ w, w (bgsSpeedFactor u s h * t) * (1 - w (bgsSpeedFactor u s h * t)) ∂P) =
      x₀ * (1 - x₀) * Real.exp (-((bgsSpeedFactor u s h : ℝ) * (t : ℝ))) := by
    simpa [NNReal.coe_mul] using
      hP.mutation_diversity le_rfl le_rfl hP.start_mem (bgsSpeedFactor u s h * t)
  rw [hm]
  have hinv : (bgsSpeedFactor u s h : ℝ) = 1 / bgsEffectiveFactor u s h := by
    have hmul := bgsSpeedFactor_mul_effective u s h
    have hpos := (bgsEffectiveFactor_pos u s h).ne'
    field_simp [hpos]
    exact hmul
  rw [show -((bgsSpeedFactor u s h : ℝ) * (t : ℝ)) = -(t : ℝ) / bgsEffectiveFactor u s h by
    rw [hinv]; ring]
  ring

/-- Background selection strictly accelerates heterozygosity loss relative to a neutral
Wright–Fisher diffusion of census size `N`. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.bgs_neutral_heterozygosity_lt_neutral
    {u s h x₀ : ℝ} (hu : 0 < u) (hs : 0 < s) (hh : 0 < h)
    (hx0 : 0 < x₀) (hx1 : x₀ < 1) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x₀ P) {t : ℝ≥0} (ht : 0 < t) :
    (∫ v, 2 * (v t * (1 - v t)) ∂bgsDiffusionLaw u s h P) <
      Real.exp (-(t : ℝ)) * (2 * (x₀ * (1 - x₀))) := by
  rw [hP.bgs_neutral_heterozygosity_decay t]
  have hH : 0 < 2 * (x₀ * (1 - x₀)) := by
    have h1 : 0 < 1 - x₀ := sub_pos.mpr hx1
    positivity
  apply mul_lt_mul_of_pos_right _ hH
  rw [Real.exp_lt_exp]
  have hf0 : 0 < bgsEffectiveFactor u s h := bgsEffectiveFactor_pos u s h
  have hf1 : bgsEffectiveFactor u s h < 1 := bgsEffectiveFactor_lt_one hu hs hh
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlt : (t : ℝ) < (t : ℝ) / bgsEffectiveFactor u s h :=
    (lt_div_iff₀ hf0).2 (by nlinarith)
  rw [neg_div]
  linarith

/-- Stationary expected heterozygosity under recurrent neutral mutation `(θ₁, θ₂)` at
effective size `N * exp (-u / (2 * s * h))` is strictly smaller than the neutral value. -/
theorem bgs_stationary_diversity_lt_neutral {u s h θ₁ θ₂ : ℝ}
    (hu : 0 < u) (hs : 0 < s) (hh : 0 < h) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let T := θ₁ + θ₂
    let f₀ := bgsEffectiveFactor u s h
    (f₀ * θ₁) * (f₀ * θ₂) / ((f₀ * T) * (1 + f₀ * T)) =
        θ₁ * θ₂ / (T * (T + 1 / f₀)) ∧
      θ₁ * θ₂ / (T * (T + 1 / f₀)) < θ₁ * θ₂ / (T * (1 + T)) := by
  intro T f₀
  have hf0 : 0 < f₀ := bgsEffectiveFactor_pos u s h
  have hf1 : f₀ < 1 := bgsEffectiveFactor_lt_one hu hs hh
  have hT : 0 < T := add_pos hθ₁ hθ₂
  have hd1 : 0 < 1 + f₀ * T := by positivity
  have hd2 : 0 < T + 1 / f₀ := by positivity
  have hd3 : 0 < 1 + T := by positivity
  constructor
  · field_simp [hf0.ne', hT.ne', hd1.ne', hd2.ne']
    ring
  · apply div_lt_div_of_pos_left (mul_pos hθ₁ hθ₂) (mul_pos hT hd3)
    apply mul_lt_mul_of_pos_left _ hT
    have hinv : 1 < 1 / f₀ := (one_lt_div hf0).2 hf1
    linarith

/-- Under recurrent neutral mutation, expected heterozygosity of the BGS time-changed diffusion
converges as `t → ∞` to the reduced stationary diversity `θ₁ * θ₂ / (T * (T + 1 / f₀))`. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.bgs_mutation_diversity_tendsto
    {u s h θ₁ θ₂ x₀ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0
      (bgsEffectiveFactor u s h * θ₁) (bgsEffectiveFactor u s h * θ₂) x₀ P) :
    Tendsto (fun t : ℝ≥0 => ∫ v, v t * (1 - v t) ∂bgsDiffusionLaw u s h P) atTop
      (𝓝 (θ₁ * θ₂ / ((θ₁ + θ₂) * ((θ₁ + θ₂) + 1 / bgsEffectiveFactor u s h)))) := by
  let f₀ := bgsEffectiveFactor u s h
  let c := bgsSpeedFactor u s h
  let T := θ₁ + θ₂
  have hf0 : 0 < f₀ := bgsEffectiveFactor_pos u s h
  have hcpos : 0 < (c : ℝ) := bgsSpeedFactor_pos u s h
  have hT : 0 < T := add_pos hθ₁ hθ₂
  have h1 : 0 ≤ f₀ * θ₁ := (mul_pos hf0 hθ₁).le
  have h2 : 0 ≤ f₀ * θ₂ := (mul_pos hf0 hθ₂).le
  have hc : Continuous (bgsTimeChangePath u s h) := continuous_bgsTimeChangePath u s h
  let T' := f₀ * θ₁ + f₀ * θ₂
  let mu := (f₀ * θ₁) / T'
  let H := (f₀ * θ₁) * (f₀ * θ₂) / (T' * (1 + T'))
  have heq : (fun t : ℝ≥0 => ∫ v, v t * (1 - v t) ∂bgsDiffusionLaw u s h P) =
      fun t : ℝ≥0 =>
        H + (x₀ * (1 - x₀) - H) * Real.exp (-(1 + T') * ((c * t : ℝ≥0) : ℝ)) +
          (f₀ * θ₂ - f₀ * θ₁) * (x₀ - mu) / (T' + 2) *
            (Real.exp (-T' * ((c * t : ℝ≥0) : ℝ) / 2) -
              Real.exp (-(1 + T') * ((c * t : ℝ≥0) : ℝ))) := by
    funext t
    have hobs : Continuous (fun v : C(ℝ≥0, ℝ) => v t * (1 - v t)) := by
      have hev : Continuous (fun v : C(ℝ≥0, ℝ) => v t) := continuous_eval_const t
      fun_prop
    unfold bgsDiffusionLaw
    rw [integral_map hc.measurable.aemeasurable hobs.aestronglyMeasurable]
    exact hP.mutation_diversity h1 h2 hP.start_mem (c * t)
  rw [heq]
  have hT' : 0 < T' := add_pos (mul_pos hf0 hθ₁) (mul_pos hf0 hθ₂)
  have ht_top : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨b.toNNReal, fun t ht => (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
  have hct : Tendsto (fun t : ℝ≥0 => ((c * t : ℝ≥0) : ℝ)) atTop atTop := by
    have hmul : Tendsto (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hcpos ht_top
    simpa only [NNReal.coe_mul] using hmul
  have hE1 : Tendsto (fun t : ℝ≥0 => Real.exp (-T' * ((c * t : ℝ≥0) : ℝ) / 2))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ≥0 => -(T' / 2 * ((c * t : ℝ≥0) : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (div_pos hT' two_pos) hct)
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun t => by
      dsimp only [Function.comp_apply]
      congr 1
      ring
  have hE2 : Tendsto (fun t : ℝ≥0 => Real.exp (-(1 + T') * ((c * t : ℝ≥0) : ℝ)))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ≥0 => -((1 + T') * ((c * t : ℝ≥0) : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (add_pos one_pos hT') hct)
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun t => by
      dsimp only [Function.comp_apply]
      congr 1
      ring
  have hH : H = θ₁ * θ₂ / (T * (T + 1 / f₀)) := by
    have hd1 : 0 < 1 + f₀ * T := by positivity
    have hd2 : 0 < T + 1 / f₀ := by positivity
    have hfac : T' = f₀ * T := by dsimp only [T', T]; ring
    dsimp only [H]
    rw [hfac]
    field_simp [hf0.ne', hT.ne', hd1.ne', hd2.ne']
    ring
  have hlim : Tendsto (fun t : ℝ≥0 =>
      H + (x₀ * (1 - x₀) - H) * Real.exp (-(1 + T') * ((c * t : ℝ≥0) : ℝ)) +
        (f₀ * θ₂ - f₀ * θ₁) * (x₀ - mu) / (T' + 2) *
          (Real.exp (-T' * ((c * t : ℝ≥0) : ℝ) / 2) -
            Real.exp (-(1 + T') * ((c * t : ℝ≥0) : ℝ)))) atTop
      (𝓝 (H + (x₀ * (1 - x₀) - H) * 0 +
        (f₀ * θ₂ - f₀ * θ₁) * (x₀ - mu) / (T' + 2) * (0 - 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hE2)).add
      (tendsto_const_nhds.mul (hE1.sub hE2))
  simpa only [mul_zero, sub_self, add_zero, hH] using hlim

end Rhone.Diffusion
