/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.TwoLocus.MaskRecombinationMarginalGenerator
public import Rhone.Diffusion.ChainPathLimit
public import Rhone.Diffusion.WrightFisher.NeutralMarkov
public import Rhone.Diffusion.WrightFisher.Mutation.Diversity

/-! # Marginal path-law projection for finite-mask recombination -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Set
open scoped NNReal BoundedContinuousFunction

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]

/-- A probability law on the finite haplotype simplex solving the polynomial martingale problem. -/
def IsMaskRecombinationDiffusionLaw (r : Finset κ → ℝ) (c : ℝ)
    (x0 : (κ → Ω) → ℝ) (P : Measure C(ℝ≥0, (κ → Ω) → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ w ∂P, w 0 = x0) ∧
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, (∀ g, 0 ≤ w t g) ∧ ∑ g, w t g = 1) ∧
    (∀ f : MvPolynomial (κ → Ω) ℝ, ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (u : Fin k → ℝ≥0), (∀ j, u j ≤ s) →
      ∀ h : (Fin k → (κ → Ω) → ℝ) →ᵇ ℝ,
        (∫ w, (eval (w t) f - eval (w s) f -
          ∫ v in (s : ℝ)..t, maskRecombinationGenerator r c f (w v.toNNReal)) *
          h (fun j => w (u j)) ∂P) = 0)

/-- Project a gamete-frequency path through the tagged allele's frequency. -/
noncomputable def maskLocusPath (i : κ) (a : Ω)
    (w : C(ℝ≥0, (κ → Ω) → ℝ)) : C(ℝ≥0, ℝ) :=
  (⟨fun x => eval x (maskLocusPolynomial i a),
    MvPolynomial.continuous_eval (maskLocusPolynomial i a)⟩ :
      C((κ → Ω) → ℝ, ℝ)).comp w

/-- Every singleton marginal of a mask-recombining law solves the scalar neutral law. -/
theorem IsMaskRecombinationDiffusionLaw.project_locus
    {r : Finset κ → ℝ} {c : ℝ} {x0 : (κ → Ω) → ℝ}
    {P : Measure C(ℝ≥0, (κ → Ω) → ℝ)}
    (hP : IsMaskRecombinationDiffusionLaw r c x0 P) (hr : ∑ B, r B = 1)
    (i : κ) (a : Ω) :
    IsWrightFisherDiffusionLaw (eval x0 (maskLocusPolynomial i a))
      (P.map (maskLocusPath i a)) := by
  classical
  let G := κ → Ω
  let Y : (G → ℝ) → ℝ := fun x => eval x (maskLocusPolynomial i a)
  have hY : Continuous Y := MvPolynomial.continuous_eval _
  have hPath : Continuous (maskLocusPath i a) :=
    ContinuousMap.continuous_postcomp ⟨Y, hY⟩
  have hmem (x : G → ℝ) (hx0 : ∀ g, 0 ≤ x g) (hx1 : ∑ g, x g = 1) :
      Y x ∈ Icc (0 : ℝ) 1 := by
    change eval x (maskLocusPolynomial i a) ∈ Icc (0 : ℝ) 1
    simp only [maskLocusPolynomial, map_sum, eval_X]
    refine ⟨Finset.sum_nonneg fun g _ => hx0 g, ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun g _ _ => hx0 g)).trans_eq hx1
  let : IsProbabilityMeasure P := hP.1
  have hstart : ∀ᵐ w ∂P.map (maskLocusPath i a), w 0 = Y x0 := by
    apply (ae_map_iff hPath.measurable.aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).2
    filter_upwards [hP.2.1] with w hw
    change Y (w 0) = Y x0
    rw [hw]
  have hsupp : ∀ᵐ w ∂P.map (maskLocusPath i a), ∀ t, w t ∈ Icc (0 : ℝ) 1 := by
    have hClosed :
        IsClosed {w : C(ℝ≥0, ℝ) | ∀ t, w t ∈ Icc (0 : ℝ) 1} := by
      have he : {w : C(ℝ≥0, ℝ) | ∀ t, w t ∈ Icc (0 : ℝ) 1} =
          ⋂ t : ℝ≥0, (fun w : C(ℝ≥0, ℝ) => w t) ⁻¹' Icc (0 : ℝ) 1 := by
        ext w
        simp
      rw [he]
      exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)
    apply (ae_map_iff hPath.measurable.aemeasurable hClosed.measurableSet).2
    filter_upwards [hP.2.2.1] with w hw
    exact fun t => hmem _ (hw t).1 (hw t).2
  refine {
    isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff
      hPath.measurable.aemeasurable).mpr inferInstance
    start := hstart
    mem := hsupp
    martingale := ?_ }
  rintro f ⟨p, rfl⟩ s t hst k u hu h
  let q := p.eval₂ MvPolynomial.C (maskLocusPolynomial i a)
  let A := wfGenerator fun z => p.eval z
  have hA : Continuous A := by
    have heA : A = fun x => x * (1 - x) / 2 * p.derivative.derivative.eval x :=
      funext (wfGenerator_eval p)
    rw [heA]
    fun_prop
  let φ : C((Fin k → G → ℝ), (Fin k → ℝ)) :=
    ⟨fun w j => Y (w j), continuous_pi fun j => hY.comp (continuous_apply j)⟩
  have hp (x : G → ℝ) : eval x q = p.eval (Y x) := by
    simp [q, Y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hm := hP.2.2.2 q s t hst k u hu (h.compContinuous φ)
  let D : C(ℝ≥0, ℝ) → ℝ := fun w =>
    (p.eval (w t) - p.eval (w s) - ∫ v in (s : ℝ)..t, A (w v.toNNReal)) *
      h (fun j => w (u j))
  have hD : Continuous D := by
    have hIntegrand : Continuous (fun z : C(ℝ≥0, ℝ) × ℝ => A (z.1 z.2.toNNReal)) :=
      hA.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact (((p.continuous.comp (continuous_eval_const t)).sub
      (p.continuous.comp (continuous_eval_const s))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIntegrand _ _)).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (u j)))
  change (∫ w, D w ∂P.map (maskLocusPath i a)) = 0
  rw [integral_map hPath.measurable.aemeasurable hD.aestronglyMeasurable, ← hm]
  apply integral_congr_ae
  filter_upwards [hP.2.2.1] with w hw
  change
    (p.eval (Y (w t)) - p.eval (Y (w s)) - ∫ v in (s : ℝ)..t, A (Y (w v.toNNReal))) *
      h (fun j => Y (w (u j))) =
    (eval (w t) q - eval (w s) q -
      ∫ v in (s : ℝ)..t, maskRecombinationGenerator r c q (w v.toNNReal)) *
      h (fun j => Y (w (u j)))
  have hgen (v : ℝ) :
      maskRecombinationGenerator r c q (w v.toNNReal) = A (Y (w v.toNNReal)) :=
    maskRecombinationGenerator_locusPolynomial r c hr i a _ (hw v.toNNReal).2 p
  simp only [hp, hgen]

/-- The example independent-switch law gives exponential marginal decay on the
pair-rate-one clock. -/
theorem threeLocusIndependentSwitch_integral_heterozygosity
    {r₁ r₂ c : ℝ} {x0 : (Fin 3 → Fin 2) → ℝ}
    {P : Measure C(ℝ≥0, (Fin 3 → Fin 2) → ℝ)}
    (hP : IsMaskRecombinationDiffusionLaw (threeLocusIndependentSwitchMask r₁ r₂) c x0 P)
    (i : Fin 3) (a : Fin 2) (t : ℝ≥0) :
    let Y := fun x => eval x (maskLocusPolynomial i a)
    (∫ w, 2 * (Y (w t) * (1 - Y (w t))) ∂P) =
      Real.exp (-(t : ℝ)) * (2 * (Y x0 * (1 - Y x0))) := by
  intro Y
  have hY : Continuous Y := MvPolynomial.continuous_eval _
  have hPath : Continuous (maskLocusPath i a) :=
    ContinuousMap.continuous_postcomp ⟨Y, hY⟩
  have hF : Continuous (fun w : C(ℝ≥0, ℝ) => w t * (1 - w t)) :=
    (continuous_eval_const t).mul (continuous_const.sub (continuous_eval_const t))
  have h := hP.project_locus (sum_threeLocusIndependentSwitchMask r₁ r₂) i a
  have h0 := isWrightFisherDiffusionLaw_iff_selectionMutation_zero.mp h
  have hm : (∫ w, w t * (1 - w t) ∂P.map (maskLocusPath i a)) =
      Y x0 * (1 - Y x0) * Real.exp (-(t : ℝ)) := by
    simpa using h0.mutation_diversity le_rfl le_rfl h.start_mem t
  rw [integral_map hPath.measurable.aemeasurable hF.aestronglyMeasurable] at hm
  change (∫ w, Y (w t) * (1 - Y (w t)) ∂P) = _ at hm
  rw [integral_const_mul, hm]
  ring

end Rhone.Diffusion
