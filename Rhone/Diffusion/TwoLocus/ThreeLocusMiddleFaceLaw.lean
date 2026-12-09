/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.TwoLocus.ThreeLocusMiddleFace
public import Rhone.Diffusion.TwoLocus.MaskRecombinationMarginalLaw
public import Rhone.Diffusion.TwoLocus.FixedStart

/-! # The three-locus law on the middle-monomorphic invariant face -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Set
open scoped NNReal BoundedContinuousFunction

private theorem continuous_extendMiddleFace : Continuous extendMiddleFace := by
  apply continuous_pi
  intro g
  by_cases hg : g 1 = 0
  · simpa [extendMiddleFace, hg] using
      (continuous_apply (g 0, g 2) : Continuous fun x : OuterHaplotype → ℝ => x (g 0, g 2))
  · simpa [extendMiddleFace, hg] using
      (continuous_const : Continuous fun _ : OuterHaplotype → ℝ => (0 : ℝ))

private noncomputable def middleFaceHalfPath (w : C(ℝ≥0, OuterHaplotype → ℝ)) :
    C(ℝ≥0, ThreeLocusHaplotype → ℝ) :=
  (⟨extendMiddleFace, continuous_extendMiddleFace⟩ :
    C(OuterHaplotype → ℝ, ThreeLocusHaplotype → ℝ)).comp
    (w.comp ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩)

private theorem continuous_middleFaceHalfPath : Continuous middleFaceHalfPath :=
  (ContinuousMap.continuous_postcomp ⟨extendMiddleFace, continuous_extendMiddleFace⟩).comp
    (ContinuousMap.continuous_precomp
      ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩)

private theorem continuous_maskRecombinationGenerator (r : Finset (Fin 3) → ℝ) (c : ℝ)
    (f : MvPolynomial ThreeLocusHaplotype ℝ) :
    Continuous (maskRecombinationGenerator r c f) := by
  have hCov : Continuous (fun x : ThreeLocusHaplotype → ℝ =>
      ∑ g, ∑ h, x g * ((if g = h then 1 else 0) - x h) *
        eval x (pderiv g (pderiv h f))) := by
    apply continuous_finsetSum
    intro g _
    apply continuous_finsetSum
    intro h _
    exact ((continuous_apply g).mul (continuous_const.sub (continuous_apply h))).mul
      (MvPolynomial.continuous_eval _)
  have hRecombine (g : ThreeLocusHaplotype) :
      Continuous (fun x => Rhone.MarkovChain.Geiringer.recombination r x g) := by
    unfold Rhone.MarkovChain.Geiringer.recombination
    apply continuous_finsetSum
    intro mask _
    apply continuous_const.mul
    apply continuous_finsetSum
    intro parent _
    apply continuous_finsetSum
    intro other _
    exact ((continuous_apply parent).mul (continuous_apply other)).mul continuous_const
  have hDrift : Continuous (fun x : ThreeLocusHaplotype → ℝ =>
      ∑ g, (Rhone.MarkovChain.Geiringer.recombination r x g - x g) * eval x (pderiv g f)) := by
    apply continuous_finsetSum
    intro g _
    exact ((hRecombine g).sub (continuous_apply g)).mul (MvPolynomial.continuous_eval _)
  exact (hCov.div_const 2).add (continuous_const.mul hDrift)

/-- For any middle-monomorphic start, the four-haplotype law solves the full eight-coordinate tests
of the independent-switch generator. -/
theorem threeLocusIndependentSwitch_middleFace_law_exists {r₁ r₂ c : ℝ}
    (h₁ : r₁ ∈ Icc (0 : ℝ) 1) (h₂ : r₂ ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (x0 : gameteSimplex 2 2) :
    ∃ P : Measure C(ℝ≥0, ThreeLocusHaplotype → ℝ),
      IsMaskRecombinationDiffusionLaw (threeLocusIndependentSwitchMask r₁ r₂) c
        (extendMiddleFace x0) P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ∀ g, g 1 ≠ 0 → w t g = 0) := by
  let θ := 2 * c * outerSwitchProbability r₁ r₂
  have hθ : 0 ≤ θ := by
    have h₁₀ := h₁.1
    have h₂₀ := h₂.1
    have h₁' : 0 ≤ 1 - r₁ := sub_nonneg.mpr h₁.2
    have h₂' : 0 ≤ 1 - r₂ := sub_nonneg.mpr h₂.2
    dsimp [θ, outerSwitchProbability]
    positivity
  let pi : Fin 2 → ℝ := fun _ => 1 / 2
  have hpi₀ (j : Fin 2) : 0 ≤ pi j := by norm_num [pi]
  have hpi : ∑ j, pi j = 1 := by norm_num [pi]
  obtain ⟨P, hP⟩ := twoLocus_fixedStart_martingaleLaw_exists le_rfl le_rfl hθ
    hpi₀ hpi₀ hpi hpi 0 0 x0
  let a : ℝ≥0 := 1 / 2
  let V := middleFaceHalfPath
  have hV : Continuous V := continuous_middleFaceHalfPath
  let : IsProbabilityMeasure P := hP.1
  have hsupport (x : gameteSimplex 2 2) :
      (∀ g, 0 ≤ extendMiddleFace x g) ∧ ∑ g, extendMiddleFace x g = 1 := by
    constructor
    · intro g
      unfold extendMiddleFace
      split_ifs
      · exact x.2.1 _
      · exact le_rfl
    · have h := sum_extendMiddleFace x (fun _ => 1)
      simp only [mul_one] at h
      exact h.trans x.2.2
  have hClosed :
      IsClosed {w : C(ℝ≥0, ThreeLocusHaplotype → ℝ) |
        ∀ t : ℝ≥0, (∀ g, 0 ≤ w t g) ∧ ∑ g, w t g = 1} := by
    have he : {w : C(ℝ≥0, ThreeLocusHaplotype → ℝ) |
        ∀ t : ℝ≥0, (∀ g, 0 ≤ w t g) ∧ ∑ g, w t g = 1} =
      ⋂ t : ℝ≥0, {w | ∀ g, 0 ≤ w t g} ∩ {w | ∑ g, w t g = 1} := by
      ext w
      simp
    rw [he]
    apply isClosed_iInter
    intro t
    apply IsClosed.inter
    · have hE : {w : C(ℝ≥0, ThreeLocusHaplotype → ℝ) | ∀ g, 0 ≤ w t g} =
          ⋂ g : ThreeLocusHaplotype, {w | 0 ≤ w t g} := by ext w; simp
      rw [hE]
      exact isClosed_iInter fun g =>
        isClosed_le continuous_const ((continuous_apply g).comp (continuous_eval_const t))
    · exact isClosed_eq
        (continuous_finsetSum _ fun g _ =>
          (continuous_apply g).comp (continuous_eval_const t)) continuous_const
  have hstart : ∀ᵐ w ∂P.map V, w 0 = extendMiddleFace x0 := by
    apply (ae_map_iff hV.measurable.aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).2
    filter_upwards [hP.2.1] with w hw
    change extendMiddleFace (w (a * 0)) = extendMiddleFace x0
    rw [mul_zero, hw]
  have hmem : ∀ᵐ w ∂P.map V, ∀ t : ℝ≥0, (∀ g, 0 ≤ w t g) ∧ ∑ g, w t g = 1 := by
    apply (ae_map_iff hV.measurable.aemeasurable hClosed.measurableSet).2
    filter_upwards [hP.2.2.1] with w hw
    exact fun t => hsupport ⟨w (a * t), hw (a * t)⟩
  have hoff : ∀ᵐ w ∂P.map V, ∀ t : ℝ≥0, ∀ g, g 1 ≠ 0 → w t g = 0 := by
    have hClosedOff :
        IsClosed {w : C(ℝ≥0, ThreeLocusHaplotype → ℝ) |
          ∀ t : ℝ≥0, ∀ g, g 1 ≠ 0 → w t g = 0} := by
      have he : {w : C(ℝ≥0, ThreeLocusHaplotype → ℝ) |
          ∀ t : ℝ≥0, ∀ g, g 1 ≠ 0 → w t g = 0} =
        ⋂ t : ℝ≥0, ⋂ g : ThreeLocusHaplotype, ⋂ _ : g 1 ≠ 0, {w | w t g = 0} := by
        ext w
        simp
      rw [he]
      exact isClosed_iInter fun t => isClosed_iInter fun g => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply g).comp (continuous_eval_const t)) continuous_const
    apply (ae_map_iff hV.measurable.aemeasurable hClosedOff.measurableSet).2
    filter_upwards with w t g hg
    change extendMiddleFace (w (a * t)) g = 0
    simp [extendMiddleFace, hg]
  refine ⟨P.map V, ⟨(Measure.isProbabilityMeasure_map_iff
    hV.measurable.aemeasurable).mpr inferInstance, hstart, hmem, ?_⟩, hoff⟩
  intro f s t hst k u hu h
  let q := restrictMiddleFace f
  let r := threeLocusIndependentSwitchMask r₁ r₂
  let A := maskRecombinationGenerator r c f
  let φ : C((Fin k → OuterHaplotype → ℝ), (Fin k → ThreeLocusHaplotype → ℝ)) :=
    ⟨fun w j => extendMiddleFace (w j),
      continuous_pi fun j => continuous_extendMiddleFace.comp (continuous_apply j)⟩
  have hm := hP.2.2.2 q (a * s) (a * t) (mul_le_mul_of_nonneg_left hst (by positivity))
    k (fun j => a * u j) (fun j => mul_le_mul_of_nonneg_left (hu j) (by positivity))
    (h.compContinuous φ)
  have hi (w : C(ℝ≥0, OuterHaplotype → ℝ))
      (hw : ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) :
      (∫ v in (s : ℝ)..t, A (extendMiddleFace (w (a * v.toNNReal)))) =
      ∫ v in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ),
        eval (w v.toNNReal) (twoLocusGenerator 0 0 θ pi pi 0 0 q) := by
    let F : ℝ → ℝ := fun v => eval (w v.toNNReal) (twoLocusGenerator 0 0 θ pi pi 0 0 q)
    have hF (v : ℝ) : A (extendMiddleFace (w (a * v.toNNReal))) = F ((1 / 2 : ℝ) * v) / 2 := by
      have hnn : ((1 / 2 : ℝ) * v).toNNReal = a * v.toNNReal := by
        rw [Real.toNNReal_mul (by norm_num)]
        congr 1
        norm_num [a, Real.toNNReal_div]
      have he : F ((1 / 2 : ℝ) * v) =
          eval (w (a * v.toNNReal)) (twoLocusGenerator 0 0 θ pi pi 0 0 q) := by
        unfold F
        rw [hnn]
      rw [he]
      exact maskRecombinationGenerator_extendMiddleFace r₁ r₂ c _ (hw _).2 f pi pi
    simp_rw [hF]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left F (by norm_num)]
    norm_num [a, smul_eq_mul]
    congr 1
  let D : C(ℝ≥0, ThreeLocusHaplotype → ℝ) → ℝ := fun w =>
    (eval (w t) f - eval (w s) f - ∫ v in (s : ℝ)..t, A (w v.toNNReal)) *
      h (fun j => w (u j))
  have hD : Continuous D := by
    have hEval : Continuous fun x => eval x f := MvPolynomial.continuous_eval _
    have hA : Continuous A := continuous_maskRecombinationGenerator r c f
    have hIntegrand : Continuous fun z : C(ℝ≥0, ThreeLocusHaplotype → ℝ) × ℝ =>
        A (z.1 z.2.toNNReal) :=
      hA.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact (((hEval.comp (continuous_eval_const t)).sub
      (hEval.comp (continuous_eval_const s))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIntegrand _ _)).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (u j)))
  change (∫ w, D w ∂P.map V) = 0
  rw [integral_map hV.measurable.aemeasurable hD.aestronglyMeasurable, ← hm]
  apply integral_congr_ae
  filter_upwards [hP.2.2.1] with w hw
  change (eval (extendMiddleFace (w (a * t))) f - eval (extendMiddleFace (w (a * s))) f -
    ∫ v in (s : ℝ)..t, A (extendMiddleFace (w (a * v.toNNReal)))) *
      h (fun j => extendMiddleFace (w (a * u j))) = _
  rw [hi w hw]
  simp only [q, eval_restrictMiddleFace, BoundedContinuousFunction.compContinuous_apply, φ,
    ContinuousMap.coe_mk]

/-- The two coupled outer haplotypes give a one-diploid start with both outer frequencies
one half. -/
noncomputable def coupledOuterGametes : gameteSimplex 2 2 :=
  ⟨fun g => if g.1 = g.2 then 1 / 2 else 0, by
    constructor
    · intro g
      change 0 ≤ (if g.1 = g.2 then (1 / 2 : ℝ) else 0)
      split_ifs <;> norm_num
    · norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

private theorem coupledOuterGametes_marginal :
    eval (extendMiddleFace coupledOuterGametes) (maskLocusPolynomial 0 (0 : Fin 2)) = 1 / 2 := by
  rw [eval_maskLocusPolynomial]
  unfold Rhone.MarkovChain.Geiringer.marginal
  rw [sum_extendMiddleFace]
  norm_num [coupledOuterGametes, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Positive switching in both intervals gives an actual three-locus witness against the literal
finite-census factor on the middle-monomorphic face. -/
theorem threeLocusIndependentSwitch_middleFace_one_generation_counterexample :
    ∃ P : Measure C(ℝ≥0, ThreeLocusHaplotype → ℝ),
      IsMaskRecombinationDiffusionLaw (threeLocusIndependentSwitchMask (1 / 2) (1 / 2)) 1
        (extendMiddleFace coupledOuterGametes) P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ∀ g, g 1 ≠ 0 → w t g = 0) ∧
      let Y := fun x => eval x (maskLocusPolynomial 0 (0 : Fin 2))
      (1 / 4 : ℝ) < ∫ w, 2 * (Y (w (1 / 2)) * (1 - Y (w (1 / 2)))) ∂P := by
  obtain ⟨P, hP, hface⟩ := threeLocusIndependentSwitch_middleFace_law_exists
    (r₁ := 1 / 2) (r₂ := 1 / 2) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    coupledOuterGametes
  refine ⟨P, hP, hface, ?_⟩
  dsimp only
  rw [threeLocusIndependentSwitch_integral_heterozygosity hP 0 0 (1 / 2)]
  simp only [coupledOuterGametes_marginal]
  have ht : (↑(1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by
    norm_num [NNReal.coe_div]
  rw [ht]
  have h := Real.one_sub_lt_exp_neg (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  norm_num at h ⊢
  linarith

end Rhone.Diffusion
