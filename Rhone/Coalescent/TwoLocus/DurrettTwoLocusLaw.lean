/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocus.HaploidRecombinationClockCounterexample
public import Rhone.Diffusion.TwoLocus.FixedStart
public import Rhone.Diffusion.TwoLocus.PathLawUniqueness

/-!
# Existence and uniqueness of Durrett's four-haplotype diffusion law

Proves existence and path-law uniqueness for `Rhone.Coalescent.IsDurrettFourGameteProcessLaw` at
every nonnegative recombination parameter `R ≥ 0` and every initial simplex point
`x : gameteSimplex 2 2`, by conjugating with the time-doubling map and invoking
`Rhone.Diffusion.twoLocus_fixedStart_martingaleLaw_exists` and
`Rhone.Diffusion.twoLocus_polynomialDiffusionLaw_unique`.
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion.DurrettTwoLocusLaw

open MeasureTheory MvPolynomial Filter Topology Rhone.Coalescent Rhone.Diffusion
open scoped NNReal BoundedContinuousFunction

abbrev GametePath := C(ℝ≥0, Fin 2 × Fin 2 → ℝ)

/-- Time-doubling homeomorphism on `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)`, inverse to `durrettHalfTimePath`. -/
def durrettDoubleTimePath (w : GametePath) : GametePath :=
  w.comp ⟨fun t : ℝ≥0 => (2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩

theorem continuous_durrettDoubleTimePath : Continuous durrettDoubleTimePath :=
  ContinuousMap.continuous_precomp _

theorem durrettHalfTimePath_comp_double :
    durrettHalfTimePath ∘ durrettDoubleTimePath = id := by
  funext w
  ext t g
  change w ((2 : ℝ≥0) * ((1 / 2 : ℝ≥0) * t)) g = w t g
  rw [← mul_assoc]
  have h : (2 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 := by
    apply NNReal.eq
    norm_num
  rw [h, one_mul]

theorem durrettDoubleTimePath_comp_half :
    durrettDoubleTimePath ∘ durrettHalfTimePath = id := by
  funext w
  ext t g
  change w ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0) * t)) g = w t g
  rw [← mul_assoc]
  have h : (1 / 2 : ℝ≥0) * (2 : ℝ≥0) = 1 := by
    apply NNReal.eq
    norm_num
  rw [h, one_mul]

theorem continuous_durrettFourGameteGeneratorAt (R : ℝ) (f : MvPolynomial (Fin 2 × Fin 2) ℝ) :
    Continuous (durrettFourGameteGeneratorAt R f) := by
  unfold durrettFourGameteGeneratorAt
  apply Continuous.add
  · refine continuous_finsetSum _ fun g _ => ?_
    have hg : Continuous (fun z : Fin 2 × Fin 2 → ℝ =>
        -durrettRecombinationSign g * R * durrettFourGameteLD z) := by
      unfold durrettFourGameteLD
      fun_prop
    exact hg.mul (MvPolynomial.continuous_eval _)
  · apply continuous_const.mul
    refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun h _ => ?_
    have hg : Continuous (fun z : Fin 2 × Fin 2 → ℝ =>
        z g * ((if h = g then 1 else 0) - z h)) := by fun_prop
    exact hg.mul (MvPolynomial.continuous_eval _)

private theorem measurableSet_simplexPaths :
    MeasurableSet {w : GametePath | ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2} := by
  have he : {w : GametePath | ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2} =
      ⋂ t : ℝ≥0, (fun w : GametePath => w t) ⁻¹' gameteSimplex 2 2 := by
    ext w
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [he]
  exact (isClosed_iInter fun t : ℝ≥0 =>
    isCompact_gameteSimplex.isClosed.preimage (continuous_eval_const t)).measurableSet

/-- Doubling time converts any Durrett four-haplotype diffusion law into a solution of the
`twoLocusGenerator 0 0 (2 * R)` polynomial martingale problem. -/
theorem IsDurrettFourGameteProcessLaw.toTwoLocusMartingale
    {R : ℝ} {x : gameteSimplex 2 2} {Q : Measure GametePath}
    (hQ : IsDurrettFourGameteProcessLaw R x Q) (πA πB : Fin 2 → ℝ) :
    let P := Q.map durrettDoubleTimePath
    IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = x.val) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ, ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (eval (w t) f - eval (w s) f -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (2 * R) πA πB 0 0 f)) *
              h (fun j => w (r j)) ∂P) = 0) := by
  have hc := continuous_durrettDoubleTimePath.measurable
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hQ.isProbabilityMeasure,
    ?_, ?_, ?_⟩
  · have hinit : ∀ᵐ w ∂Q, w 0 = x.val := by
      have hdir : ∀ᵐ z ∂(Q.map (fun w : GametePath => w 0)), z = x.val := by
        rw [hQ.initial]
        exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
      exact ae_of_ae_map (continuous_eval_const 0).aemeasurable hdir
    have hmeas0 : MeasurableSet {w : GametePath | w 0 = x.val} :=
      (isClosed_singleton.preimage (continuous_eval_const 0)).measurableSet
    apply (ae_map_iff hc.aemeasurable hmeas0).2
    filter_upwards [hinit] with w hw
    change w ((2 : ℝ≥0) * 0) = x.val
    rw [mul_zero]
    exact hw
  · apply (ae_map_iff hc.aemeasurable measurableSet_simplexPaths).2
    filter_upwards [hQ.mem] with w hw
    exact fun t => hw ((2 : ℝ≥0) * t)
  · intro f s t hst k r hr h
    let p := twoLocusGenerator 0 0 (2 * R) πA πB 0 0 f
    let A := durrettFourGameteGeneratorAt R f
    let D : GametePath → ℝ := fun w =>
      (eval (w t) f - eval (w s) f - ∫ u in (s : ℝ)..t, eval (w u.toNNReal) p) *
        h (fun j => w (r j))
    have hDc : Continuous D := by
      have hj : Continuous (fun z : GametePath × ℝ => eval (z.1 z.2.toNNReal) p) :=
        (MvPolynomial.continuous_eval p).comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      exact ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
        ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    have hI (w : GametePath) (hw : ∀ u, w u ∈ gameteSimplex 2 2) :
        (∫ u in (s : ℝ)..t, eval (w ((2 : ℝ≥0) * u.toNNReal)) p) =
          ∫ v in (((2 : ℝ≥0) * s : ℝ≥0) : ℝ)..(((2 : ℝ≥0) * t : ℝ≥0) : ℝ), A (w v.toNNReal) := by
      let g : ℝ → ℝ := fun v => A (w v.toNNReal)
      have he (u : ℝ) : eval (w ((2 : ℝ≥0) * u.toNNReal)) p = 2 * g (2 * u) := by
        have hn : (2 * u).toNNReal = (2 : ℝ≥0) * u.toNNReal := by
          rw [Real.toNNReal_mul (by norm_num)]
          congr 1
          norm_num
        have hgen := durrettFourGamete_clock_generator R πA πB _ (hw ((2 : ℝ≥0) * u.toNNReal)).2 f
        change (1 / 2 : ℝ) * eval (w ((2 : ℝ≥0) * u.toNNReal)) p =
          A (w ((2 : ℝ≥0) * u.toNNReal)) at hgen
        dsimp [g]
        rw [hn]
        linarith
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [smul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat]
      ring
    change ∫ w, D w ∂(Q.map durrettDoubleTimePath) = 0
    rw [integral_map hc.aemeasurable hDc.aestronglyMeasurable]
    calc
      (∫ w, D (durrettDoubleTimePath w) ∂Q) =
          ∫ w, (eval (w ((2 : ℝ≥0) * t)) f - eval (w ((2 : ℝ≥0) * s)) f -
            ∫ v in (((2 : ℝ≥0) * s : ℝ≥0) : ℝ)..(((2 : ℝ≥0) * t : ℝ≥0) : ℝ),
              A (w v.toNNReal)) * h (fun j => w ((2 : ℝ≥0) * r j)) ∂Q := by
        apply integral_congr_ae
        filter_upwards [hQ.mem] with w hw
        change (eval (w ((2 : ℝ≥0) * t)) f - eval (w ((2 : ℝ≥0) * s)) f -
          ∫ u in (s : ℝ)..t, eval (w ((2 : ℝ≥0) * u.toNNReal)) p) *
          h (fun j => w ((2 : ℝ≥0) * r j)) = _
        rw [hI w hw]
      _ = 0 := hQ.martingale f ((2 : ℝ≥0) * s) ((2 : ℝ≥0) * t)
        (mul_le_mul_of_nonneg_left hst (by positivity)) k (fun j => (2 : ℝ≥0) * r j)
        (fun j => mul_le_mul_of_nonneg_left (hr j) (by positivity)) h

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Path-law uniqueness for Durrett's four-haplotype diffusion martingale problem. -/
theorem IsDurrettFourGameteProcessLaw.unique
    {R : ℝ} {x : gameteSimplex 2 2} {Q₁ Q₂ : Measure GametePath}
    (hQ₁ : IsDurrettFourGameteProcessLaw R x Q₁)
    (hQ₂ : IsDurrettFourGameteProcessLaw R x Q₂) : Q₁ = Q₂ := by
  let π : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  have hP : Q₁.map durrettDoubleTimePath = Q₂.map durrettDoubleTimePath :=
    twoLocus_polynomialDiffusionLaw_unique
      (IsDurrettFourGameteProcessLaw.toTwoLocusMartingale hQ₁ π π)
      (IsDurrettFourGameteProcessLaw.toTwoLocusMartingale hQ₂ π π)
  have h1 := congrArg (Measure.map durrettHalfTimePath) hP
  have hmH : Measurable durrettHalfTimePath :=
    (ContinuousMap.continuous_precomp
      ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩ :
        Continuous durrettHalfTimePath).measurable
  have hmD := continuous_durrettDoubleTimePath.measurable
  rw [Measure.map_map hmH hmD, Measure.map_map hmH hmD, durrettHalfTimePath_comp_double,
    Measure.map_id, Measure.map_id] at h1
  exact h1

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Existence of a Durrett four-haplotype diffusion path law for every `R ≥ 0` and every initial
simplex state `x : gameteSimplex 2 2`. -/
theorem durrettFourGameteProcessLaw_exists {R : ℝ} (hR : 0 ≤ R) (x : gameteSimplex 2 2) :
    ∃ Q : Measure GametePath, IsDurrettFourGameteProcessLaw R x Q := by
  let π : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  have hπ0 : ∀ i : Fin 2, 0 ≤ π i := fun _ => by norm_num
  have hπ1 : ∑ i : Fin 2, π i = 1 := by simp [π]
  obtain ⟨P, hPprob, hPinit, hPmem, hPmart⟩ :=
    twoLocus_fixedStart_martingaleLaw_exists le_rfl le_rfl (by linarith : 0 ≤ 2 * R)
      hπ0 hπ0 hπ1 hπ1 (0 : Fin 2) 0 x
  have : IsProbabilityMeasure P := hPprob
  have hPinitDirac : P.map (fun w : GametePath => w 0) = Measure.dirac x.val := by
    calc
      P.map (fun w : GametePath => w 0) = P.map (fun _ => x.val) := Measure.map_congr hPinit
      _ = Measure.dirac x.val := by simp
  have hProc : IsTwoLocusProcessLaw 0 0 (2 * R) π π 0 0 (Measure.dirac x) P :=
    { isProbabilityMeasure := hPprob
      initial := by
        rw [hPinitDirac, Measure.map_dirac' measurable_subtype_coe]
      mem := hPmem
      martingale := hPmart }
  exact ⟨P.map durrettHalfTimePath, hProc.toDurrettFourGameteProcessLaw⟩

end Rhone.Diffusion.DurrettTwoLocusLaw
