/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.Variance

/-! # Additive linear-projection heritability for a Gaussian threshold character -/

@[expose] public section

namespace Rhone.Statistics.ThresholdLiability

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

noncomputable def observed (t : ℝ) (x : ℝ) : ℝ := (Ioi t).indicator (fun _ => 1) x

theorem normal_tail_first_moment (t : ℝ) :
    (∫ x in Ioi t, x ∂gaussianReal 0 1) = gaussianPDFReal 0 1 t := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hPDF (x : ℝ) : gaussianPDFReal 0 1 x = c * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, c]
    congr 1
    congr 1
    ring
  have hder (x : ℝ) : HasDerivAt
      (fun y : ℝ => -Real.exp (-(1 / 2 : ℝ) * y ^ 2))
      (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp).neg using 1
    ring
  have ht : Tendsto (fun x : ℝ => -Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun x _ => hder x)
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn ht
  rw [← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hmove : (fun x : ℝ => gaussianPDFReal 0 1 x • (Ioi t).indicator (fun y => y) x) =
      (Ioi t).indicator (fun x => c * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
    ext x
    by_cases hx : x ∈ Ioi t <;> simp [hx, hPDF, smul_eq_mul, mul_comm, mul_assoc]
  rw [hmove, integral_indicator measurableSet_Ioi, integral_const_mul, h, hPDF]
  ring

theorem observed_measurable (t : ℝ) : Measurable (observed t) :=
  measurable_const.indicator measurableSet_Ioi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem liability_scale {L U : Ω → ℝ} (t v : ℝ)
    (hL : HasLaw L (gaussianReal 0 1) μ) (hU : MemLp U 2 μ)
    (hIndep : U ⟂ᵢ[μ] L) :
    let B := observed t ∘ L
    let A := v • L + U
    let p := ∫ ω, B ω ∂μ
    cov[A, B; μ] = v * gaussianPDFReal 0 1 t ∧
      Var[B; μ] = p * (1 - p) := by
  dsimp
  let B := observed t ∘ L
  have hLl : MemLp L 2 μ := hL.memLp (memLp_id_gaussianReal 2)
  have hB : MemLp B 2 μ :=
    hL.memLp_comp ((memLp_const (1 : ℝ)).indicator measurableSet_Ioi)
  have hZero : cov[U, B; μ] = 0 :=
    (hIndep.comp measurable_id (observed_measurable t)).covariance_eq_zero hU hB
  have hMean : (∫ ω, L ω ∂μ) = 0 := hL.integral_eq.trans integral_id_gaussianReal
  have hProd : (∫ ω, L ω * B ω ∂μ) = gaussianPDFReal 0 1 t := by
    change (∫ ω, ((id * observed t) ∘ L) ω ∂μ) = _
    rw [hL.integral_comp ((measurable_id.mul (observed_measurable t)).aestronglyMeasurable)]
    have he : (id * observed t) = (Ioi t).indicator id := by
      ext x
      by_cases hx : x ∈ Ioi t <;> simp [Pi.mul_apply, observed, hx]
    rw [he, integral_indicator measurableSet_Ioi]
    exact normal_tail_first_moment t
  constructor
  · change cov[v • L + U, B; μ] = _
    rw [covariance_add_left (hLl.const_smul _) hU hB, covariance_smul_left,
      covariance_eq_sub hLl hB, hZero]
    change v * ((∫ ω, L ω * B ω ∂μ) - (∫ ω, L ω ∂μ) * (∫ ω, B ω ∂μ)) + 0 = _
    simp only [hMean, hProd, zero_mul, sub_zero, add_zero]
  · change Var[B; μ] = (∫ ω, B ω ∂μ) * (1 - (∫ ω, B ω ∂μ))
    rw [variance_eq_sub hB]
    have he : B ^ 2 = B := by
      ext ω
      by_cases hx : L ω ∈ Ioi t <;> simp [Pi.pow_apply, B, observed, hx]
    rw [he]
    ring

theorem projection_heritability {L U : Ω → ℝ} (t v : ℝ) (hv : v ≠ 0)
    (hL : HasLaw L (gaussianReal 0 1) μ) (hU : MemLp U 2 μ)
    (hIndep : U ⟂ᵢ[μ] L) (hA : Var[v • L + U; μ] = v) :
    let B := observed t ∘ L
    let A := v • L + U
    let p := ∫ ω, B ω ∂μ
    (cov[A, B; μ] ^ 2 / Var[A; μ]) / Var[B; μ] =
      v * gaussianPDFReal 0 1 t ^ 2 / (p * (1 - p)) := by
  have ⟨hc, hb⟩ := liability_scale t v hL hU hIndep
  dsimp at hc hb ⊢
  rw [hc, hA, hb]
  congr 1
  field_simp

theorem gaussian_additive_environment_projection {A E : Ω → ℝ} (t : ℝ)
    {v w : ℝ≥0} (hv : v ≠ 0) (hTotal : v + w = 1)
    (hA : HasLaw A (gaussianReal 0 v) μ) (hE : HasLaw E (gaussianReal 0 w) μ)
    (hAE : A ⟂ᵢ[μ] E) :
    let B := observed t ∘ (A + E)
    let p := ∫ ω, B ω ∂μ
    (cov[A, B; μ] ^ 2 / Var[A; μ]) / Var[B; μ] =
      (v : ℝ) * gaussianPDFReal 0 1 t ^ 2 / (p * (1 - p)) := by
  let L := A + E
  let U := A - (v : ℝ) • L
  have hL : HasLaw L (gaussianReal 0 1) μ :=
    ⟨hA.aemeasurable.add hE.aemeasurable, by
      simpa [L, hTotal] using gaussianReal_add_gaussianReal_of_indepFun hAE hA hE⟩
  have ha := hA.memLp (memLp_id_gaussianReal 2)
  have he := hE.memLp (memLp_id_gaussianReal 2)
  have hl := hL.memLp (memLp_id_gaussianReal 2)
  have hu : MemLp U 2 μ := ha.sub (hl.const_smul _)
  have hva : Var[A; μ] = v := by
    rw [← variance_id_map hA.aemeasurable, hA.map_eq, variance_id_gaussianReal]
  have hvl : Var[L; μ] = 1 := by
    rw [← variance_id_map hL.aemeasurable, hL.map_eq, variance_id_gaussianReal, NNReal.coe_one]
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let total := fst + snd
  have hJoint : HasGaussianLaw (fun ω => (U ω, L ω)) μ := by
    simpa [U, L, fst, snd, total, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
      (IndepFun.hasGaussianLaw hA.hasGaussianLaw hE.hasGaussianLaw hAE).map_fun
        ((fst - (v : ℝ) • total).prod total)
  have hUL : cov[U, L; μ] = 0 := by
    change cov[A - (v : ℝ) • L, L; μ] = 0
    rw [covariance_sub_left ha (hl.const_smul _) hl, covariance_smul_left,
      covariance_self hL.aemeasurable, hvl, mul_one]
    change cov[A, A + E; μ] - (v : ℝ) = 0
    rw [covariance_add_right ha ha he, covariance_self hA.aemeasurable, hva,
      hAE.covariance_eq_zero ha he, add_zero, sub_self]
  have hRec : (v : ℝ) • L + U = A := by
    dsimp [U]
    abel
  have h := projection_heritability t (v : ℝ) (by exact_mod_cast hv) hL hu
    (hJoint.indepFun_of_covariance_eq_zero hUL) (by rwa [hRec])
  simpa only [hRec, L] using h

end Rhone.Statistics.ThresholdLiability
