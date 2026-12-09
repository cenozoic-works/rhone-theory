/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.InfinitesimalPedigreeLinkageBlocks
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.LevyConvergence
/-! # Disappearing linkage blocks recover the joint infinitesimal law -/
@[expose] public section
open MeasureTheory ProbabilityTheory Rhone.Combinatorics Filter Topology RealInnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Rhone.Statistics

private theorem exp_nonpos_sub_le (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    ‖Real.exp x - Real.exp y‖ ≤ ‖x - y‖ := by
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (C := 1) (fun u _ => Real.differentiableAt_exp)
    (fun u hu => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos u).le]
      exact Real.exp_le_one_iff.mpr hu) hy hx
  simpa only [one_mul] using h

private theorem integral_norm_from_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω - ∫ z, f z ∂μ‖ ∂μ) ≤ Real.sqrt (variance f μ) := by
  let m := ∫ z, f z ∂μ
  let g := fun ω => ‖f ω - m‖
  have hg : MemLp g 2 μ := (hf.sub (memLp_const m)).norm
  have hn := variance_nonneg g μ
  rw [variance_eq_sub hg] at hn
  have he : (∫ ω, g ω ^ 2 ∂μ) = variance f μ := by
    rw [variance_eq_integral hf.aemeasurable]
    simp [g, m, Real.norm_eq_abs]
  change 0 ≤ (∫ ω, g ω ^ 2 ∂μ) - (∫ ω, g ω ∂μ)^2 at hn
  rw [he] at hn
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hn)

private theorem centered_gaussian_mixture_charFun_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hf₀ : ∀ ω, 0 ≤ f ω) :
    ‖(∫ ω, (Real.exp (-(f ω) / 2) : ℂ) ∂μ) -
      (Real.exp (-(∫ z, f z ∂μ) / 2) : ℂ)‖ ≤ Real.sqrt (variance f μ) / 2 := by
  let m := ∫ z, f z ∂μ
  let e := fun x : ℝ => (Real.exp (-x / 2) : ℂ)
  have hm : 0 ≤ m := integral_nonneg hf₀
  have hnorm (ω : Ω) : ‖e (f ω)‖ ≤ 1 := by
    simp only [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf₀ ω)) (by norm_num))
  have he : Continuous e := by fun_prop
  have hi : Integrable (fun ω => e (f ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (he.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall hnorm)
  have hd : Integrable (fun ω => ‖f ω - m‖ / 2) μ :=
    ((hf.sub (memLp_const m)).norm.integrable (by norm_num)).div_const _
  have hp (ω : Ω) : ‖e (f ω) - e m‖ ≤ ‖f ω - m‖ / 2 := by
    have h := exp_nonpos_sub_le (-f ω / 2) (-m / 2) (by linarith [hf₀ ω]) (by linarith)
    have heq : -f ω / 2 - (-m / 2) = -(f ω - m) / 2 := by ring
    rw [heq, norm_div, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    simpa only [e, ← Complex.ofReal_sub, Complex.norm_real] using h
  change ‖(∫ ω, e (f ω) ∂μ) - e m‖ ≤ _
  have hc : (∫ _ : Ω, e m ∂μ) = e m := by simp
  rw [← hc, ← integral_sub hi (integrable_const _)]
  calc
    _ ≤ ∫ ω, ‖e (f ω) - e m‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f ω - m‖ / 2 ∂μ := integral_mono
      (hi.sub (integrable_const _)).norm hd hp
    _ ≤ _ := by
      rw [integral_div]
      exact div_le_div_of_nonneg_right (integral_norm_from_variance hf) (by norm_num)

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem linkage_block_probe_charFun_error (P : Pedigree n) (v : NNReal) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1) (t : Fin n → ℝ)
    {δ : ℝ} (hwδ : ∀ k, w k ≤ δ) :
    ‖charFun (((Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
      (Measure.pi fun _ : ι => blockCoinLaw n)).map
        (fun ω => ∑ i, t i * linkageBlockTrait P w ω.1 ω.2 i)) 1 -
      (Real.exp (-(∑ i, ∑ j, (t i * t j) * ((v : ℝ) * identityByDescent P i j)) / 2) : ℂ)‖ ≤
      Real.sqrt (variance (oneBlockProbeVariance P v t) (blockCoinLaw n) * δ) / 2 := by
  rw [linkage_block_probe_charFun P v w hw₀ t,
    ← linkageBlockProbeVariance_mean P (v : ℝ) w hw t]
  refine (centered_gaussian_mixture_charFun_bound (linkageBlockProbeVariance_memLp P v w t)
    (linkageBlockProbeVariance_nonneg P v v.coe_nonneg w hw₀ t)).trans ?_
  exact div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (linkageBlockProbeVariance_variance_le P v w t hw hw₀ hwδ)) (by norm_num)

theorem linkage_block_joint_tendsto (P : Pedigree n) (v : NNReal) (B : ℕ → ℕ)
    (w : ∀ M, Fin (B M) → ℝ) (hw₀ : ∀ M k, 0 ≤ w M k) (hw : ∀ M, ∑ k, w M k = 1)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hwδ : ∀ M k, w M k ≤ δ M) :
    TendstoInDistribution
      (fun M (ω : (Fin (B M) → Fin n → ℝ) × (Fin (B M) → Fin n → Bool)) =>
        linkageBlockTrait P (w M) ω.1 ω.2)
      atTop (reconstructTrait P)
      (fun M => (Measure.pi fun _ : Fin (B M) => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
        (Measure.pi fun _ : Fin (B M) => blockCoinLaw n))
      (Measure.pi fun k => gaussianReal 0 (segregationVariance P v k).toNNReal) := by
  let G (M : ℕ) := (Measure.pi fun _ : Fin (B M) =>
    Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
      (Measure.pi fun _ : Fin (B M) => blockCoinLaw n)
  let R := Measure.pi fun k => gaussianReal 0 (segregationVariance P v k).toNNReal
  let U (M : ℕ) (ω : (Fin (B M) → Fin n → ℝ) × (Fin (B M) → Fin n → Bool)) :=
    WithLp.toLp 2 (linkageBlockTrait P (w M) ω.1 ω.2)
  let Z := fun z => WithLp.toLp 2 (reconstructTrait P z)
  have hU (M : ℕ) : Measurable (U M) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
      (measurable_linkageBlockTrait P (w M))
  have hZ : Measurable Z := ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_reconstructTrait P)).measurable
  have hvec : TendstoInDistribution U atTop Z G R := by
    apply TendstoInDistribution.of_tendsto_charFun (fun M => (hU M).aemeasurable) hZ.aemeasurable
    intro t
    let p := fun i : Fin n => t i
    let V := ∑ i, ∑ j, (p i * p j) * ((v : ℝ) * identityByDescent P i j)
    have hV : 0 ≤ V := by
      rw [show V = _ from (linkageBlockProbeVariance_mean P (v : ℝ) (w 0) (hw 0) p).symm]
      exact integral_nonneg (linkageBlockProbeVariance_nonneg P v v.coe_nonneg (w 0) (hw₀ 0) p)
    have hu (M : ℕ) : (fun ω => ⟪U M ω, t⟫) = fun ω =>
        ∑ i, p i * linkageBlockTrait P (w M) ω.1 ω.2 i := by
      funext ω
      simp only [U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rfl
    have hz : (fun z => ⟪Z z, t⟫) = fun z => ∑ i, p i * reconstructTrait P z i := by
      funext z
      simp only [Z, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rfl
    have hr := (reconstructed_gaussian_projection_ibd P (gaussianReal 0 v)
      (memLp_id_gaussianReal 2) p).map_eq
    simp only [variance_id_gaussianReal] at hr
    change R.map (fun z => ∑ i, p i * reconstructTrait P z i) = gaussianReal 0 V.toNNReal at hr
    have hzchar : charFun (R.map Z) t = (Real.exp (-V / 2) : ℂ) := by
      rw [charFun_map_eq_charFun_map_inner_one hZ.aemeasurable t, hz, hr,
        charFun_gaussianReal, Complex.ofReal_exp]
      have hco := Real.coe_toNNReal V hV
      push_cast
      simp [hco, neg_div]
    rw [hzchar, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun M => Real.sqrt
        (variance (oneBlockProbeVariance P v p) (blockCoinLaw n) * δ M) / 2) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero, zero_div] using
        ((hδ.const_mul (variance (oneBlockProbeVariance P v p) (blockCoinLaw n))).sqrt.div_const 2)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hlim
    rw [charFun_map_eq_charFun_map_inner_one (hU M).aemeasurable t, hu M]
    exact linkage_block_probe_charFun_error P v (w M) (hw₀ M) (hw M) p (hwδ M)
  exact hvec.continuous_comp (g := WithLp.ofLp) (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))

end Rhone.Statistics
