/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.L2Mixing
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Polynomial Beta L2 density and actual stationary L2 mixing -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction InnerProductSpace

theorem beta_polynomial_L2_dense
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : MemLp f 2 (ProbabilityTheory.betaMeasure a b))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ p : ℝ[X], (∫ z, (f z - p.eval z) ^ 2 ∂ProbabilityTheory.betaMeasure a b) < eps := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
  have hiB (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hf' : MemLp f (ENNReal.ofReal 2) beta := by
    simpa only [ENNReal.ofReal_ofNat] using hf
  obtain ⟨g, hg, hgmem'⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le
    (p := 2) (by norm_num) (show 0 < eps / 8 by positivity)
  have hgmem : MemLp (fun z => g z) 2 beta := by
    simpa only [ENNReal.ofReal_ofNat] using hgmem'
  have hfg : (∫ z, (f z - g z) ^ 2 ∂beta) ≤ eps / 8 := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hg
  let delta := Real.sqrt (eps / 8)
  have hd : 0 < delta := Real.sqrt_pos.2 (by positivity)
  have hd2 : delta ^ 2 = eps / 8 := Real.sq_sqrt (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    delta hd
  have hpmem : MemLp (fun z => p.eval z) 2 beta := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine MemLp.of_bound p.continuous.aestronglyMeasurable B ?_
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with z hz
    exact hB z hz
  have hifp : Integrable (fun z => (f z - p.eval z) ^ 2) beta :=
    (hf.sub hpmem).integrable_sq
  have hifg : Integrable (fun z => (f z - g z) ^ 2) beta :=
    (hf.sub hgmem).integrable_sq
  have higp : Integrable (fun z => (g z - p.eval z) ^ 2) beta :=
    hiB _ (by fun_prop)
  have hgp : (∫ z, (g z - p.eval z) ^ 2 ∂beta) ≤ eps / 8 := by
    have hh := norm_integral_le_of_norm_le_const (μ := beta) (C := eps / 8)
      (f := fun z : ℝ => (g z - p.eval z) ^ 2) (by
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnear : |g z - p.eval z| ≤ delta := by
          rw [abs_sub_comm]
          exact (hp z hz).le
        have hh := mul_self_le_mul_self (abs_nonneg _) hnear
        simpa only [← pow_two, sq_abs, hd2] using hh)
    have hn : 0 ≤ (∫ z, (g z - p.eval z) ^ 2 ∂beta) :=
      integral_nonneg fun z => sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn, probReal_univ, mul_one] using hh
  refine ⟨p, ?_⟩
  have hcomp : (∫ z, (f z - p.eval z) ^ 2 ∂beta) ≤
      2 * (∫ z, (f z - g z) ^ 2 ∂beta) + 2 * ∫ z, (g z - p.eval z) ^ 2 ∂beta := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hifg.const_mul 2) (higp.const_mul 2)]
    apply integral_mono_ae hifp ((hifg.const_mul 2).add (higp.const_mul 2))
    exact Filter.Eventually.of_forall fun z => by
      change (f z - p.eval z) ^ 2 ≤ 2 * (f z - g z) ^ 2 + 2 * (g z - p.eval z) ^ 2
      nlinarith [sq_nonneg (f z - 2 * g z + p.eval z)]
  change (∫ z, (f z - p.eval z) ^ 2 ∂beta) < eps
  linarith [hfg, hgp, hcomp]

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_L2_mixing
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ v : ℝ≥0, P.map (fun w => w v) = ProbabilityTheory.betaMeasure a b)
    (f : ℝ → ℝ) (hf : MemLp f 2 (ProbabilityTheory.betaMeasure a b))
    (s u : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    let m : ℝ := ∫ z, f z ∂ProbabilityTheory.betaMeasure a b
    let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
    let M : ℝ := ∫ w, H w ∂P
    |∫ w, (f (w (s + u)) - m) * (H w - M) ∂P| ≤
      Real.exp (-(a + b) * u / 2) *
        Real.sqrt (∫ z, (f z - m) ^ 2 ∂ProbabilityTheory.betaMeasure a b) *
        Real.sqrt (∫ w, (H w - M) ^ 2 ∂P) := by
  intro m H M
  classical
  have := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  let G : C(ℝ≥0, ℝ) → ℝ := fun w => H w - M
  have hHC : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hGC : Continuous G := hHC.sub continuous_const
  have hGbound (w : C(ℝ≥0, ℝ)) : ‖G w‖ ≤ ‖h‖ + |M| :=
    (norm_sub_le _ _).trans (add_le_add (h.norm_coe_le_norm _) (le_refl _))
  have hGmem : MemLp G 2 P := MemLp.of_bound hGC.aestronglyMeasurable (‖h‖ + |M|)
    (Filter.Eventually.of_forall hGbound)
  have hpull : MeasurePreserving (fun w : C(ℝ≥0, ℝ) => w (s + u)) P beta :=
    ⟨(continuous_eval_const (s + u)).measurable, hstat (s + u)⟩
  have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
  have hpmem (p : ℝ[X]) : MemLp (fun z => p.eval z) 2 beta := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine MemLp.of_bound p.continuous.aestronglyMeasurable B ?_
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with z hz
    exact hB z hz
  have hinner {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
      (g v : Ω → ℝ) (hg : MemLp g 2 ν) (hv : MemLp v 2 ν) :
      ⟪hg.toLp g, hv.toLp v⟫_ℝ = ∫ z, g z * v z ∂ν := by
    have _hprod : Integrable (g * v) ν := hg.integrable_mul hv
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hv.coeFn_toLp] with z hzg hzv
    rw [Real.inner_apply, hzg, hzv]
  have hnorm {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
      (g : Ω → ℝ) (hg : MemLp g 2 ν) :
      ‖hg.toLp g‖ = Real.sqrt (∫ z, (g z) ^ 2 ∂ν) := by
    rw [norm_eq_sqrt_real_inner, hinner ν g g hg hg]
    simp only [pow_two]
  let oneB : Lp ℝ 2 beta := (memLp_const (1 : ℝ)).toLp (fun _ : ℝ => 1)
  let mean : Lp ℝ 2 beta → ℝ := fun z => ⟪z, oneB⟫_ℝ
  let center : Lp ℝ 2 beta → Lp ℝ 2 beta := fun z => z - mean z • oneB
  let pull : Lp ℝ 2 beta →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun w : C(ℝ≥0, ℝ) => w (s + u)) hpull
  let GP : Lp ℝ 2 P := hGmem.toLp G
  have hmean (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      mean (hg.toLp g) = ∫ z, g z ∂beta := by
    change ⟪hg.toLp g, (memLp_const (1 : ℝ)).toLp (fun _ : ℝ => 1)⟫_ℝ = _
    rw [hinner beta g (fun _ => 1) hg (memLp_const 1)]
    simp only [mul_one]
  have hcent (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      center (hg.toLp g) =
        (hg.sub (memLp_const (∫ z, g z ∂beta))).toLp
          (fun z => g z - ∫ y, g y ∂beta) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hg.toLp g) (mean (hg.toLp g) • oneB), hg.coeFn_toLp,
      Lp.coeFn_smul (mean (hg.toLp g)) oneB,
      (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 beta).coeFn_toLp,
      (show MemLp (fun z => g z - ∫ y, g y ∂beta) 2 beta from
        hg.sub (memLp_const (∫ z, g z ∂beta))).coeFn_toLp] with z hs hzg hsmul h1 ht
    change (hg.toLp g - mean (hg.toLp g) • oneB) z = _
    have h1' : oneB z = 1 := h1
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hzg, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1', ht, hmean]
    simp only [mul_one]
  have hcentNorm (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      ‖center (hg.toLp g)‖ =
        Real.sqrt (∫ z, (g z - ∫ y, g y ∂beta) ^ 2 ∂beta) := by
    rw [hcent, hnorm]
  have hactualProduct (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      Integrable (fun w : C(ℝ≥0, ℝ) =>
        (g (w (s + u)) - ∫ z, g z ∂beta) * G w) P :=
    ((hg.sub (memLp_const (∫ z, g z ∂beta))).comp_measurePreserving hpull).integrable_mul
      hGmem
  have hcorr (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      ⟪pull (center (hg.toLp g)), GP⟫_ℝ =
        ∫ w, (g (w (s + u)) - ∫ z, g z ∂beta) * G w ∂P := by
    have _hactual := hactualProduct g hg
    rw [hcent]
    change ⟪Lp.compMeasurePreserving (fun w : C(ℝ≥0, ℝ) => w (s + u)) hpull
      ((hg.sub (memLp_const (∫ z, g z ∂beta))).toLp _), hGmem.toLp G⟫_ℝ = _
    rw [Lp.toLp_compMeasurePreserving]
    exact hinner P _ G _ hGmem
  have hc : Continuous center := by
    dsimp only [center, mean]
    fun_prop
  let S : Set (Lp ℝ 2 beta) := {z |
    |⟪pull (center z), GP⟫_ℝ| ≤
      Real.exp (-(a + b) * (u : ℝ) / 2) * ‖center z‖ * ‖GP‖}
  have hclosed : IsClosed S := isClosed_le
    ((pull.continuous.comp hc).inner continuous_const).abs
    ((continuous_const.mul hc.norm).mul continuous_const)
  have hpoly (p : ℝ[X]) : (hpmem p).toLp (fun z => p.eval z) ∈ S := by
    change |⟪pull (center ((hpmem p).toLp (fun z => p.eval z))), GP⟫_ℝ| ≤ _
    rw [hcorr, hcentNorm, hnorm P G hGmem]
    exact hP.mutation_stationary_polynomial_L2_mixing ha hb hstat p s u k r hr h
  choose pn hn using fun n : ℕ => beta_polynomial_L2_dense ha hb f hf
    (eps := (1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
  let Z : ℕ → Lp ℝ 2 beta := fun n => (hpmem (pn n)).toLp (fun z => (pn n).eval z)
  have hdist (n : ℕ) : dist (Z n) (hf.toLp f) < 1 / ((n : ℝ) + 1) := by
    rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub hf (hpmem (pn n)), hnorm]
    exact (Real.sqrt_lt' (by positivity)).2 (hn n)
  have hz : Tendsto Z atTop (nhds (hf.toLp f)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds heps)] with n hn
    exact (hdist n).trans hn
  have hmem : hf.toLp f ∈ S := hclosed.mem_of_tendsto hz
    (Filter.Eventually.of_forall fun n => hpoly (pn n))
  have _hactual := hactualProduct f hf
  change |⟪pull (center (hf.toLp f)), GP⟫_ℝ| ≤ _ at hmem
  rw [hcorr, hcentNorm, hnorm P G hGmem] at hmem
  exact hmem

end Rhone.Diffusion
