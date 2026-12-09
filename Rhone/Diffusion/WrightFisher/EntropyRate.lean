/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DynamicEntropy
public import Rhone.Diffusion.WrightFisher.Selection.Poincare
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exponential entropy decay for regular selected Wright–Fisher marginals -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory InformationTheory Set Filter Polynomial
open scoped NNReal ENNReal Topology

theorem wrightMeasureSel_contDiff_poincare
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (theta1 + theta2) * Real.exp (-2 * |sigma|) *
      (∫ x, (g x - ∫ y, g y ∂wrightMeasureSel sigma theta1 theta2) ^ 2
        ∂wrightMeasureSel sigma theta1 theta2) ≤
      ∫ x, x * (1 - x) * deriv g x ^ 2 ∂wrightMeasureSel sigma theta1 theta2 := by
  let π := wrightMeasureSel sigma theta1 theta2
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hπ : ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun n => exists_polynomial_C1_approx_unit
    hg.continuous_deriv_one.continuousOn
    (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt) (hδ n)
  have hlim {a : ℝ} (f : ℕ → ℝ) (h : ∀ n, ‖f n - a‖ ≤ δ n) :
      Tendsto f atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδlim
      (fun n => norm_nonneg _) h
  have hpLim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => (p n).eval x) atTop (𝓝 (g x)) := hlim _ fun n => (hp n x hx).1
  have hpDLim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => (p n).derivative.eval x) atTop (𝓝 (deriv g x)) :=
    hlim _ fun n => (hp n x hx).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_deriv_one.continuousOn (s := Icc (0 : ℝ) 1))
  have hpBound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖(p n).eval x‖ ≤ 1 + C :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ((hp n x hx).1.trans (hδle n)) (hC x hx))
  have hpDBound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖(p n).derivative.eval x‖ ≤ 1 + D :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ((hp n x hx).2.trans (hδle n)) (hD x hx))
  let m (n : ℕ) := ∫ x, (p n).eval x ∂π
  have hmLim : Tendsto m atTop (𝓝 (∫ x, g x ∂π)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1 + C)
      (fun n => (p n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => hπ.mono (hpBound n)) (hπ.mono hpLim)
  have hmBound (n : ℕ) : ‖m n‖ ≤ 1 + C := by
    have hb := norm_integral_le_of_norm_le_const (hπ.mono (hpBound n))
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hb
  have hvarLim : Tendsto (fun n => ∫ x, ((p n).eval x - m n) ^ 2 ∂π) atTop
      (𝓝 (∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ((1 + C) + (1 + C)) ^ 2)
    · intro n
      exact (((p n).continuous.sub continuous_const).pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hπ] with x hx
      rw [norm_pow]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hpBound n x hx) (hmBound n))
    · filter_upwards [hπ] with x hx
      exact ((hpLim x hx).sub hmLim).pow 2
  have henergyLim : Tendsto (fun n => ∫ x, x * (1 - x) * (p n).derivative.eval x ^ 2 ∂π)
      atTop (𝓝 (∫ x, x * (1 - x) * deriv g x ^ 2 ∂π)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1 * (1 + D) ^ 2)
    · intro n
      exact (show Continuous (fun x : ℝ => x * (1 - x) * (p n).derivative.eval x ^ 2) by
        fun_prop).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hπ] with x hx
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
      have hw : x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x, hx.2]
      gcongr
      exact hpDBound n x hx
    · filter_upwards [hπ] with x hx
      exact tendsto_const_nhds.mul ((hpDLim x hx).pow 2)
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hvarLim) henergyLim
    (Eventually.of_forall fun n => wrightMeasureSel_polynomial_poincare sigma h1 h2 (p n))

theorem wrightMeasureSel_kl_le_fisher_of_contDiff_density
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x ∧ g x ≤ M)
    (hν : ν = (wrightMeasureSel sigma theta1 theta2).withDensity
      (fun x => ENNReal.ofReal (g x))) :
    ((theta1 + theta2) * Real.exp (-2 * |sigma|) / (2 * M)) *
      (klDiv ν (wrightMeasureSel sigma theta1 theta2)).toReal ≤
      (1 / 2 : ℝ) * ∫ x, x * (1 - x) * deriv g x ^ 2 / g x
        ∂wrightMeasureSel sigma theta1 theta2 := by
  let π := wrightMeasureSel sigma theta1 theta2
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hπ : ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  have hres : π.restrict (Icc (0 : ℝ) 1) = π := Measure.restrict_eq_self_of_ae_mem hπ
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : Integrable f π :=
    hres ▸ hf.integrableOn_compact isCompact_Icc
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  have hd : Measurable d := hg.continuous.measurable.ennreal_ofReal
  have hdReal : (fun x => (d x).toReal) =ᵐ[π] g :=
    hπ.mono fun x hx => ENNReal.toReal_ofReal (hbound x hx).1.le
  have hmass : (∫ x, g x ∂π) = 1 := by
    calc
      (∫ x, g x ∂π) = ∫ x, (d x).toReal • (1 : ℝ) ∂π := by
        apply integral_congr_ae
        filter_upwards [hdReal] with x hx
        rw [smul_eq_mul, mul_one]
        exact hx.symm
      _ = ∫ _ : ℝ, (1 : ℝ) ∂π.withDensity d :=
        (integral_withDensity_eq_integral_toReal_smul hd
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ))).symm
      _ = 1 := by rw [← hν]; simp
  have hKL : (klDiv ν π).toReal = ∫ x, klFun (g x) ∂π := by
    have hac : ν ≪ π := hν ▸ withDensity_absolutelyContinuous π d
    rw [toReal_klDiv_eq_integral_klFun hac]
    have hRN : ν.rnDeriv π =ᵐ[π] d := by
      rw [hν]
      exact Measure.rnDeriv_withDensity π hd
    apply integral_congr_ae
    filter_upwards [hRN, hdReal] with x hx hy
    exact congrArg klFun ((congrArg ENNReal.toReal hx).trans hy)
  have hchi : (klDiv ν π).toReal ≤ ∫ x, (g x - 1) ^ 2 ∂π := by
    rw [hKL]
    apply integral_mono_ae (hint (continuous_klFun.comp hg.continuous).continuousOn)
      (hint ((hg.continuous.sub continuous_const).pow 2).continuousOn)
    filter_upwards [hπ] with x hx
    change g x * Real.log (g x) + 1 - g x ≤ (g x - 1) ^ 2
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hbound x hx).1)
      (hbound x hx).1.le
    linarith only [hlog]
  let gap := (theta1 + theta2) * Real.exp (-2 * |sigma|)
  have hgap : 0 ≤ gap := (mul_pos (add_pos h1 h2) (Real.exp_pos _)).le
  have hP := wrightMeasureSel_contDiff_poincare sigma h1 h2 hg
  change gap * (∫ x, (g x - ∫ y, g y ∂π) ^ 2 ∂π) ≤ _ at hP
  rw [hmass] at hP
  let D (x : ℝ) := x * (1 - x) * deriv g x ^ 2
  have hDc : Continuous D := by
    have := hg.continuous_deriv_one
    unfold D
    fun_prop
  have hI : (∫ x, D x ∂π) ≤ M * ∫ x, D x / g x ∂π := by
    rw [← integral_const_mul]
    have hDivC : ContinuousOn (fun x => D x / g x) (Icc (0 : ℝ) 1) :=
      hDc.continuousOn.div hg.continuous.continuousOn fun x hx => (hbound x hx).1.ne'
    apply integral_mono_ae (hint hDc.continuousOn) (hint (continuousOn_const.mul hDivC))
    filter_upwards [hπ] with x hx
    change D x ≤ M * (D x / g x)
    rw [← mul_div_assoc, le_div_iff₀ (hbound x hx).1, mul_comm M (D x)]
    exact mul_le_mul_of_nonneg_left (hbound x hx).2
      (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _))
  have h := (mul_le_mul_of_nonneg_left hchi hgap).trans (hP.trans hI)
  change gap / (2 * M) * (klDiv ν π).toReal ≤
    (1 / 2 : ℝ) * ∫ x, D x / g x ∂π
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * M)]
  convert h using 1
  ring

theorem IsWrightFisherSelectionMutationInitialLaw.relativeEntropy_le_exp_of_contDiff_densities
    {sigma theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    {lo hi s t : ℝ} (hlo : 0 ≤ lo) (hs : s ∈ Ioo lo hi) (ht : t ∈ Ioo lo hi) (hst : s ≤ t)
    (ρ v : ℝ → ℝ → ℝ)
    (hmeas : ∀ u ∈ Ioo lo hi, Measurable (ρ u)) (hv : ∀ u ∈ Ioo lo hi, Measurable (v u))
    {m M B : ℝ} (hm : 0 < m)
    (hbound : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      ρ u x ∈ Icc m M ∧ ‖v u x‖ ≤ B)
    (hderiv : ∀ u ∈ Ioo lo hi, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ρ s x) (v u x) u)
    (hmarg : ∀ u ∈ Ioo lo hi, Q.map (fun w => w u.toNNReal) =
      (wrightMeasureSel sigma theta1 theta2).withDensity (fun x => ENNReal.ofReal (ρ u x)))
    (hsmooth : ∀ u ∈ Ioo lo hi, ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ρ u x = g x) :
    (klDiv (Q.map (fun w => w t.toNNReal)) (wrightMeasureSel sigma theta1 theta2)).toReal ≤
      Real.exp (-((theta1 + theta2) * Real.exp (-2 * |sigma|) / (2 * M)) * (t - s)) *
        (klDiv (Q.map (fun w => w s.toNNReal)) (wrightMeasureSel sigma theta1 theta2)).toReal := by
  let : IsProbabilityMeasure Q := hQ.1
  let π := wrightMeasureSel sigma theta1 theta2
  let rate := (theta1 + theta2) * Real.exp (-2 * |sigma|) / (2 * M)
  let H (u : ℝ) := (klDiv (Q.map (fun w => w u.toNNReal)) π).toReal
  have hM : 0 < M := by
    have hb := (hbound s hs 0 (by simp)).1
    exact hm.trans_le (hb.1.trans hb.2)
  have hDecay (u : ℝ) (hu : u ∈ Ioo lo hi) :
      ∃ d : ℝ, HasDerivAt H d u ∧ rate * H u + d ≤ 0 := by
    obtain ⟨g, hg, hgu⟩ := hsmooth u hu
    have hMap : Q.map (fun w => w u.toNNReal) = π.withDensity (fun x => ENNReal.ofReal (g x)) := by
      rw [hmarg u hu]
      apply withDensity_congr_ae
      have hπ : ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1 :=
        mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
      exact hπ.mono fun x hx => congrArg ENNReal.ofReal (hgu x hx)
    let : IsProbabilityMeasure (Q.map (fun w => w u.toNNReal)) :=
      (Measure.isProbabilityMeasure_map_iff (ContinuousMap.measurable_eval _).aemeasurable).2
        inferInstance
    have hFI := wrightMeasureSel_kl_le_fisher_of_contDiff_density sigma h1 h2
      (hg.of_le (by norm_num)) hM (fun x hx => by
        rw [← hgu x hx]
        exact ⟨hm.trans_le (hbound u hu x hx).1.1, (hbound u hu x hx).1.2⟩) hMap
    have hDeriv := hQ.hasDerivAt_relativeEntropy_of_contDiff_density h1 h2 hu
      (hlo.trans_lt hu.1) ρ v hmeas (hv u hu) hm hbound hderiv hmarg hg hgu
    refine ⟨_, hDeriv, ?_⟩
    change rate * H u + -(1 / 2 : ℝ) * (∫ x, x * (1 - x) * deriv g x ^ 2 / g x ∂π) ≤ 0
    change rate * H u ≤ (1 / 2 : ℝ) * ∫ x, x * (1 - x) * deriv g x ^ 2 / g x ∂π at hFI
    linarith only [hFI]
  let weighted (u : ℝ) := Real.exp (rate * u) * H u
  have hWeighted (u : ℝ) (hu : u ∈ Ioo lo hi) :
      ∃ d : ℝ, HasDerivAt weighted d u ∧ d ≤ 0 := by
    obtain ⟨d, hd, hd0⟩ := hDecay u hu
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (rate * u))
        (Real.exp (rate * u) * rate) u := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul rate).exp
    refine ⟨_, hexp.mul hd, ?_⟩
    calc
      _ = Real.exp (rate * u) * (rate * H u + d) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hd0
  have hanti : AntitoneOn weighted (Ioo lo hi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · intro u hu
      obtain ⟨_, hd, _⟩ := hWeighted u hu
      exact hd.continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro u hu
      obtain ⟨_, hd, _⟩ := hWeighted u hu
      exact hd.differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro u hu
      obtain ⟨_, hd, hnonpos⟩ := hWeighted u hu
      rw [hd.deriv]
      exact hnonpos
  have hle := hanti hs ht hst
  change H t ≤ Real.exp (-rate * (t - s)) * H s
  have h := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(rate * t))).le
  change Real.exp (-(rate * t)) * (Real.exp (rate * t) * H t) ≤
    Real.exp (-(rate * t)) * (Real.exp (rate * s) * H s) at h
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul, show -(rate * t) + rate * s = -rate * (t - s) by ring] at h
  exact h

end Rhone.Diffusion
