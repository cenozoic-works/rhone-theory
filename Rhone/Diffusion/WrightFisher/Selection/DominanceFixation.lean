/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.DominanceScale
public import Rhone.Diffusion.BinomialChainGeneratorLimit
public import Rhone.Diffusion.BinomialChainMoments
public import Rhone.Diffusion.ChainPathLimitDrift
public import Rhone.Diffusion.WrightFisher.Selection.FixationProbability

/-!
# First-hit fixation under diploid dominance

Source: durrett2008, Thm 7.7, pp. 263–264. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain
open scoped NNReal

def IsWrightFisherDominanceDiffusionLaw (gamma h x : ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsMartingaleSolution (wfDominanceGenerator gamma h) polynomialFunctions (Icc 0 1) x P

private theorem dominanceDrift_mem (h x : ℝ) (hh : h ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : wfDominanceDrift 1 h x ∈ Icc 0 (1 - x) := by
  have h1 : 0 ≤ h * (1 - x) := mul_nonneg hh.1 (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ (1 - h) * x := mul_nonneg (sub_nonneg.mpr hh.2) hx.1
  have h3 : 0 ≤ (1 - h) * (1 - x) := mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hx.2)
  have h4 : 0 ≤ h * x := mul_nonneg hh.1 hx.1
  have hb : h + (1 - 2 * h) * x ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith only [h1, h2], by nlinarith only [h3, h4]⟩
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  unfold wfDominanceDrift
  rw [one_mul, mul_right_comm]
  have hbound : x * (h + (1 - 2 * h) * x) ≤ 1 := by
    calc
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hb.2 hx.1
      _ = x := mul_one x
      _ ≤ 1 := hx.2
  refine ⟨mul_nonneg (mul_nonneg hx.1 hb.1) hx', ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound hx'

theorem wrightFisherDominanceDiffusionLaw_one_exists {h x : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ P : Measure C(ℝ≥0, ℝ), IsWrightFisherDominanceDiffusionLaw 1 h x P := by
  let b := wfDominanceDrift 1 h
  let q (N : ℕ) (z : ℝ) := z + b z / N
  have hq (N : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : q N z ∈ Icc (0 : ℝ) 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa [q] using hz
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (0 : ℝ) < N := zero_lt_one.trans_le hN'
    have hb := dominanceDrift_mem h z hh hz
    have hupper : b z / N ≤ 1 - z := (div_le_iff₀ hNp).2
      (hb.2.trans (le_mul_of_one_le_right (sub_nonneg.mpr hz.2) hN'))
    exact ⟨add_nonneg hz.1 (div_nonneg hb.1 hNp.le), by dsimp [q]; linarith only [hupper]⟩
  have hy01 (N : ℕ) (i : Fin (N + 1)) : ((i : ℕ) : ℝ) / N ∈ Icc 0 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact freq_mem_Icc hN i
  let K (N : ℕ) : CountKernel N :=
    fun i j => binomRow N (q N (((i : ℕ) : ℝ) / N)) j
  have hK (N : ℕ) : (K N).IsStochastic := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · exact binomRow_nonneg (hq N _ (hy01 N i)).1 (hq N _ (hy01 N i)).2 j
    · unfold K
      rw [Fin.sum_univ_eq_sum_range, sum_binomRow]
  let C (N : ℕ) := (K N).toFinChain (hK N)
  have hrow (N : ℕ) (i j : Fin (N + 1)) :
      (C N).P i j = binomRow N (q N (((i : ℕ) : ℝ) / N)) j := rfl
  have hshift : ∀ᶠ N : ℕ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, |q N z - z| ≤ 1 / N := by
    filter_upwards with N z hz
    have hb := dominanceDrift_mem h z hh hz
    have he : q N z - z = b z / N := by dsimp [q]; ring
    rw [he, abs_of_nonneg (div_nonneg hb.1 (Nat.cast_nonneg N))]
    exact div_le_div_of_nonneg_right (hb.2.trans (by linarith [hz.1])) (Nat.cast_nonneg N)
  have hgen : GeneratorLimit C (fun N => (N : ℝ)) (fun N i => ((i : ℕ) : ℝ) / N)
      (wfDriftGenerator b) polynomialFunctions := by
    apply binomialChain_drift_generatorLimit_polynomial C q hq hrow 1 zero_le_one
      hshift b (fun _ => 0) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with N hN z _
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have he : (N : ℝ) * (q N z - z) = b z := by
      dsimp [q]
      field_simp
      ring
    simp [he]
  obtain ⟨hβ0, hv0, hq0⟩ := binomialChain_moment_bounds C q hq hrow 1 zero_le_one hshift
  have hβ : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      |(C N).expect (fun j => ((j : ℕ) : ℝ) / N) z - ((z : ℕ) : ℝ) / N| ≤ 2 / N := by
    filter_upwards [hβ0] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N))
  have hv : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (C N).expect (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) z ≤ 2 / N := by
    filter_upwards [hv0] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N))
  have hq' : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (C N).expect (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) z ≤
        (19 / 2 / (N : ℝ)) / N := by
    filter_upwards [hq0] with N hN z
    simpa only [one_pow, mul_one, show (3 / 2 + 8 : ℝ) = 19 / 2 by norm_num,
      div_div, sq, mul_assoc]
      using hN z
  have hD : ∀ f ∈ polynomialFunctions, Continuous f ∧ Continuous (wfDriftGenerator b f) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.continuous, ?_⟩
    have he : wfDriftGenerator b (fun z => p.eval z) = fun z =>
        z * (1 - z) / 2 * p.derivative.derivative.eval z + b z * p.derivative.eval z :=
      funext fun z => by rw [wfDriftGenerator, wfGenerator_eval, Polynomial.deriv]
    rw [he]
    dsimp [b, wfDominanceDrift]
    fun_prop
  have hle (N : ℕ) : ⌊x * N⌋₊ < N + 1 := by
    have hbound : x * N ≤ N := by nlinarith [hx.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact Nat.lt_succ_of_le ((Nat.floor_le_of_le hbound).trans (by simp))
  let i (N : ℕ) : Fin (N + 1) := ⟨⌊x * N⌋₊, hle N⟩
  have hi : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have hlo : Tendsto (fun N : ℕ => x - 1 / (N : ℝ)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      have hfloor : x * N - 1 < ⌊x * N⌋₊ := by linarith [Nat.lt_floor_add_one (x * N)]
      have he : x - 1 / (N : ℝ) = (x * N - 1) / N := by field_simp
      rw [he]
      exact div_le_div_of_nonneg_right hfloor.le hNp.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hNp]
      exact Nat.floor_le (mul_nonneg hx.1 hNp.le)
  exact exists_isMartingaleSolution_of_chains_of_drift C (fun N i => ((i : ℕ) : ℝ) / N)
    (fun N => (N : ℝ)) i hy01 tendsto_natCast_atTop_atTop 2 (fun N => (19 / 2 : ℝ) / N)
    hβ hv hq' (tendsto_const_div_atTop_nhds_zero_nat _) hgen hD hi

theorem IsWrightFisherDominanceDiffusionLaw.first_one_before_zero_probability
    {gamma h x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDominanceDiffusionLaw gamma h x P) :
    P wfFirstOneBeforeZero = ENNReal.ofReal (wfDominanceScale gamma h x) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨hs, hp⟩ := wfDominanceScale_smooth gamma h
  let b := wfDominanceDrift gamma h
  have hb : Continuous b := by
    change Continuous (fun z : ℝ => gamma * z * (1 - z) * (h + (1 - 2 * h) * z))
    fun_prop
  have hz := wfDominanceScale_zero gamma h
  have h1 := wfDominanceScale_one gamma h
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv (wfDominanceScale gamma h) z := fun z _ => hp z
  have hg : ∀ z, wfDriftGenerator b (wfDominanceScale gamma h) z = 0 :=
    wfDominanceGenerator_scale gamma h
  obtain ⟨m, _, hm, _, hgeo⟩ := normalizedScale_geometry hs hz h1 hpos
  have hrange {z : ℝ} (hzi : z ∈ Icc (0 : ℝ) 1) : wfDominanceScale gamma h z ∈ Icc 0 1 := by
    have hh := hgeo z hzi
    refine ⟨(mul_nonneg hm.le hzi.1).trans hh.2.2.1, ?_⟩
    have hl := mul_nonneg hm.le (sub_nonneg.mpr hzi.2)
    linarith only [hl, hh.2.2.2.2.1]
  have habs := boundary_absorbing_ae_of_harmonic_scale hb hs hz h1 hpos hg hP
  obtain ⟨K, _, hK⟩ := interiorOccupation_bound_of_harmonic_scale hb hs hz h1 hpos hg
  exact first_one_before_zero_probability_of_harmonic_scale hb hs hz h1 hrange hg hP
    habs (boundary_hit_ae_of_interiorOccupation_le hP.mem (hK hP))

theorem wrightFisherDominance_haldane_sieve_counterexample :
    ∃ dominant recessive : Measure C(ℝ≥0, ℝ),
      IsWrightFisherDominanceDiffusionLaw 1 1 (9 / 10) dominant ∧
      IsWrightFisherDominanceDiffusionLaw 1 0 (9 / 10) recessive ∧
      dominant wfFirstOneBeforeZero < recessive wfFirstOneBeforeZero := by
  have hx : (9 / 10 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨D, hD⟩ := wrightFisherDominanceDiffusionLaw_one_exists
    (show (1 : ℝ) ∈ Icc 0 1 by simp) hx
  obtain ⟨R, hR⟩ := wrightFisherDominanceDiffusionLaw_one_exists
    (show (0 : ℝ) ∈ Icc 0 1 by simp) hx
  refine ⟨D, R, hD, hR, ?_⟩
  rw [hD.first_one_before_zero_probability, hR.first_one_before_zero_probability]
  have hs : 0 ≤ wfDominanceScale 1 1 (9 / 10) := by
    unfold wfDominanceScale
    exact div_nonneg
      (intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ => (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ => (Real.exp_pos _).le)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).2 wfDominanceScale_haldane_counterexample

end Rhone.Diffusion
