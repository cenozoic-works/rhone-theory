/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.Information
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Discrete-generation haploid genetic hitchhiking along the logistic sweep

The haploid Wright–Fisher selection step `wfSelectedFrequency s` iterated from founder frequency
`1 / (2N)` reproduces the exact logistic trajectory `haploidLogisticFreq N s t` at every integer
generation `t`. Along this discrete sweep, the exact per-generation crossing probability of a
linked neutral lineage tends to `1 - exp (-a)` as `N → ∞` with `r_N log(2N) / s → a`.

Source: durrett2008, sec. 6.5, Thm. 6.12, eq. (6.31), pp. 226–227 and Thm. 6.14, p. 231. -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory Set Topology

/-- Logistic sweep frequency started at `1 / (2 * N)` with selection parameter `s`. -/
noncomputable def haploidLogisticFreq (N : ℕ) (s t : ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * Real.exp (s * t) /
    (1 - 1 / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ))) * Real.exp (s * t))

/-- Duration `2 * log (2N - 1) / s` from `1 / (2N)` to `1 - 1 / (2N)`. -/
noncomputable def haploidSweepDuration (N : ℕ) (s : ℝ) : ℝ :=
  2 * Real.log (2 * (N : ℝ) - 1) / s

/-- Number of discrete generations `⌈2 * log (2N - 1) / s⌉` spanning the sweep. -/
noncomputable def haploidSweepSteps (N : ℕ) (s : ℝ) : ℕ :=
  Nat.ceil (haploidSweepDuration N s)

/-- Exact discrete-generation escape probability of a neutral lineage linked at recombination
rate `r` to a selected allele following the haploid Wright–Fisher mean trajectory. -/
noncomputable def haploidSweepEscapeProb (N : ℕ) (r s : ℝ) : ℝ :=
  1 - ∏ t ∈ range (haploidSweepSteps N s),
    (1 - r * (1 - (wfSelectedFrequency s)^[t] (1 / (2 * (N : ℝ)))))

private theorem logisticDenom_pos {N : ℕ} (hN : 1 ≤ N) (s t : ℝ) :
    0 < 1 - 1 / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ))) * Real.exp (s * t) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / (2 * (N : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h2 : 0 < (1 / (2 * (N : ℝ))) * Real.exp (s * t) := by positivity
  linarith

/-- Iterating the haploid Wright–Fisher selection map `wfSelectedFrequency s` from `1 / (2N)`
equals the logistic trajectory at every integer generation `t`. -/
theorem wfSelectedFrequency_iterate_eq_logistic {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (t : ℕ) :
    (wfSelectedFrequency s)^[t] (1 / (2 * (N : ℝ))) = haploidLogisticFreq N s (t : ℝ) := by
  induction t with
  | zero =>
    simp [haploidLogisticFreq]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    set x0 : ℝ := 1 / (2 * (N : ℝ))
    have hD : 0 < 1 - x0 + x0 * Real.exp (s * (t : ℝ)) := logisticDenom_pos hN s t
    have hD' : 0 < 1 - x0 + x0 * Real.exp (s * ((t + 1 : ℕ) : ℝ)) :=
      logisticDenom_pos hN s (t + 1 : ℕ)
    have hexp : Real.exp (s * ((t + 1 : ℕ) : ℝ)) = Real.exp s * Real.exp (s * (t : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    unfold wfSelectedFrequency wfSelectionNormalizer haploidLogisticFreq
    change Real.exp s * (x0 * Real.exp (s * (t : ℝ)) / (1 - x0 + x0 * Real.exp (s * (t : ℝ)))) /
        (1 - x0 * Real.exp (s * (t : ℝ)) / (1 - x0 + x0 * Real.exp (s * (t : ℝ))) +
          Real.exp s * (x0 * Real.exp (s * (t : ℝ)) / (1 - x0 + x0 * Real.exp (s * (t : ℝ))))) =
      x0 * Real.exp (s * ((t + 1 : ℕ) : ℝ)) /
        (1 - x0 + x0 * Real.exp (s * ((t + 1 : ℕ) : ℝ)))
    rw [hexp] at hD' ⊢
    field_simp [hD.ne', hD'.ne']
    ring

theorem one_sub_haploidLogisticFreq_eq {N : ℕ} (hN : 1 ≤ N) (s t : ℝ) :
    1 - haploidLogisticFreq N s t =
      (1 - 1 / (2 * (N : ℝ))) /
        (1 - 1 / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ))) * Real.exp (s * t)) := by
  set x0 : ℝ := 1 / (2 * (N : ℝ))
  have hD : 1 - x0 + x0 * Real.exp (s * t) ≠ 0 := (logisticDenom_pos hN s t).ne'
  unfold haploidLogisticFreq
  change 1 - x0 * Real.exp (s * t) / (1 - x0 + x0 * Real.exp (s * t)) =
    (1 - x0) / (1 - x0 + x0 * Real.exp (s * t))
  rw [sub_eq_iff_eq_add, ← add_div, div_self hD]

theorem one_sub_haploidLogisticFreq_mem {N : ℕ} (hN : 1 ≤ N) (s t : ℝ) :
    0 < 1 - haploidLogisticFreq N s t ∧ 1 - haploidLogisticFreq N s t ≤ 1 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < 1 - 1 / (2 * (N : ℝ)) := by
    have : 1 / (2 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hD := logisticDenom_pos hN s t
  rw [one_sub_haploidLogisticFreq_eq hN]
  refine ⟨div_pos h1 hD, (div_le_one hD).2 ?_⟩
  have : 0 < (1 / (2 * (N : ℝ))) * Real.exp (s * t) := by positivity
  linarith

theorem one_sub_haploidLogisticFreq_antitone {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    1 - haploidLogisticFreq N s t₂ ≤ 1 - haploidLogisticFreq N s t₁ := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < 1 - 1 / (2 * (N : ℝ)) := by
    have : 1 / (2 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  rw [one_sub_haploidLogisticFreq_eq hN, one_sub_haploidLogisticFreq_eq hN]
  refine div_le_div_of_nonneg_left h1.le (logisticDenom_pos hN s t₁) ?_
  have hexp : Real.exp (s * t₁) ≤ Real.exp (s * t₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hs.le)
  have hx0 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hexp hx0]

/-- Exact continuous integral of `1 - x(t)` across the logistic sweep. -/
theorem integral_one_sub_haploidLogisticFreq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..haploidSweepDuration N s, (1 - haploidLogisticFreq N s t) =
      Real.log (2 * (N : ℝ) - 1) / s := by
  have hN1 : 1 ≤ N := by omega
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x0 : ℝ := 1 / (2 * (N : ℝ)) with hx0
  have hg : ∀ t : ℝ, 0 < 1 - x0 + x0 * Real.exp (s * t) := fun t => logisticDenom_pos hN1 s t
  set F : ℝ → ℝ := fun t => t - (1 / s) * Real.log (1 - x0 + x0 * Real.exp (s * t)) with hF
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (haploidSweepDuration N s),
      HasDerivAt F ((1 - x0) / (1 - x0 + x0 * Real.exp (s * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => 1 - x0 + x0 * Real.exp (s * u))
        (x0 * (Real.exp (s * t) * s)) t := by
      have := ((hasDerivAt_id t).const_mul s).exp
      simpa using (this.const_mul x0).const_add (1 - x0)
    have h2 := (h1.log (hg t).ne').const_mul (1 / s)
    refine ((hasDerivAt_id' t).sub h2).congr_deriv ?_
    have hd := (hg t).ne'
    field_simp [hd, hs.ne']
    ring
  have hcont : Continuous fun t : ℝ => (1 - x0) / (1 - x0 + x0 * Real.exp (s * t)) :=
    Continuous.div continuous_const (by fun_prop) fun t => (hg t).ne'
  rw [intervalIntegral.integral_congr (g := fun t => (1 - x0) / (1 - x0 + x0 * Real.exp (s * t)))
    (fun t _ => one_sub_haploidLogisticFreq_eq hN1 s t)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hL : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hT : Real.exp (s * haploidSweepDuration N s) = (2 * (N : ℝ) - 1) ^ 2 := by
    unfold haploidSweepDuration
    rw [show s * (2 * Real.log (2 * (N : ℝ) - 1) / s) =
        Real.log (2 * (N : ℝ) - 1) + Real.log (2 * (N : ℝ) - 1) by field_simp [hs.ne']; ring,
      Real.exp_add, Real.exp_log hL, sq]
  have hgT : 1 - x0 + x0 * (2 * (N : ℝ) - 1) ^ 2 = 2 * (N : ℝ) - 1 := by
    rw [hx0]
    field_simp
    ring
  simp only [hF, hT, hgT, mul_zero, Real.exp_zero, mul_one]
  have hsum1 : 1 - x0 + x0 = 1 := by ring
  rw [hsum1, Real.log_one]
  unfold haploidSweepDuration
  field_simp [hs.ne']
  ring

/-- Two-sided integral comparison sandwich for the discrete-generation sum of `1 - x_t`. -/
theorem discreteSweepSum_bounds {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) :
    let S := ∑ t ∈ range (haploidSweepSteps N s), (1 - haploidLogisticFreq N s (t : ℝ))
    Real.log (2 * (N : ℝ) - 1) / s ≤ S ∧ S ≤ Real.log (2 * (N : ℝ) - 1) / s + 2 := by
  intro S
  have hN1 : 1 ≤ N := by omega
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let g : ℝ → ℝ := fun t => 1 - haploidLogisticFreq N s t
  let D : ℝ := haploidSweepDuration N s
  let T : ℕ := haploidSweepSteps N s
  have hD0 : 0 ≤ D := by
    unfold D haploidSweepDuration
    exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))) hs.le
  have hDT : D ≤ (T : ℝ) := Nat.le_ceil D
  have hTD1 : (T : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0
  have hcont : Continuous g := by
    have heq : g = fun t => (1 - 1 / (2 * (N : ℝ))) /
        (1 - 1 / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ))) * Real.exp (s * t)) :=
      funext (one_sub_haploidLogisticFreq_eq hN1 s)
    rw [heq]
    exact Continuous.div continuous_const (by fun_prop) fun t => (logisticDenom_pos hN1 s t).ne'
  have hadj : ∑ t ∈ range T, ∫ u in (t : ℝ)..((t + 1 : ℕ) : ℝ), g u =
      ∫ u in (0 : ℝ)..(T : ℝ), g u := by
    simpa only [Nat.cast_zero] using
      intervalIntegral.sum_integral_adjacent_intervals (a := fun t : ℕ => (t : ℝ))
        (f := g) (n := T) fun k _ => hcont.intervalIntegrable _ _
  have hstep_le (t : ℕ) : ∫ u in (t : ℝ)..((t + 1 : ℕ) : ℝ), g u ≤ g (t : ℝ) := by
    have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hle (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := g (t : ℝ)))
      fun u hu => one_sub_haploidLogisticFreq_antitone hN1 hs hu.1
    simpa [Nat.cast_add] using h1
  have hge_step (t : ℕ) : g ((t + 1 : ℕ) : ℝ) ≤ ∫ u in (t : ℝ)..((t + 1 : ℕ) : ℝ), g u := by
    have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hle
      (intervalIntegrable_const (c := g ((t + 1 : ℕ) : ℝ))) (hcont.intervalIntegrable _ _)
      fun u hu => one_sub_haploidLogisticFreq_antitone hN1 hs hu.2
    simpa [Nat.cast_add] using h1
  have hsplit : ∫ u in (0 : ℝ)..(T : ℝ), g u =
      (∫ u in (0 : ℝ)..D, g u) + ∫ u in D..(T : ℝ), g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 D) (hcont.intervalIntegrable D T)).symm
  have htail_nonneg : 0 ≤ ∫ u in D..(T : ℝ), g u :=
    intervalIntegral.integral_nonneg hDT fun u _ => (one_sub_haploidLogisticFreq_mem hN1 s u).1.le
  have htail_le : ∫ u in D..(T : ℝ), g u ≤ 1 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hDT (hcont.intervalIntegrable D T)
      (intervalIntegrable_const (c := (1 : ℝ)))
      fun u _ => (one_sub_haploidLogisticFreq_mem hN1 s u).2
    have h2 : ∫ _ in D..(T : ℝ), (1 : ℝ) = (T : ℝ) - D := by simp
    linarith
  have hI := integral_one_sub_haploidLogisticFreq hN hs
  constructor
  · calc
      Real.log (2 * (N : ℝ) - 1) / s = ∫ u in (0 : ℝ)..D, g u := hI.symm
      _ ≤ ∫ u in (0 : ℝ)..(T : ℝ), g u := by linarith
      _ = ∑ t ∈ range T, ∫ u in (t : ℝ)..((t + 1 : ℕ) : ℝ), g u := hadj.symm
      _ ≤ S := sum_le_sum fun t _ => hstep_le t
  · have hshift : S ≤ g 0 + ∑ t ∈ range T, g ((t + 1 : ℕ) : ℝ) := by
      have hsucc : S + g (T : ℝ) = g 0 + ∑ t ∈ range T, g ((t + 1 : ℕ) : ℝ) := by
        change (∑ t ∈ range T, g (t : ℝ)) + g (T : ℝ) = _
        rw [← sum_range_succ, sum_range_succ', Nat.cast_zero, add_comm]
      have hgT : 0 ≤ g (T : ℝ) := (one_sub_haploidLogisticFreq_mem hN1 s T).1.le
      linarith
    have hg0 : g 0 ≤ 1 := (one_sub_haploidLogisticFreq_mem hN1 s 0).2
    have hsum_le : ∑ t ∈ range T, g ((t + 1 : ℕ) : ℝ) ≤ ∫ u in (0 : ℝ)..(T : ℝ), g u := by
      rw [← hadj]
      exact sum_le_sum fun t _ => hge_step t
    linarith

/-- At complete linkage (`r = 0`), a neutral lineage never crosses out of the sweeping
background during the discrete haploid sweep. -/
theorem haploidSweepEscapeProb_zero (N : ℕ) (s : ℝ) :
    haploidSweepEscapeProb N 0 s = 0 := by
  simp [haploidSweepEscapeProb]

private theorem log_one_sub_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have habs := abs_le.mp hu
  have hpos : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  have hdiff : 0 ≤ (1 - (1 - u)⁻¹) - (-u - 2 * u ^ 2) := by
    have heq : (1 - (1 - u)⁻¹) - (-u - 2 * u ^ 2) = u ^ 2 * (1 - 2 * u) / (1 - u) := by
      field_simp [hpos.ne']
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) hpos.le
  linarith

private theorem haploid_log_ratio_tendsto :
    Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ) - 1) / Real.log (2 * (N : ℝ)))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hinv : Tendsto (fun N : ℕ =>
      Real.log (1 - 1 / (2 * (N : ℝ))) / Real.log (2 * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 - 1 / (2 * (N : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ))) atTop (𝓝 0) := by
        have := (tendsto_natCast_atTop_atTop.const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
        exact this.congr fun N => by simp [one_div]
      simpa using h0.const_sub 1
    have h2 : Tendsto (fun N : ℕ => Real.log (1 - 1 / (2 * (N : ℝ)))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
      simpa [Function.comp_def] using h
    exact h2.div_atTop hlog
  have hadd : Tendsto (fun N : ℕ =>
      1 + Real.log (1 - 1 / (2 * (N : ℝ))) / Real.log (2 * (N : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using hinv.const_add 1
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogpos : Real.log (2 * (N : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have h1sub : 0 < 1 - 1 / (2 * (N : ℝ)) := by
    have : 1 / (2 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hsplit : Real.log (2 * (N : ℝ) - 1) =
      Real.log (2 * (N : ℝ)) + Real.log (1 - 1 / (2 * (N : ℝ))) := by
    rw [← Real.log_mul (by positivity) h1sub.ne']
    congr 1
    field_simp
  rw [hsplit]
  field_simp [hlogpos]

/-- Under the haploid logistic-sweep approximation, if `N → ∞` and `r_N log(2N) / s → a`,
the discrete-generation crossing probability converges to `1 - exp (-a)`. -/
theorem haploidSweepEscapeProb_tendsto (s : ℝ) (hs : 0 < s) (a : ℝ) (r : ℕ → ℝ)
    (hr : Tendsto (fun N : ℕ => r N * Real.log (2 * (N : ℝ)) / s) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => haploidSweepEscapeProb N (r N) s) atTop (𝓝 (1 - Real.exp (-a))) := by
  let S : ℕ → ℝ := fun N =>
    ∑ t ∈ range (haploidSweepSteps N s), (1 - haploidLogisticFreq N s (t : ℝ))
  have hlog : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hslog : Tendsto (fun N : ℕ => s / Real.log (2 * (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have hprod : Tendsto (fun N : ℕ =>
        (r N * Real.log (2 * (N : ℝ)) / s) * (s / Real.log (2 * (N : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.mul hslog
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogne : Real.log (2 * (N : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hs.ne', hlogne]
  have hbase : Tendsto (fun N : ℕ => r N * (Real.log (2 * (N : ℝ) - 1) / s)) atTop (𝓝 a) := by
    have hm : Tendsto (fun N : ℕ => (r N * Real.log (2 * (N : ℝ)) / s) *
        (Real.log (2 * (N : ℝ) - 1) / Real.log (2 * (N : ℝ)))) atTop (𝓝 a) := by
      simpa only [mul_one] using hr.mul haploid_log_ratio_tendsto
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogne : Real.log (2 * (N : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hs.ne', hlogne]
  have hrS : Tendsto (fun N : ℕ => r N * S N) atTop (𝓝 a) := by
    have hdiff : Tendsto (fun N : ℕ => r N * S N - r N * (Real.log (2 * (N : ℝ) - 1) / s))
        atTop (𝓝 0) := by
      have habs : Tendsto (fun N : ℕ => 2 * |r N|) atTop (𝓝 0) := by
        simpa only [abs_zero, mul_zero] using hr0.abs.const_mul 2
      refine squeeze_zero_norm' ?_ habs
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hbd := discreteSweepSum_bounds hN hs
      rw [Real.norm_eq_abs, show r N * S N - r N * (Real.log (2 * (N : ℝ) - 1) / s) =
        r N * (S N - Real.log (2 * (N : ℝ) - 1) / s) by ring, abs_mul]
      have h0 : 0 ≤ S N - Real.log (2 * (N : ℝ) - 1) / s := by linarith [hbd.1]
      rw [abs_of_nonneg h0]
      nlinarith [abs_nonneg (r N), hbd.2]
    simpa only [add_zero] using (hbase.add hdiff).congr fun N => by ring
  have hr0abs : Tendsto (fun N : ℕ => |r N|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hr0.abs
  have hsmall : ∀ᶠ N in atTop, |r N| ≤ 1 / 2 :=
    hr0abs.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hlogP : Tendsto (fun N : ℕ =>
      ∑ t ∈ range (haploidSweepSteps N s),
        Real.log (1 - r N * (1 - haploidLogisticFreq N s (t : ℝ)))) atTop (𝓝 (-a)) := by
    have hlow : Tendsto (fun N : ℕ => -(r N * S N) - 2 * r N * (r N * S N)) atTop (𝓝 (-a)) := by
      have hq : Tendsto (fun N : ℕ => 2 * r N * (r N * S N)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using (hr0.const_mul 2).mul hrS
      simpa only [sub_zero] using hrS.neg.sub hq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hrS.neg ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hsmall] with N hN hrm
      have hN1 : 1 ≤ N := by omega
      calc
        -(r N * S N) - 2 * r N * (r N * S N)
            = ∑ t ∈ range (haploidSweepSteps N s),
                (-(r N * (1 - haploidLogisticFreq N s (t : ℝ))) -
                  2 * (r N ^ 2 * (1 - haploidLogisticFreq N s (t : ℝ)))) := by
          simp only [S, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
          ring
        _ ≤ ∑ t ∈ range (haploidSweepSteps N s),
              Real.log (1 - r N * (1 - haploidLogisticFreq N s (t : ℝ))) := by
          refine sum_le_sum fun t _ => ?_
          have hg := one_sub_haploidLogisticFreq_mem hN1 s (t : ℝ)
          have hu : |r N * (1 - haploidLogisticFreq N s (t : ℝ))| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos hg.1]
            nlinarith [abs_nonneg (r N), hg.2]
          have hlb := (log_one_sub_bounds hu).1
          have hsq : (r N * (1 - haploidLogisticFreq N s (t : ℝ))) ^ 2 ≤
              r N ^ 2 * (1 - haploidLogisticFreq N s (t : ℝ)) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (by nlinarith [hg.1, hg.2]) (sq_nonneg _)
          linarith
    · filter_upwards [eventually_ge_atTop 2, hsmall] with N hN hrm
      have hN1 : 1 ≤ N := by omega
      calc
        ∑ t ∈ range (haploidSweepSteps N s),
            Real.log (1 - r N * (1 - haploidLogisticFreq N s (t : ℝ)))
            ≤ ∑ t ∈ range (haploidSweepSteps N s),
                -(r N * (1 - haploidLogisticFreq N s (t : ℝ))) := by
          refine sum_le_sum fun t _ => ?_
          have hg := one_sub_haploidLogisticFreq_mem hN1 s (t : ℝ)
          have hu : |r N * (1 - haploidLogisticFreq N s (t : ℝ))| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos hg.1]
            nlinarith [abs_nonneg (r N), hg.2]
          exact (log_one_sub_bounds hu).2
        _ = -(r N * S N) := by
          simp only [S, sum_neg_distrib, ← mul_sum]
  have hexpP : Tendsto (fun N : ℕ =>
      1 - Real.exp (∑ t ∈ range (haploidSweepSteps N s),
        Real.log (1 - r N * (1 - haploidLogisticFreq N s (t : ℝ)))))
      atTop (𝓝 (1 - Real.exp (-a))) :=
    ((Real.continuous_exp.tendsto _).comp hlogP).const_sub 1
  refine hexpP.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hsmall] with N hN hrm
  have hN1 : 1 ≤ N := by omega
  unfold haploidSweepEscapeProb
  congr 1
  have hiter : ∏ t ∈ range (haploidSweepSteps N s),
        (1 - r N * (1 - (wfSelectedFrequency s)^[t] (1 / (2 * (N : ℝ))))) =
      ∏ t ∈ range (haploidSweepSteps N s),
        (1 - r N * (1 - haploidLogisticFreq N s (t : ℝ))) :=
    prod_congr rfl fun t _ => by rw [wfSelectedFrequency_iterate_eq_logistic hN1]
  rw [hiter]
  have hpos : ∀ t ∈ range (haploidSweepSteps N s),
      0 < 1 - r N * (1 - haploidLogisticFreq N s (t : ℝ)) := by
    intro t _
    have hg := one_sub_haploidLogisticFreq_mem hN1 s (t : ℝ)
    have hu : |r N * (1 - haploidLogisticFreq N s (t : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hg.1]
      nlinarith [abs_nonneg (r N), hg.2]
    linarith [(abs_le.mp hu).2]
  rw [← Real.log_prod fun t ht => (hpos t ht).ne',
    Real.exp_log (Finset.prod_pos hpos)]

end Rhone.MarkovChain
