/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ContinuousTimeGenealogy.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Sweep-conditioned backward ARG lineage escape during a logistic sweep

Tracing `n` neutral lineages backward through the time-reversed logistic sweep `x̃(τ) = x(T - τ)`
gives an inhomogeneous recombination hazard `r * (1 - x̃(τ))` whose integral across `[0, T]`
equals `r * log (2N - 1) / s`. On the product exponential-clock probability space of `n`
lineages, each lineage escapes independently with probability `1 - exp (-r log(2N - 1) / s)`,
converging to `1 - exp (-a)` as `N → ∞` with `r_N log(2N) / s → a`, while the cumulative
within-sweep pair coalescence hazard converges to `1 / s`.

Source: durrett2008, sec. 6.5, Thm. 6.14, p. 231 and eq. (6.31), pp. 226–227. -/

@[expose] public section

namespace Rhone.Coalescent

open ContinuousTimeGenealogy Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Forward logistic sweep frequency started at `1 / (2N)`. -/
noncomputable def argLogisticSweep (N : ℕ) (s t : ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * Real.exp (s * t) /
    (1 - 1 / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ))) * Real.exp (s * t))

/-- Sweep duration `2 * log (2N - 1) / s` between `1 / (2N)` and `1 - 1 / (2N)`. -/
noncomputable def argSweepDuration (N : ℕ) (s : ℝ) : ℝ :=
  2 * Real.log (2 * (N : ℝ) - 1) / s

/-- Time-reversed logistic frequency `x̃(τ) = x(T - τ)` looking backward from sweep completion. -/
noncomputable def revLogisticSweep (N : ℕ) (s τ : ℝ) : ℝ :=
  argLogisticSweep N s (argSweepDuration N s - τ)

/-- Cumulative backward recombination hazard `r * ∫_0^T (1 - x̃(τ)) dτ` for one neutral lineage
in the sweeping selected background. -/
noncomputable def backwardRecombHazard (N : ℕ) (r s : ℝ) : ℝ :=
  r * ∫ τ in (0 : ℝ)..argSweepDuration N s, (1 - revLogisticSweep N s τ)

/-- Cumulative pair coalescence hazard `∫_0^T 1 / (2N * x̃(τ)) dτ` inside the sweeping
background during the logistic sweep. -/
noncomputable def backwardPairCoalHazard (N : ℕ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..argSweepDuration N s, 1 / (2 * (N : ℝ) * revLogisticSweep N s τ)

private theorem argSweepDenom_pos {N : ℕ} (hN : 2 ≤ N) (s t : ℝ) :
    0 < 1 - 1 / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ))) * Real.exp (s * t) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / (2 * (N : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h2 : 0 < (1 / (2 * (N : ℝ))) * Real.exp (s * t) := by positivity
  linarith

/-- Exact backward-time symmetry `x(T - τ) = 1 - x(τ)` of the logistic sweep. -/
theorem revLogisticSweep_eq_one_sub {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) (τ : ℝ) :
    revLogisticSweep N s τ = 1 - argLogisticSweep N s τ := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hT : Real.exp (s * argSweepDuration N s) = (2 * (N : ℝ) - 1) ^ 2 := by
    unfold argSweepDuration
    rw [show s * (2 * Real.log (2 * (N : ℝ) - 1) / s) =
        Real.log (2 * (N : ℝ) - 1) + Real.log (2 * (N : ℝ) - 1) by field_simp [hs.ne']; ring,
      Real.exp_add, Real.exp_log hL, sq]
  have hsub : Real.exp (s * (argSweepDuration N s - τ)) =
      (2 * (N : ℝ) - 1) ^ 2 / Real.exp (s * τ) := by
    rw [mul_sub, Real.exp_sub, hT]
  have hD1 := (argSweepDenom_pos hN s (argSweepDuration N s - τ)).ne'
  have hD2 := (argSweepDenom_pos hN s τ).ne'
  have hexp : Real.exp (s * τ) ≠ 0 := (Real.exp_pos _).ne'
  unfold revLogisticSweep argLogisticSweep
  rw [hsub] at hD1 ⊢
  field_simp [hD1, hD2, hexp]
  ring

/-- The cumulative backward recombination hazard across the sweep equals `r * log (2N - 1) / s`. -/
theorem backwardRecombHazard_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    backwardRecombHazard N r s = r * Real.log (2 * (N : ℝ) - 1) / s := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x0 : ℝ := 1 / (2 * (N : ℝ)) with hx0
  have hg : ∀ τ : ℝ, 0 < 1 - x0 + x0 * Real.exp (s * τ) := fun τ => argSweepDenom_pos hN s τ
  have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) (argSweepDuration N s),
      1 - revLogisticSweep N s τ = argLogisticSweep N s τ := fun τ _ => by
    rw [revLogisticSweep_eq_one_sub hN hs]
    ring
  unfold backwardRecombHazard
  rw [intervalIntegral.integral_congr hcongr]
  set G : ℝ → ℝ := fun τ => (1 / s) * Real.log (1 - x0 + x0 * Real.exp (s * τ)) with hG
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (argSweepDuration N s),
      HasDerivAt G (argLogisticSweep N s τ) τ := by
    intro τ _
    have h1 : HasDerivAt (fun u : ℝ => 1 - x0 + x0 * Real.exp (s * u))
        (x0 * (Real.exp (s * τ) * s)) τ := by
      have := ((hasDerivAt_id τ).const_mul s).exp
      simpa using (this.const_mul x0).const_add (1 - x0)
    have h2 := (h1.log (hg τ).ne').const_mul (1 / s)
    refine h2.congr_deriv ?_
    unfold argLogisticSweep
    rw [← hx0]
    have hd := (hg τ).ne'
    field_simp [hd, hs.ne']
  have hcont : Continuous (argLogisticSweep N s) :=
    Continuous.div (by fun_prop) (by fun_prop) fun τ => (hg τ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hL : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hT : Real.exp (s * argSweepDuration N s) = (2 * (N : ℝ) - 1) ^ 2 := by
    unfold argSweepDuration
    rw [show s * (2 * Real.log (2 * (N : ℝ) - 1) / s) =
        Real.log (2 * (N : ℝ) - 1) + Real.log (2 * (N : ℝ) - 1) by field_simp [hs.ne']; ring,
      Real.exp_add, Real.exp_log hL, sq]
  have hgT : 1 - x0 + x0 * (2 * (N : ℝ) - 1) ^ 2 = 2 * (N : ℝ) - 1 := by
    rw [hx0]
    field_simp
    ring
  simp only [hG, hT, hgT, mul_zero, Real.exp_zero, mul_one]
  have hsum1 : 1 - x0 + x0 = 1 := by ring
  rw [hsum1, Real.log_one]
  ring

/-- Product exponential-clock measure for `n` independent neutral lineages in the sweep ARG. -/
noncomputable def argSweepClockMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => expOne

/-- Event that a single lineage crosses out of the selected background during the sweep. -/
def singleLineageEscapeEvent (N : ℕ) (r s : ℝ) : Set ℝ :=
  Iic (backwardRecombHazard N r s)

/-- Event that exactly the subset `S` of `n` lineages crosses out of the selected background
while `Sᶜ` remains trapped in the sweep. -/
def subsetEscapeEvent {n : ℕ} (N : ℕ) (r s : ℝ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i =>
    if i ∈ S then Iic (backwardRecombHazard N r s) else Ioi (backwardRecombHazard N r s)

private theorem expOne_Iic_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    expOne (Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [expOne, ← ofReal_cdf (expMeasure 1) a, cdf_expMeasure_eq one_pos, ite_eq_left ha, one_mul]

private theorem expOne_Ioi_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    expOne (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  have h1 : 0 ≤ 1 - Real.exp (-a) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    expOne_Iic_of_nonneg ha, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1]
  congr 1
  ring

/-- Exact single-lineage escape probability under the backward sweep exponential clock. -/
theorem expOne_singleLineageEscapeEvent {N : ℕ} (hN : 2 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) :
    expOne.real (singleLineageEscapeEvent N r s) =
      1 - Real.exp (-(r * Real.log (2 * (N : ℝ) - 1) / s)) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hH : 0 ≤ backwardRecombHazard N r s := by
    rw [backwardRecombHazard_eq hN hs]
    exact div_nonneg (mul_nonneg hr (Real.log_nonneg (by linarith))) hs.le
  unfold singleLineageEscapeEvent
  rw [measureReal_def, expOne_Iic_of_nonneg hH, backwardRecombHazard_eq hN hs]
  have hnn : 0 ≤ 1 - Real.exp (-(r * Real.log (2 * (N : ℝ) - 1) / s)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
      rw [← backwardRecombHazard_eq hN hs]
      exact hH)))
  exact ENNReal.toReal_ofReal hnn

/-- Exact probability on the `n`-lineage backward sweep ARG that exactly the subset `S`
crosses out of the selected background. -/
theorem argSweep_subsetEscape_prob {n N : ℕ} (hN : 2 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (S : Finset (Fin n)) :
    (argSweepClockMeasure n).real (subsetEscapeEvent N r s S) =
      (1 - Real.exp (-(r * Real.log (2 * (N : ℝ) - 1) / s))) ^ S.card *
        Real.exp (-(r * Real.log (2 * (N : ℝ) - 1) / s)) ^ (n - S.card) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hH : 0 ≤ backwardRecombHazard N r s := by
    rw [backwardRecombHazard_eq hN hs]
    exact div_nonneg (mul_nonneg hr (Real.log_nonneg (by linarith))) hs.le
  have h1 : 0 ≤ 1 - Real.exp (-backwardRecombHazard N r s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH))
  unfold argSweepClockMeasure subsetEscapeEvent
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ i : Fin n,
      (expOne (if i ∈ S then Iic (backwardRecombHazard N r s)
        else Ioi (backwardRecombHazard N r s))).toReal =
      if i ∈ S then 1 - Real.exp (-backwardRecombHazard N r s)
        else Real.exp (-backwardRecombHazard N r s) := by
    intro i
    split_ifs
    · rw [expOne_Iic_of_nonneg hH, ENNReal.toReal_ofReal h1]
    · rw [expOne_Ioi_of_nonneg hH, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, backwardRecombHazard_eq hN hs]
  have hS : (univ.filter fun i : Fin n => i ∈ S).card = S.card := by
    congr 1
    ext i
    simp
  have hSc : (univ.filter fun i : Fin n => i ∉ S).card = n - S.card := by
    have heq : (univ.filter fun i : Fin n => i ∉ S) = Sᶜ := by
      ext i
      simp
    rw [heq, Finset.card_compl, Fintype.card_fin]
  rw [hS, hSc]

private theorem arg_log_ratio_tendsto :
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

private theorem backwardRecombHazard_tendsto {s a : ℝ} (hs : 0 < s) (r : ℕ → ℝ)
    (hr : Tendsto (fun N : ℕ => r N * Real.log (2 * (N : ℝ)) / s) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => r N * Real.log (2 * (N : ℝ) - 1) / s) atTop (𝓝 a) := by
  have hm : Tendsto (fun N : ℕ => (r N * Real.log (2 * (N : ℝ)) / s) *
      (Real.log (2 * (N : ℝ) - 1) / Real.log (2 * (N : ℝ)))) atTop (𝓝 a) := by
    simpa only [mul_one] using hr.mul arg_log_ratio_tendsto
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogne : Real.log (2 * (N : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hs.ne', hlogne]

/-- Under the logistic-sweep ARG approximation (`N → ∞`, `r_N log(2N) / s → a`), the
probability that a single neutral lineage crosses out of the selected background tends to
`1 - exp (-a)`. -/
theorem argSweep_singleLineage_escape_tendsto (s : ℝ) (hs : 0 < s) (a : ℝ) (r : ℕ → ℝ)
    (hr0 : ∀ N, 0 ≤ r N)
    (hr : Tendsto (fun N : ℕ => r N * Real.log (2 * (N : ℝ)) / s) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => expOne.real (singleLineageEscapeEvent N (r N) s))
      atTop (𝓝 (1 - Real.exp (-a))) := by
  have hlim : Tendsto (fun N : ℕ =>
      1 - Real.exp (-(r N * Real.log (2 * (N : ℝ) - 1) / s))) atTop (𝓝 (1 - Real.exp (-a))) :=
    ((Real.continuous_exp.tendsto _).comp (backwardRecombHazard_tendsto hs r hr).neg).const_sub 1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (expOne_singleLineageEscapeEvent hN hs (hr0 N)).symm

/-- Asymptotic `n`-lineage escape law in the sweep-conditioned ARG: each lineage escapes
independently with probability `1 - exp (-a)`. -/
theorem argSweep_subsetEscape_tendsto {n : ℕ} (s : ℝ) (hs : 0 < s) (a : ℝ) (r : ℕ → ℝ)
    (hr0 : ∀ N, 0 ≤ r N)
    (hr : Tendsto (fun N : ℕ => r N * Real.log (2 * (N : ℝ)) / s) atTop (𝓝 a))
    (S : Finset (Fin n)) :
    Tendsto (fun N : ℕ => (argSweepClockMeasure n).real (subsetEscapeEvent N (r N) s S))
      atTop (𝓝 ((1 - Real.exp (-a)) ^ S.card * Real.exp (-a) ^ (n - S.card))) := by
  have hE : Tendsto (fun N : ℕ => Real.exp (-(r N * Real.log (2 * (N : ℝ) - 1) / s)))
      atTop (𝓝 (Real.exp (-a))) :=
    (Real.continuous_exp.tendsto _).comp (backwardRecombHazard_tendsto hs r hr).neg
  have hlim : Tendsto (fun N : ℕ =>
      (1 - Real.exp (-(r N * Real.log (2 * (N : ℝ) - 1) / s))) ^ S.card *
        Real.exp (-(r N * Real.log (2 * (N : ℝ) - 1) / s)) ^ (n - S.card))
      atTop (𝓝 ((1 - Real.exp (-a)) ^ S.card * Real.exp (-a) ^ (n - S.card))) :=
    ((hE.const_sub 1).pow S.card).mul (hE.pow (n - S.card))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (argSweep_subsetEscape_prob hN hs (hr0 N) S).symm

/-- For a pair of lineages, the probability that neither escapes during the sweep tends to
`exp (-2 * a)`. -/
theorem argSweep_pairTrapped_tendsto (s : ℝ) (hs : 0 < s) (a : ℝ) (r : ℕ → ℝ)
    (hr0 : ∀ N, 0 ≤ r N)
    (hr : Tendsto (fun N : ℕ => r N * Real.log (2 * (N : ℝ)) / s) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ =>
        (argSweepClockMeasure 2).real (subsetEscapeEvent N (r N) s (∅ : Finset (Fin 2))))
      atTop (𝓝 (Real.exp (-(2 * a)))) := by
  have h := argSweep_subsetEscape_tendsto (n := 2) s hs a r hr0 hr ∅
  have heq : (1 - Real.exp (-a)) ^ (∅ : Finset (Fin 2)).card *
      Real.exp (-a) ^ (2 - (∅ : Finset (Fin 2)).card) = Real.exp (-(2 * a)) := by
    simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, sq, ← Real.exp_add]
    congr 1
    ring
  rwa [heq] at h

/-- Exact cumulative within-sweep pair coalescence hazard `∫_0^T 1 / (2N x̃(τ)) dτ`. -/
theorem backwardPairCoalHazard_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) :
    backwardPairCoalHazard N s =
      (2 * Real.log (2 * (N : ℝ) - 1) + (2 * (N : ℝ) - 1) - 1 / (2 * (N : ℝ) - 1)) /
        (2 * (N : ℝ) * s) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) (argSweepDuration N s),
      1 / (2 * (N : ℝ) * revLogisticSweep N s τ) =
        (1 / (2 * (N : ℝ))) * (1 + (1 / (2 * (N : ℝ) - 1)) * Real.exp (s * τ)) := by
    intro τ _
    rw [revLogisticSweep_eq_one_sub hN hs]
    have hD := (argSweepDenom_pos hN s τ).ne'
    unfold argLogisticSweep
    field_simp [hD, hL.ne']
    ring
  unfold backwardPairCoalHazard
  rw [intervalIntegral.integral_congr hcongr]
  let H : ℝ → ℝ := fun τ =>
    (1 / (2 * (N : ℝ))) * (τ + (1 / (s * (2 * (N : ℝ) - 1))) * Real.exp (s * τ))
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (argSweepDuration N s),
      HasDerivAt H ((1 / (2 * (N : ℝ))) *
        (1 + (1 / (2 * (N : ℝ) - 1)) * Real.exp (s * τ))) τ := by
    intro τ _
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (s * u)) (Real.exp (s * τ) * s) τ := by
      simpa using ((hasDerivAt_id τ).const_mul s).exp
    have hsum := (hasDerivAt_id' τ).add (hexp.const_mul (1 / (s * (2 * (N : ℝ) - 1))))
    refine (hsum.const_mul (1 / (2 * (N : ℝ)))).congr_deriv ?_
    field_simp [hs.ne', hL.ne']
  have hcont : Continuous fun τ : ℝ =>
      (1 / (2 * (N : ℝ))) * (1 + (1 / (2 * (N : ℝ) - 1)) * Real.exp (s * τ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hT : Real.exp (s * argSweepDuration N s) = (2 * (N : ℝ) - 1) ^ 2 := by
    unfold argSweepDuration
    rw [show s * (2 * Real.log (2 * (N : ℝ) - 1) / s) =
        Real.log (2 * (N : ℝ) - 1) + Real.log (2 * (N : ℝ) - 1) by field_simp [hs.ne']; ring,
      Real.exp_add, Real.exp_log hL, sq]
  simp only [H, hT, mul_zero, Real.exp_zero, mul_one]
  unfold argSweepDuration
  field_simp [hs.ne', hL.ne']
  ring

/-- As `N → ∞` at fixed `s > 0`, the cumulative within-sweep pair coalescence hazard converges
to `1 / s`. -/
theorem backwardPairCoalHazard_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => backwardPairCoalHazard N s) atTop (𝓝 (1 / s)) := by
  have hNtop : Tendsto (fun N : ℕ => (2 * (N : ℝ) - 1)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun N => by ring
  have hlog_div : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ) - 1) / (2 * (N : ℝ) - 1))
      atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (2 * (N : ℝ) - 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (b ^ 2) + 1, fun N hN => by
        have h0 : (0 : ℝ) ≤ (Nat.ceil (b ^ 2) : ℝ) := Nat.cast_nonneg _
        have h1 : (Nat.ceil (b ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
        have h2 : b ^ 2 ≤ (Nat.ceil (b ^ 2) : ℝ) := Nat.le_ceil _
        exact Real.le_sqrt_of_sq_le (by linarith)⟩
    have hup : Tendsto (fun N : ℕ => 2 / Real.sqrt (2 * (N : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hpos : 0 < 2 * (N : ℝ) - 1 := by linarith
      have hspos : 0 < Real.sqrt (2 * (N : ℝ) - 1) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (2 * (N : ℝ) - 1) ^ 2 = 2 * (N : ℝ) - 1 := Real.sq_sqrt hpos.le
      have hlog2 : Real.log (2 * (N : ℝ) - 1) = 2 * Real.log (Real.sqrt (2 * (N : ℝ) - 1)) := by
        rw [← hsq, Real.log_pow]
        norm_num
      have hle : Real.log (Real.sqrt (2 * (N : ℝ) - 1)) ≤ Real.sqrt (2 * (N : ℝ) - 1) := by
        linarith [Real.log_le_sub_one_of_pos hspos]
      rw [hlog2, div_le_div_iff₀ hpos hspos]
      have hmul : Real.log (Real.sqrt (2 * (N : ℝ) - 1)) * Real.sqrt (2 * (N : ℝ) - 1) ≤
          2 * (N : ℝ) - 1 := by
        calc
          Real.log (Real.sqrt (2 * (N : ℝ) - 1)) * Real.sqrt (2 * (N : ℝ) - 1)
              ≤ Real.sqrt (2 * (N : ℝ) - 1) * Real.sqrt (2 * (N : ℝ) - 1) :=
                mul_le_mul_of_nonneg_right hle hspos.le
          _ = Real.sqrt (2 * (N : ℝ) - 1) ^ 2 := (sq _).symm
          _ = 2 * (N : ℝ) - 1 := hsq
      linarith
  have hratio : Tendsto (fun N : ℕ => (2 * (N : ℝ) - 1) / (2 * (N : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
      exact this.congr fun N => by simp [one_div]
    refine (by simpa using h0.const_sub 1 : Tendsto (fun N : ℕ => 1 - 1 / (2 * (N : ℝ)))
      atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2N : 2 * (N : ℝ) ≠ 0 := by linarith
    rw [sub_div, div_self h2N]
  have hterm1 : Tendsto (fun N : ℕ => 2 * Real.log (2 * (N : ℝ) - 1) / (2 * (N : ℝ) * s))
      atTop (𝓝 0) := by
    have hprod : Tendsto (fun N : ℕ =>
        (Real.log (2 * (N : ℝ) - 1) / (2 * (N : ℝ) - 1)) *
          ((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) * (2 / s)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hlog_div.mul hratio).mul_const (2 / s)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hL : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
    have h2N : 2 * (N : ℝ) ≠ 0 := by linarith
    have hd1 : (2 * (N : ℝ) - 1) * (2 * (N : ℝ)) * s ≠ 0 :=
      mul_ne_zero (mul_ne_zero hL h2N) hs.ne'
    have hd2 : 2 * (N : ℝ) * s ≠ 0 := mul_ne_zero h2N hs.ne'
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hd1 hd2]
    ring
  have hterm2 : Tendsto (fun N : ℕ => (2 * (N : ℝ) - 1) / (2 * (N : ℝ) * s))
      atTop (𝓝 (1 / s)) := by
    have hm : Tendsto (fun N : ℕ => ((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) * (1 / s))
        atTop (𝓝 (1 / s)) := by
      simpa only [one_mul] using hratio.mul_const (1 / s)
    refine hm.congr fun N => by rw [div_mul_div_comm, mul_one]
  have hterm3 : Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) - 1) / (2 * (N : ℝ) * s))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (2 * (N : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hNtop
    have h2 : Tendsto (fun N : ℕ => (2 * (N : ℝ) * s)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hs)
    simpa only [mul_zero] using (h1.mul h2).congr fun N => by
      rw [one_div, div_eq_mul_inv]
  have hlim : Tendsto (fun N : ℕ =>
      2 * Real.log (2 * (N : ℝ) - 1) / (2 * (N : ℝ) * s) +
        (2 * (N : ℝ) - 1) / (2 * (N : ℝ) * s) -
        1 / (2 * (N : ℝ) - 1) / (2 * (N : ℝ) * s)) atTop (𝓝 (1 / s)) := by
    simpa only [zero_add, sub_zero] using (hterm1.add hterm2).sub hterm3
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [backwardPairCoalHazard_eq hN hs]
  ring

end Rhone.Coalescent
