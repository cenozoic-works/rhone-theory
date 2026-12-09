/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.IslandPairCalendarMarks
public import Rhone.Statistics.Identifiability.PanThreeRewards
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Initial and long-run coalescence rates in the symmetric island model -/

@[expose] public section

namespace Rhone.Statistics.IslandEffectiveSize

open Filter MeasureTheory
open Rhone.MarkovChain.Identifiability Rhone.Statistics.Identifiability
open scoped Matrix Topology

noncomputable def survival (k : ℕ) (g : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  flowOutput (pairGenerator k 1 (g / 2)) i (fun _ => 1) 0 t

noncomputable def uniformlySampledSurvival (k : ℕ) (g t : ℝ) : ℝ :=
  survival k g 0 t / ((k : ℝ) + 2) +
    (1 - 1 / ((k : ℝ) + 2)) * survival k g 1 t

theorem survival_pair_tail {k : ℕ} {g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) (i : Fin 2) :
    survival k g i t = (SpatialPairDesign.pairLaw k 1 (g / 2) i (Set.Ioi t)).toReal :=
  (IslandPairCalendarMarks.pair_tail k one_pos (by positivity) i ht).symm

theorem uniformly_sampled_initial (k : ℕ) (g : ℝ) : uniformlySampledSurvival k g 0 = 1 := by
  simp [uniformlySampledSurvival, survival, div_eq_mul_inv]

theorem uniformly_sampled_derivative (k : ℕ) (g : ℝ) :
    HasDerivAt (uniformlySampledSurvival k g) (-1 / ((k : ℝ) + 2)) 0 := by
  let Q := pairGenerator k 1 (g / 2)
  have hs := survival_hasDerivAt_exit Q 0 0
  have hd := survival_hasDerivAt_exit Q 1 0
  dsimp [Q] at hs hd
  rw [pair_exitRate] at hs hd
  have h := (hs.div_const ((k : ℝ) + 2)).add
    (hd.const_mul (1 - 1 / ((k : ℝ) + 2)))
  convert h using 1
  · rfl
  · simp [pairDensity]

theorem initial_effective_ratio (k : ℕ) (g : ℝ) :
    (-(deriv (uniformlySampledSurvival k g) 0) / uniformlySampledSurvival k g 0)⁻¹ =
      (k : ℝ) + 2 := by
  rw [(uniformly_sampled_derivative k g).deriv, uniformly_sampled_initial]
  simp [div_neg]

noncomputable def sumRates (k : ℕ) (g : ℝ) : ℝ := 1 + ((k : ℝ) + 2) * g

noncomputable def discriminant (k : ℕ) (g : ℝ) : ℝ := sumRates k g ^ 2 - 4 * g

noncomputable def slowRate (k : ℕ) (g : ℝ) : ℝ :=
  (sumRates k g - Real.sqrt (discriminant k g)) / 2

private theorem discriminant_nonnegative (k : ℕ) {g : ℝ} (hg : 0 < g) :
    0 ≤ discriminant k g := by
  have he : discriminant k g = (sumRates k g - 2 * g) ^ 2 + 4 * ((k : ℝ) + 1) * g ^ 2 := by
    unfold discriminant sumRates
    ring
  rw [he]
  positivity

theorem slowRate_polynomial (k : ℕ) {g : ℝ} (hg : 0 < g) :
    slowRate k g ^ 2 - sumRates k g * slowRate k g + g = 0 := by
  have hd := Real.sq_sqrt (discriminant_nonnegative k hg)
  calc
    _ = (Real.sqrt (discriminant k g) ^ 2 - sumRates k g ^ 2 + 4 * g) / 4 := by
      unfold slowRate
      ring
    _ = 0 := by
      rw [hd]
      unfold discriminant
      ring

theorem slowRate_positive (k : ℕ) {g : ℝ} (hg : 0 < g) : 0 < slowRate k g := by
  have hA : 0 < sumRates k g := by unfold sumRates; positivity
  have hd := Real.sq_sqrt (discriminant_nonnegative k hg)
  have hs : Real.sqrt (discriminant k g) < sumRates k g := by
    by_contra! hge
    have hsq := pow_le_pow_left₀ hA.le hge 2
    have hd' : Real.sqrt (discriminant k g) ^ 2 = sumRates k g ^ 2 - 4 * g := hd
    linarith
  unfold slowRate
  linarith

theorem slowRate_lt_entry (k : ℕ) {g : ℝ} (hg : 0 < g) : slowRate k g < g := by
  have hd := Real.sq_sqrt (discriminant_nonnegative k hg)
  have hs : sumRates k g - 2 * g < Real.sqrt (discriminant k g) := by
    by_contra! hge
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    have hterm : 0 < 4 * ((k : ℝ) + 1) * g ^ 2 := by positivity
    have hd' : Real.sqrt (discriminant k g) ^ 2 = sumRates k g ^ 2 - 4 * g := hd
    have he : (sumRates k g - 2 * g)^2 =
        sumRates k g ^ 2 - 4 * g - 4 * ((k : ℝ) + 1) * g ^ 2 := by
      unfold sumRates
      ring
    rw [hd', he] at hsq
    linarith
  unfold slowRate
  linarith

theorem slowRate_lt_uniform_hazard (k : ℕ) {g : ℝ} (hg : 0 < g) :
    slowRate k g < 1 / ((k : ℝ) + 2) := by
  let d : ℝ := (k : ℝ) + 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 < d := by
    dsimp [d]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hD := Real.sq_sqrt (discriminant_nonnegative k hg)
  have hs : sumRates k g - 2 / d < Real.sqrt (discriminant k g) := by
    by_contra! hge
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    have he : (sumRates k g - 2 / d)^2 = discriminant k g - 4 * (d - 1) / d^2 := by
      have ha : sumRates k g = 1 + d * g := rfl
      rw [discriminant, ha]
      field_simp
      ring
    have hpos : 0 < 4 * (d - 1) / d^2 := by positivity
    rw [hD, he] at hsq
    linarith
  change slowRate k g < 1 / d
  have hh : 2 / d = 2 * (1 / d) := by ring
  rw [hh] at hs
  unfold slowRate
  linarith only [hs]

noncomputable def slowVector (k : ℕ) (g : ℝ) : Fin 2 → ℝ :=
  ![1 - slowRate k g / g, 1]

theorem slowVector_bounds (k : ℕ) {g : ℝ} (hg : 0 < g) (i : Fin 2) :
    0 < slowVector k g 0 ∧ slowVector k g 0 ≤ slowVector k g i ∧ slowVector k g i ≤ 1 := by
  have hdiv : slowRate k g / g < 1 := (div_lt_one hg).2 (slowRate_lt_entry k hg)
  have hdiv0 : 0 ≤ slowRate k g / g := div_nonneg (slowRate_positive k hg).le hg.le
  refine ⟨?_, ?_, ?_⟩
  · simp [slowVector, sub_pos.mpr hdiv]
  · fin_cases i <;> simp [slowVector, hdiv0]
  · fin_cases i <;> simp [slowVector, hdiv0]

theorem slowVector_eigen (k : ℕ) {g : ℝ} (hg : 0 < g) :
    pairGenerator k 1 (g / 2) *ᵥ slowVector k g = (-slowRate k g) • slowVector k g := by
  have hh := slowRate_polynomial k hg
  unfold sumRates at hh
  ext i
  fin_cases i <;> simp [pairGenerator, totalMigration, slowVector, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  · field_simp
    linear_combination -hh
  · field_simp
    ring

theorem survival_sandwich (k : ℕ) {g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) (i : Fin 2) :
    slowVector k g 0 * Real.exp (-slowRate k g * t) ≤ survival k g i t ∧
      survival k g i t ≤ (slowVector k g 0)⁻¹ * Real.exp (-slowRate k g * t) := by
  let Q := pairGenerator k 1 (g / 2)
  have hQ := pairGenerator_metzler k (c := 1) (q := g / 2) (by positivity)
  have hE := flowOutput_eigenvector Q i (slowVector k g) (-slowRate k g) (slowVector_eigen k hg) ht
  have hw := slowVector_bounds k hg i
  have he0 := (Real.exp_pos (-slowRate k g * t)).le
  have hlo := flowOutput_mono Q hQ i (fun j => (slowVector_bounds k hg j).2.2) ht
  have hhi := flowOutput_mono Q hQ i (fun j => (slowVector_bounds k hg j).2.1) ht
  rw [hE] at hlo
  rw [show (fun _ : Fin 2 => slowVector k g 0) =
      (fun _ : Fin 2 => slowVector k g 0 * (1 : ℝ)) by simp] at hhi
  rw [flowOutput_scale, hE] at hhi
  refine ⟨(mul_le_mul_of_nonneg_right hw.2.1 he0).trans hlo, ?_⟩
  rw [mul_comm ((slowVector k g 0)⁻¹), ← div_eq_mul_inv]
  apply (le_div_iff₀ hw.1).2
  rw [mul_comm]
  exact hhi.trans (by simpa using mul_le_mul_of_nonneg_right hw.2.2 he0)

private theorem logarithmic_rate_of_bounds (f : ℝ → ℝ) {a b κ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t ≥ 0, a * Real.exp (-κ * t) ≤ f t ∧ f t ≤ b * Real.exp (-κ * t)) :
    Tendsto (fun t => -Real.log (f t) / t) atTop (𝓝 κ) := by
  have haτ := (tendsto_const_nhds.add (tendsto_id.const_div_atTop (-Real.log a)) :
    Tendsto (fun t : ℝ => κ + -Real.log a / t) atTop (𝓝 (κ + 0)))
  have hbτ := (tendsto_const_nhds.add (tendsto_id.const_div_atTop (-Real.log b)) :
    Tendsto (fun t : ℝ => κ + -Real.log b / t) atTop (𝓝 (κ + 0)))
  rw [add_zero] at haτ hbτ
  have hcmp : ∀ᶠ t : ℝ in atTop,
      κ + -Real.log b / t ≤ -Real.log (f t) / t ∧
        -Real.log (f t) / t ≤ κ + -Real.log a / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h0 : 0 < a * Real.exp (-κ * t) := mul_pos ha (Real.exp_pos _)
    have h1 : 0 < f t := h0.trans_le (h t ht.le).1
    have hl := Real.log_le_log h0 (h t ht.le).1
    have hr := Real.log_le_log h1 (h t ht.le).2
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at hr
    constructor
    · apply (le_div_iff₀ ht).2
      have hz : (κ + -Real.log b / t) * t = κ * t - Real.log b := by
        field_simp
        ring
      rw [hz]
      linarith
    · apply (div_le_iff₀ ht).2
      have hz : (κ + -Real.log a / t) * t = κ * t - Real.log a := by
        field_simp
        ring
      rw [hz]
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbτ haτ
    (hcmp.mono fun _ hx => hx.1) (hcmp.mono fun _ hx => hx.2)

theorem survival_log_rate (k : ℕ) {g : ℝ} (hg : 0 < g) (i : Fin 2) :
    Tendsto (fun t => -Real.log (survival k g i t) / t) atTop (𝓝 (slowRate k g)) := by
  have hw := (slowVector_bounds k hg i).1
  exact logarithmic_rate_of_bounds _ hw (inv_pos.mpr hw) (fun _ ht => survival_sandwich k hg ht i)

theorem uniform_survival_log_rate (k : ℕ) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun t => -Real.log (uniformlySampledSurvival k g t) / t) atTop
      (𝓝 (slowRate k g)) := by
  have hw := (slowVector_bounds k hg 0).1
  apply logarithmic_rate_of_bounds _ hw (inv_pos.mpr hw)
  intro t ht
  let d : ℝ := (k : ℝ) + 2
  let a := slowVector k g 0 * Real.exp (-slowRate k g * t)
  let b := (slowVector k g 0)⁻¹ * Real.exp (-slowRate k g * t)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 0 ≤ 1 - 1 / d := by
    apply sub_nonneg.mpr
    apply (div_le_one hd).2
    dsimp [d]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have h0 := survival_sandwich k hg ht 0
  have h1 := survival_sandwich k hg ht 1
  change a ≤ survival k g 0 t / d + (1 - 1 / d) * survival k g 1 t ∧
    survival k g 0 t / d + (1 - 1 / d) * survival k g 1 t ≤ b
  constructor
  · calc
      a = a / d + (1 - 1 / d) * a := by ring
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h0.1 hd.le)
        (mul_le_mul_of_nonneg_left h1.1 hd')
  · calc
      _ ≤ b / d + (1 - 1 / d) * b := add_le_add (div_le_div_of_nonneg_right h0.2 hd.le)
        (mul_le_mul_of_nonneg_left h1.2 hd')
      _ = b := by ring

theorem spectral_exceeds_initial (k : ℕ) {g : ℝ} (hg : 0 < g) :
    (k : ℝ) + 2 < (slowRate k g)⁻¹ := by
  have h := inv_strictAnti₀ (slowRate_positive k hg) (slowRate_lt_uniform_hazard k hg)
  simpa [one_div] using h

end Rhone.Statistics.IslandEffectiveSize
